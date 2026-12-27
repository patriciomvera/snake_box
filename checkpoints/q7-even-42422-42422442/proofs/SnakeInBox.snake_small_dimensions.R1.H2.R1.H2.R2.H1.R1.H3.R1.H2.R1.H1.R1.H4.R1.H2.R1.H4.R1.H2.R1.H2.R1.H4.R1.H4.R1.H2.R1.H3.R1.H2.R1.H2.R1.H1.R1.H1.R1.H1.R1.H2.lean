import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s19472 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 12214829110) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196298398) (lf 1098969579281874982) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 16443547813)) (node (node (lf 84122371432583) (lf 783705508321542160) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288702989) (lf 936823495659749384) (lf 3288702989) (lf 3288702989)) (lf 59928551661581) (lf 1144045712696983758)) (node (node (lf 1187857) (lf 1144008871808172060) (lf 1187857) (lf 1187857)) (node (lf 35737416622121) (lf 1071972720931880998) (lf 35737416622121) (lf 35737416622121)) (lf 1728659) (lf 1148553160883421374)) (node (node (lf 10671546515) (lf 1144001175227432990) (lf 10671546515) (lf 10671546515)) (node (lf 16711606453) (lf 9003074032256896827400) (lf 16711606453) (lf 16711606453)) (lf 8389369941) (lf 3309867))) (node (node (node (lf 1335443) (lf 89619861569552) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 927853678659469376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377215173) (lf 1098982773421408318) (lf 125908377215173) (lf 125908377215173)) (lf 16577781927)) (node (node (lf 11476770955) (lf 1143993478646038544) (lf 11476770955) (lf 11476770955)) (node (lf 130303739076749) (lf 1062965520066510862) (lf 130303739076749) (lf 130303739076749)) (lf 8707854109071898083468) (lf 112434528969722038816768052)) (node (node (lf 97317584773263) (lf 954865381221548060) (lf 97317584773263) (lf 97317584773263)) (node (lf 92487031301390908245950482) (lf 1044951123972915250) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1777875) (lf 3260675)) (node (node (lf 10805780617) (lf 17046683688) (lf 10805780617) (lf 10805780617)) (node (lf 1126004372998078634) (lf 7231916387398939181068) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1843297) (lf 3178813))) (node (node (node (lf 11074084997) (lf 13826023502) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 1144024264971616328) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 8560081975002093977638) (lf 57729796874309) (lf 57729796874309)) (lf 1925227)) (node (node (lf 95117487743115) (lf 83571205734424) (lf 95117487743115) (lf 95117487743115)) (node (lf 61027123601455) (lf 122606553661476) (lf 61027123601455) (lf 61027123601455)) (lf 8781650092566125297806) (lf 17114800375)) (node (node (lf 10403094675) (lf 13690830876) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 1099008065611399276) (lf 29140480991253) (lf 29140480991253)) (lf 8120901705) (lf 3375377)) (node (node (lf 10551960982613777399830) (lf 136350985551916) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362444829) (lf 8781505941087655018510) (lf 4362444829) (lf 4362444829)) (lf 1892581) (lf 3539273))) (node (node (node (lf 11208351879) (lf 79173158928400) (lf 11208351879) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 139654620758136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8560262142083443769540) (lf 13429720636300764741676)) (node (node (lf 87420906365067) (lf 98959536488476) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458762415) (lf 950352990869733412) (lf 131404458762415) (lf 131404458762415)) (lf 123709085573321) (lf 17114816747)) (node (node (lf 117110136283269) (lf 6862999530218191224862) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 6125057697579801018376) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810643) (lf 3473695)) (node (node (lf 123705863905425) (lf 9371783757939645825076) (lf 123705863905425) (lf 123705863905425)) (node (lf 69823216705567) (lf 747687708834709540) (lf 69823216705567) (lf 69823216705567)) (lf 7047258181) (lf 3359063)))) (node (node (node (node (lf 1106053) (lf 3228021) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 12482773050) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592305) (lf 936842191719497770) (lf 4362592305) (lf 4362592305)) (lf 7986815079)) (node (node (lf 684626317392527492) (lf 819734305340571664) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315234853) (lf 1071972718918615048) (lf 7315234853) (lf 7315234853)) (lf 100344827939109294114897932) (lf 1144045712428351662)) (node (node (lf 26939175854089) (lf 954858784151683100) (lf 26939175854089) (lf 26939175854089)) (node (lf 91880723694654925561987088) (lf 950363986388828202) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 102762089264516544363790356) (lf 8523849793)) (node (node (lf 12282159239) (lf 11677319208) (lf 12282159239) (lf 12282159239)) (node (lf 16644489396) (lf 6493920523659648335884) (lf 16644489396) (lf 16644489396)) (lf 8389369885) (lf 3211569))) (node (node (node (lf 872488965) (lf 13087522846) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 113258019799104) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172896167502018) (lf 1099005863165591656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13282196222757368004648)) (node (node (lf 13624500363) (lf 10200776728) (lf 13624500363) (lf 13624500363)) (node (lf 1062946280693907596) (lf 122606285127700) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 100948774286038799349235726) (lf 136905641205973)) (node (node (lf 114908697043081) (lf 109955995140124) (lf 114908697043081) (lf 114908697043081)) (node (lf 133603213615283) (lf 950367286265937982) (lf 133603213615283) (lf 133603213615283)) (lf 1777815) (lf 3350935)) (node (node (lf 3959660571) (lf 810742499248603180) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 8707745985290935238668) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1013431976714764496) (lf 3326269))) (node (node (node (lf 13221601413) (lf 1335420) (lf 13221601413) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 13691224140) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877828) (lf 8707655929791062081578) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449960491)) (node (node (lf 112709673787525) (lf 113259898847256) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049810447) (lf 122606956314666) (lf 61026049810447) (lf 61026049810447)) (lf 53331750412365) (lf 17114783975)) (node (node (lf 29139004497941) (lf 14227767324) (lf 29139004497941) (lf 29139004497941)) (node (lf 7852171301) (lf 6493884492663606050824) (lf 7852171301) (lf 7852171301)) (lf 14564368585) (lf 3293461)) (node (node (lf 88521357582479) (lf 98967723868206) (lf 88521357582479) (lf 88521357582479)) (node (lf 8388976669) (lf 792721505279934484) (lf 8388976669) (lf 8388976669)) (lf 1876131) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 900799095143464976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288703019) (lf 950337595827666952) (lf 3288703019) (lf 3288703019)) (lf 5302231115) (lf 130307497500845)) (node (node (lf 113809185431687) (lf 112155286634524) (lf 113809185431687) (lf 113809185431687)) (node (lf 131403384971431) (lf 950367284521107492) (lf 131403384971431) (lf 131403384971431)) (lf 114912724066449) (lf 8389615733)) (node (node (lf 7822230218758660702340) (lf 837756396404949022) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578662) (lf 7674593206973476683784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2056415) (lf 3227941)) (node (node (lf 1008894837821472912) (lf 98964368523316) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015911309487) (lf 855774099891798052) (lf 105015911309487) (lf 105015911309487)) (lf 7315693605) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 113262180548666) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630403) (lf 882802294725836848) (lf 1630403) (lf 1630403)) (lf 6912794663)) (node (node (lf 900803498022609030) (lf 7822320286348798918672) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 97318390292621) (lf 950349690858405902) (lf 97318390292621) (lf 97318390292621)) (lf 114912724033677) (lf 7852679219)) (node (node (lf 44531361882121) (lf 98960341893148) (lf 44531361882121) (lf 44531361882121)) (node (lf 11215908654132547092496) (lf 1062965521945559082) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 9003002018649834406036) (lf 8389599297)) (node (node (lf 10330573011789929414664) (lf 524328) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228341811) (lf 765699906978791436) (lf 4228341811) (lf 4228341811)) (lf 794719) (lf 3227955))) (node (node (node (lf 1409392645) (lf 13087653934) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 15033172032) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 8560036937906308562980) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835915977)) (node (node (lf 42333143932939) (lf 774702707113295896) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189349415) (lf 950357387842568212) (lf 26941189349415) (lf 26941189349415)) (lf 131405666967755) (lf 1117027414004498644)) (node (node (lf 97317584773257) (lf 123151745286172) (lf 97317584773257) (lf 97317584773257)) (node (lf 8929061901273753084066) (lf 1044951125180874820) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 2023623) (lf 3293449)) (node (node (lf 12550660251) (lf 11543248940) (lf 12550660251) (lf 12550660251)) (node (lf 8389140539) (lf 792721504877281294) (lf 8389140539) (lf 8389140539)) (lf 1013431976446263456) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 139648916504700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218878664843) (lf 139651802185806) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107132035271) (lf 9003074054247129382960) (lf 128107132035271) (lf 128107132035271)) (lf 15906726059)) (node (node (lf 918828891447050372) (lf 86864103194652) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510375) (lf 116011228725310) (lf 97318524510375) (lf 97318524510375)) (lf 53331750412305) (lf 16712130793)) (node (node (lf 83417800140907063963435012) (lf 123153624596508) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148170901) (lf 7674485120582419595272) (lf 12148170901) (lf 12148170901)) (lf 16711950553) (lf 3473689)) (node (node (lf 8191075032088930599054) (lf 927837185984954414) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11658900736126092673052) (lf 936836693356052500) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 1990891) (lf 3457359))) (node (node (node (lf 40133852274697) (lf 1008885487810969616) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 950350789967396872) (lf 24741897609229) (lf 24741897609229)) (lf 13893197963) (lf 1957999)) (node (node (lf 96217938911371) (lf 783720896249823260) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 1071972720797663268) (lf 105015105872015) (lf 105015105872015)) (lf 1008921229322190992) (lf 8389566573)) (node (node (lf 2080579607) (lf 10603724830) (lf 2080579607) (lf 2080579607)) (node (lf 12282388647) (lf 8560081958509419560968) (lf 12282388647) (lf 12282388647)) (lf 2056395) (lf 3162407)) (node (node (lf 352291) (lf 954862085371232308) (lf 352291) (lf 352291)) (node (lf 140200551866543) (lf 1098968479770247204) (lf 140200551866543) (lf 140200551866543)) (lf 15906709733) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 30239724216359) (lf 12483264570) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681079912863791333380) (lf 1098976176351641650) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831)) (node (node (lf 2885787659) (lf 113259361976336) (lf 2885787659) (lf 2885787659)) (node (lf 130303739125901) (lf 950357387439915022) (lf 130303739125901) (lf 130303739125901)) (lf 8117504253868195217548) (lf 2007157)) (node (node (lf 79724190736521) (lf 837769590141796380) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879678096) (lf 1062965522348212272) (lf 11879678096) (lf 11879678096)) (lf 729111) (lf 3187075)) (node (node (lf 10805780631) (lf 109959484866600) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 6493992581253686394892) (lf 105015911276715) (lf 105015911276715)) (lf 1843423) (lf 3359031))) (node (node (node (lf 4630683653) (lf 102265520652346) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 7822338331533634011208) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503794375) (lf 8707655926492527198244) (lf 15503794375) (lf 15503794375)) (lf 128108541542600)) (node (node (lf 80999653353768227677749252) (lf 102264782405656) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637904994343) (lf 1062965520469164052) (lf 34637904994343) (lf 34637904994343)) (lf 131405532717199) (lf 2023543)) (node (node (lf 1543675923) (lf 927851479636181020) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 1062977069569114216) (lf 1482805) (lf 1482805)) (lf 6510288981) (lf 3260685)) (node (node (lf 1946329101) (lf 9371864818334892130348) (lf 1946329101) (lf 1946329101)) (node (lf 8389091373) (lf 1071944681774759950) (lf 8389091373) (lf 8389091373)) (lf 876647) (lf 3375433))) (node (node (node (lf 2617368583) (lf 83572547584016) (lf 2617368583) (lf 2617368583)) (node (lf 102816082649227) (lf 136354475212896) (lf 102816082649227) (lf 102816082649227)) (lf 128107668906181) (lf 15772246187)) (node (node (lf 43433863553039) (lf 927828389891653660) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015240155303) (lf 130856044986478) (lf 105015240155303) (lf 105015240155303)) (lf 12396644407632502259728) (lf 8523849851)) (node (node (lf 99516071190675) (lf 136347764326428) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148056213) (lf 747685508200841224) (lf 12148056213) (lf 12148056213)) (lf 16711884953) (lf 3522845)) (node (node (lf 8191210140077751713934) (lf 11677958190) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823350956087) (lf 6567779561946705330196) (lf 69823350956087) (lf 69823350956087)) (lf 8929278100447367282850) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 7527046280379342618640) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403964941) (lf 950357387037261832) (lf 59926403964941) (lf 59926403964941)) (lf 59928820162629) (lf 140203773485231)) (node (node (lf 7600842263877932630150) (lf 954857684640038940) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010555477762724118670) (lf 950363986120392742) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 696403) (lf 140204578824383)) (node (node (lf 10268893331) (lf 113260301500446) (lf 10268893331) (lf 10268893331)) (node (lf 16577388711) (lf 8560226073697495678984) (lf 16577388711) (lf 16577388711)) (lf 1810525) (lf 3162411)) (node (node (lf 1400995) (lf 139650057355316) (lf 1400995) (lf 1400995)) (node (lf 140200551833759) (lf 855775199403425830) (lf 140200551833759) (lf 140200551833759)) (lf 16443613413) (lf 3178861))))) (node (node (node (node (node (lf 90119) (lf 3285391) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1144014369366966326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019320927797406) (lf 801734202898137130) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15369543845)) (node (node (lf 110511187370119) (lf 810727102059282448) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315267629) (lf 1044951121154342920) (lf 7315267629) (lf 7315267629)) (lf 100344827939109294114947140) (lf 1144045712696983726)) (node (node (lf 9346855575561) (lf 95661806960668) (lf 9346855575561) (lf 9346855575561)) (node (lf 26941189333009) (lf 1098994318696153126) (lf 26941189333009) (lf 26941189333009)) (lf 1744981) (lf 9408965512754617893054)) (node (node (lf 12282159251) (lf 11543085096) (lf 12282159251) (lf 12282159251)) (node (lf 16711606425) (lf 720654015100207116) (lf 16711606425) (lf 16711606425)) (lf 6241820701) (lf 3326251))) (node (node (node (lf 1597587) (lf 1335324) (lf 1597587) (lf 1597587)) (node (lf 127005338427527) (lf 13690830912) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907571875973) (lf 1062957274937262148) (lf 125907571875973) (lf 125907571875973)) (lf 15503777959)) (node (node (lf 11476787339) (lf 83565568294936) (lf 11476787339) (lf 11476787339)) (node (lf 792728653582860428) (lf 1071972719321268238) (lf 792728653582860428) (lf 792728653582860428)) (lf 1695823) (lf 112434676543674628493180980)) (node (node (lf 114909770817679) (lf 1008908577555300380) (lf 114909770817679) (lf 114909770817679)) (node (lf 92487031319405306755432466) (lf 1062965522482430002) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1827033) (lf 3285391)) (node (node (lf 14563942553) (lf 6862972516317008347180) (lf 14563942553) (lf 14563942553)) (node (lf 1126004372998078618) (lf 7674638245168773726220) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 12986944728738600517712) (lf 3244349))) (node (node (node (lf 13221568645) (lf 15033720928) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 113263388508236) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 8707655927592038826022) (lf 44535120437257) (lf 44535120437257)) (lf 7449976939)) (node (node (lf 112709673787531) (lf 7822320290746845429784) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060943) (lf 116009618112550) (lf 61026184060943) (lf 61026184060943)) (lf 8781650092016033906830) (lf 16712130791)) (node (node (lf 12013707411) (lf 112158508154908) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 1099009165123027054) (lf 64324987412517) (lf 64324987412517)) (lf 5973286937) (lf 3178773)) (node (node (lf 10551960982613777399822) (lf 11543740460) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389140525) (lf 738678309751390228) (lf 8389140525) (lf 8389140525)) (lf 1925349) (lf 3375437))) (node (node (node (lf 13355835527) (lf 711647910256951312) (lf 13355835527) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 17046683772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7969930299079227113608) (lf 110016824868412175078228012)) (node (node (lf 96216999387275) (lf 102258474024988) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221903) (lf 1004399484933111844) (lf 131403519221903) (lf 131403519221903)) (lf 114912858284177) (lf 17114816699)) (node (node (lf 810731505810817156) (lf 98966650126366) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 6493992579054663139336) (lf 1499191) (lf 1499191)) (lf 1810635) (lf 3490079)) (node (node (lf 88521290481808) (lf 918833285130879028) (lf 88521290481808) (lf 88521290481808)) (node (lf 34638307647519) (lf 765702107344224292) (lf 34638307647519) (lf 34638307647519)) (lf 7047258149) (lf 3424599)))) (node (node (node (node (lf 1138821) (lf 3277173) (lf 1138821) (lf 1138821)) (node (lf 125906229436549) (lf 102262903406650) (lf 125906229436549) (lf 125906229436549)) (node (lf 532529) (lf 1062942981286101034) (lf 532529) (lf 532529)) (lf 7047274567)) (node (node (lf 7379382255801213173892) (lf 927820693310537744) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 1098994316682887176) (lf 59926403915789) (lf 59926403915789)) (lf 130306155323595) (lf 9372022478413690945710)) (node (node (lf 44531361898505) (lf 11677319196) (lf 44531361898505) (lf 44531361898505)) (node (lf 11215908654132681343016) (lf 950367284923760682) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 102762974726248130400632852) (lf 8523817025)) (node (node (lf 6715326495144419672198) (lf 900818886352863272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16644489368) (lf 8707529812508821061644) (lf 16644489368) (lf 16644489368)) (lf 15101305045) (lf 3309873))) (node (node (node (lf 1409359877) (lf 107214866432040) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1008922871206674496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7822338331541218279556) (lf 1071986464424575084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 13282128667113555558440)) (node (node (lf 7453250302387237781643) (lf 86871619387416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062944631225090188) (lf 950349691261059092) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 100949364644900102929465358) (lf 136905641205941)) (node (node (lf 97317584773261) (lf 112155286831132) (lf 97317584773261) (lf 97317584773261)) (node (lf 102816619585683) (lf 950373883335802942) (lf 102816619585683) (lf 102816619585683)) (lf 1728711) (lf 3547567)) (node (node (lf 3959676955) (lf 819749698503360556) (lf 3959676955) (lf 3959676955)) (node (lf 4362559541) (lf 9003074034455920082956) (lf 4362559541) (lf 4362559541)) (lf 8302034753247350751392) (lf 3350935))) (node (node (node (lf 11074183301) (lf 1015875) (lf 11074183301) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 1144026463994871884) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 8707664936990316838954) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040960235)) (node (node (lf 112711552868493) (lf 123155503644696) (lf 112711552868493) (lf 112711552868493)) (node (lf 61026049777679) (lf 116010289201200) (lf 61026049777679) (lf 61026049777679)) (lf 44535523155985) (lf 17114783927)) (node (node (lf 46731190542357) (lf 116556554731548) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852171285) (lf 7674476113383164837896) (lf 7852171285) (lf 7852171285)) (lf 16711885013) (lf 3375385)) (node (node (lf 105014166282391) (lf 810743598760230958) (lf 105014166282391) (lf 105014166282391)) (node (lf 11658630516849915559964) (lf 801728704534691860) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 1925351) (lf 3359055))) (node (node (node (lf 1122313) (lf 918813493921382416) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 950340894362599432) (lf 26941055131661) (lf 26941055131661)) (lf 13893214411) (lf 130307833233612)) (node (node (lf 96217938927759) (lf 113254932480028) (lf 96217938927759) (lf 96217938927759)) (node (lf 105015105904783) (lf 1044951123033391140) (lf 105015105904783) (lf 105015105904783)) (lf 123709085556881) (lf 8389566573)) (node (node (lf 954862087049461892) (lf 102265185058846) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 8560036922513145774088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1728715) (lf 3260709)) (node (node (lf 123156108083344) (lf 109963242962996) (lf 123156108083344) (lf 123156108083344)) (node (lf 105015911309471) (lf 882795697656070180) (lf 105015911309471) (lf 105015911309471)) (lf 7852564549) (lf 3539291)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 954865383906115642) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1663171) (lf 1062946279820984368) (lf 1663171) (lf 1663171)) (lf 16040927463)) (node (node (lf 900803498022609028) (lf 109960827043856) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304007577771) (lf 950350790370050062) (lf 130304007577771) (lf 130304007577771)) (lf 130306155323533) (lf 16443662515)) (node (node (lf 44533509398541) (lf 918833285130780700) (lf 44533509398541) (lf 44533509398541)) (node (lf 97318524526737) (lf 1071972721200316458) (lf 97318524526737) (lf 97318524526737)) (lf 9002984002601856041108) (lf 8389402689)) (node (node (lf 1261056275853262868) (lf 8322023464) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4228341803) (lf 792721504743063564) (lf 4228341803) (lf 4228341803)) (lf 778319) (lf 3277107))) (node (node (node (lf 2483134469) (lf 95665833664558) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 16643981376) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 6494019616045590200356) (lf 1630279) (lf 1630279)) (lf 136904835899593)) (node (node (lf 42334217674763) (lf 95667712540696) (lf 42334217674763) (lf 42334217674763)) (node (lf 34637904994347) (lf 950363984912433172) (lf 34637904994347) (lf 34637904994347)) (lf 131405666967751) (lf 1117027414004498612)) (node (node (lf 114909770817673) (lf 524316) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929043885775664726162) (lf 1062965523690389572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1630359) (lf 3178765)) (node (node (lf 12550627475) (lf 7822320301741961707564) (lf 12550627475) (lf 12550627475)) (node (lf 3959857181) (lf 855771899660582926) (lf 3959857181) (lf 3959857181)) (lf 843877) (lf 3260741))) (node (node (node (lf 1105927) (lf 139651063988348) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 123159530176596) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912455614601) (lf 8707718984583891894322) (lf 114912455614601) (lf 114912455614601)) (lf 16846282987)) (node (node (lf 1171471) (lf 774706000279355420) (lf 1171471) (lf 1171471)) (node (lf 105015240155307) (lf 122608298491966) (lf 105015240155307) (lf 105015240155307)) (lf 53331750395977) (lf 16712114409)) (node (node (lf 83418980840614172431630340) (lf 16643981340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16443154611) (lf 720657313366704136) (lf 16443154611) (lf 16443154611)) (lf 15101272217) (lf 3522841)) (node (node (lf 8191210140627843104918) (lf 11677466670) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 1062937482922655764) (lf 1564735) (lf 1564735)) (lf 1925315) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 9664004112) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964965) (lf 950352988990685192) (lf 59926403964965) (lf 59926403964965)) (lf 8634004080183119200394) (lf 69826438094895)) (node (node (lf 96217938911367) (lf 810742494416699420) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746023) (lf 1098994318561935396) (lf 131404458746023) (lf 131404458746023)) (lf 1008921229322158224) (lf 8523800687)) (node (node (lf 1677910023) (lf 86869740617758) (lf 1677910023) (lf 1677910023)) (node (lf 12819292327) (lf 7674647250169005228040) (lf 12819292327) (lf 12819292327)) (lf 1663131) (lf 3211559)) (node (node (lf 417827) (lf 1008905280899776564) (lf 417827) (lf 417827)) (node (lf 140200551866527) (lf 765703206855852070) (lf 140200551866527) (lf 140200551866527)) (lf 16443580645) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553314) (lf 927851479636181056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681115941660810297348) (lf 882809991307231294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577847527)) (node (node (lf 2885804043) (lf 116557896908816) (lf 2885804043) (lf 2885804043)) (node (lf 97318390243469) (lf 950363984509779982) (lf 97318390243469) (lf 97318390243469)) (lf 8707800064226900869260) (lf 68727597867093)) (node (node (lf 114908697059469) (lf 12214255644) (lf 114908697059469) (lf 114908697059469)) (node (lf 1466419) (lf 950363986925699122) (lf 1466419) (lf 1466419)) (lf 581655) (lf 3219847)) (node (node (lf 88520954912905) (lf 15033172008) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911211163) (lf 8707601870102859120652) (lf 105015911211163) (lf 105015911211163)) (lf 1827023) (lf 3408183))) (node (node (node (lf 4630814725) (lf 13087752250) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 112163608428616) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 9002812838871671652388) (lf 13893165191) (lf 13893165191)) (lf 1117020816129425608)) (node (node (lf 81000834017446539126980612) (lf 900803493190172696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 1071972719723921428) (lf 26941189316623) (lf 26941189316623)) (lf 131405532684431) (lf 8121147447)) (node (node (lf 1812111379) (lf 954873077803057180) (lf 1812111379) (lf 1812111379)) (node (lf 3557187621) (lf 1071984268823871592) (lf 3557187621) (lf 3557187621)) (lf 5973385289) (lf 3293453)) (node (node (lf 10478164980977407000588) (lf 113261241024556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389091357) (lf 1098966279539032078) (lf 8389091357) (lf 8389091357)) (lf 942183) (lf 3408201))) (node (node (node (lf 9597689991) (lf 79167521783824) (lf 9597689991) (lf 9597689991)) (node (lf 6862972516324592599178) (lf 15033401440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 128106595131529) (lf 9224444023324234301610)) (node (node (lf 43433863667727) (lf 954849988058529820) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 134154579869812) (lf 97318524477583) (lf 97318524477583)) (lf 12396644407632368042000) (lf 8389615675)) (node (node (lf 117110136283283) (lf 7527046288075924013086) (lf 117110136283283) (lf 117110136283283)) (node (lf 16443154597) (lf 792721504474628104) (lf 16443154597) (lf 16443154597)) (lf 761883) (lf 3359007)) (node (node (lf 88521357598865) (lf 837768491032854580) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738356146207) (lf 9002749779680795328532) (lf 35738356146207) (lf 35738356146207)) (lf 1876069) (lf 3424597))) (node (node (node (lf 79791760605869319544422404) (lf 6862972500923845558288) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703013) (lf 950363984107126792) (lf 3288703013) (lf 3288703013)) (lf 44535388872717) (lf 140203773452495)) (node (node (lf 7600842271574581174410) (lf 11543085084) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8781442908838841073806) (lf 950367284655325222) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1745107) (lf 1148555360443678942)) (node (node (lf 10671562903) (lf 123155906297886) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841255) (lf 8707800026287440527368) (lf 105015642841255) (lf 105015642841255)) (lf 6510321749) (lf 3195179)) (node (node (lf 1466531) (lf 1144013269855338548) (lf 1466531) (lf 1466531)) (node (lf 140200551768223) (lf 882796797167697958) (lf 140200551768223) (lf 140200551768223)) (lf 15906676933) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 88255274414894044026257412) (lf 900822184887844922) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592305) (lf 855777398426681386) (lf 4362592305) (lf 4362592305)) (lf 1892455)) (node (node (lf 84122371432581) (lf 98965710602256) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416781) (lf 1044957718224109576) (lf 59926672416781) (lf 59926672416781)) (lf 100344237589254090412032012) (lf 1076488969238724782)) (node (node (lf 26939175854093) (lf 900815587817930780) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416622097) (lf 950356289807319082) (lf 35737416622097) (lf 35737416622097)) (lf 64327135043605) (lf 8523849849)) (node (node (lf 10671546503) (lf 95661806960680) (lf 10671546503) (lf 10671546503)) (node (lf 16711590041) (lf 6493893502061884063756) (lf 16711590041) (lf 16711590041)) (lf 8389369933) (lf 3457327))) (node (node (node (lf 7158066364012550996100) (lf 1597468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 954876376337989696) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377247941) (lf 1098986071956291652) (lf 125908377247941) (lf 125908377247941)) (lf 1908841)) (node (node (lf 13624270987) (lf 810731499300290584) (lf 13624270987) (lf 13624270987)) (node (lf 1062946280693907620) (lf 1098994317085540366) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 61028331806735) (lf 136905641320661)) (node (node (lf 114910844559503) (lf 12482723868) (lf 114910844559503) (lf 114910844559503)) (node (lf 102816619602099) (lf 1071972721737187378) (lf 102816619602099) (lf 102816619602099)) (lf 1777863) (lf 3318163)) (node (node (lf 7969714099905612644488) (lf 95669054717996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998013082) (lf 8707655913298387664908) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 123709890896033) (lf 3277117))) (node (node (node (lf 10000375941) (lf 16644595832) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 116561923440716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 9002947947960004640806) (lf 57729259970569) (lf 57729259970569)) (lf 7315742763)) (node (node (lf 112711552835723) (lf 109961363914776) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770743823) (lf 122606687879206) (lf 34637770743823) (lf 34637770743823)) (lf 1712209) (lf 16712130743)) (node (node (lf 7748434236364146507923) (lf 954876376337989660) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 5239505895649074839560) (lf 64324987412501) (lf 64324987412501)) (lf 8120901657) (lf 3227925)) (node (node (lf 10551960982613777367054) (lf 139649520484396) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389140509) (lf 747685509006147604) (lf 8389140509) (lf 8389140509)) (lf 1990885) (lf 3391821))) (node (node (node (lf 11208417415) (lf 837748699420753936) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 116009886015530) (lf 1417261) (lf 1417261)) (lf 8560262138234951729288) (lf 13429788191944442740780)) (node (node (lf 87420906365063) (lf 4295295004) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015105904807) (lf 950357388916310052) (lf 105015105904807) (lf 105015105904807)) (lf 123709085573265) (lf 16846315707)) (node (node (lf 954846693886673028) (lf 810734802667208734) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 8560027915313891016712) (lf 34638307680295) (lf 34638307680295)) (lf 2056413) (lf 3178789)) (node (node (lf 123156108132504) (lf 927840484519837748) (lf 123156108132504) (lf 123156108132504)) (node (lf 69823216672815) (lf 792723705108496420) (lf 69823216672815) (lf 69823216672815)) (lf 7852630117) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 109963645616186) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 1098971778305130538) (lf 565315) (lf 565315)) (lf 7047274535)) (node (node (lf 900799099506311300) (lf 9664200720) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7315234829) (lf 950352989259120652) (lf 7315234829) (lf 7315234829)) (lf 114912724082829) (lf 1990771)) (node (node (lf 44533509398543) (lf 95665833492508) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215841098488869093392) (lf 950373881993625642) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9003002018649834406084) (lf 8523620417)) (node (node (lf 1253401) (lf 954862082686615592) (lf 1253401) (lf 1253401)) (node (lf 16644472984) (lf 738678309214519308) (lf 16644472984) (lf 16644472984)) (lf 15101305037) (lf 3326257))) (node (node (node (lf 2483101701) (lf 8322048040) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 14227767360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1099008062188847212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282196222757367775272)) (node (node (lf 1155085) (lf 83567179005976) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 950350790772703252) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 100949364644900102929432590) (lf 136905641074869)) (node (node (lf 114909770817677) (lf 113254932676636) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213631667) (lf 1044951124778221630) (lf 133603213631667) (lf 133603213631667)) (lf 2023635) (lf 3178761)) (node (node (lf 10671579283) (lf 7527109346167288709164) (lf 10671579283) (lf 10671579283)) (node (lf 4362559533) (lf 720657313769357326) (lf 4362559533) (lf 4362559533)) (lf 1013431976714764448) (lf 3547567))) (node (node (node (lf 13221666949) (lf 1597564) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 123159127523406) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99135754527527676485877768) (lf 8707718980185845383210) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846266603)) (node (node (lf 112711552835717) (lf 10201563160) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943850287122169870) (lf 122607358967856) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 53331750412361) (lf 2039929)) (node (node (lf 46732801155093) (lf 15033171996) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987297813) (lf 720654014831771656) (lf 64324987297813) (lf 64324987297813)) (lf 14564368537) (lf 3408153)) (node (node (lf 105014166282383) (lf 819750798014988334) (lf 105014166282383) (lf 105014166282383)) (node (lf 11658900736126495391788) (lf 855771900063236116) (lf 11658900736126495391788) (lf 11658900736126495391788)) (lf 1990887) (lf 3408207))) (node (node (node (lf 40133315338247) (lf 927820693310341136) (lf 40133315338247) (lf 40133315338247)) (node (lf 59926672416811) (lf 950349690455752712) (lf 59926672416811) (lf 59926672416811)) (lf 15772262603) (lf 130307833233580)) (node (node (lf 113810124972175) (lf 327708) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458746027) (lf 1044957720103157796) (lf 131404458746027) (lf 131404458746027)) (lf 123709085524113) (lf 1024117)) (node (node (lf 954862087250813060) (lf 837756400431480862) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512784544503480342) (lf 7674611221371986198536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 2056403) (lf 3309861)) (node (node (lf 303139) (lf 112162266251316) (lf 303139) (lf 303139)) (node (lf 140200551866551) (lf 1062939682751217700) (lf 140200551866551) (lf 140200551866551)) (lf 7852564517) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 123157785346106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1098975076840013872) (lf 1613893) (lf 1613893)) (lf 16577798375)) (node (node (lf 1138699) (lf 112159850332176) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 950352989393338382) (lf 95119232770189) (lf 95119232770189)) (lf 130305886822541) (lf 16577880243)) (node (node (lf 44533509398537) (lf 12080021532) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879694508) (lf 1098994318964588586) (lf 11879694508) (lf 11879694508)) (lf 9003002017000365523092) (lf 8120967233)) (node (node (lf 1261056275853262856) (lf 954873077803057192) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 3959840811) (lf 855771899526365196) (lf 3959840811) (lf 3959840811)) (lf 1040479) (lf 3309875))) (node (node (node (lf 4630618117) (lf 12215148598) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 1015872) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 8707628904894762926116) (lf 5302198343) (lf 5302198343)) (lf 1117020816129425608)) (node (node (lf 42333143965709) (lf 810731504132325400) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349391) (lf 950367283447365652) (lf 26941189349391) (lf 26941189349391)) (lf 131405666967695) (lf 9150688575524852891828)) (node (node (lf 114910844690577) (lf 136347495432220) (lf 114910844690577) (lf 114910844690577)) (node (lf 8929061900174174208146) (lf 1071972722945146948) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 2023575) (lf 3195149)) (node (node (lf 12550627467) (lf 109962706092076) (lf 12550627467) (lf 12550627467)) (node (lf 8389091381) (lf 936836692953399310) (lf 8389091381) (lf 8389091381)) (lf 876645) (lf 3293509))) (node (node (node (lf 1006706695) (lf 684626312492679184) (lf 1006706695) (lf 1006706695)) (node (lf 102815948431499) (lf 14228095060) (lf 102815948431499) (lf 102815948431499)) (lf 128107132035269) (lf 16040943819)) (node (node (lf 25840603766799) (lf 900806791724777500) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524510351) (lf 129756533358700) (lf 97318524510351) (lf 97318524510351)) (lf 44535388905489) (lf 16712016089)) (node (node (lf 83418980840616371454885892) (lf 1015836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 99517816152213) (lf 7674512142180183867400) (lf 99517816152213) (lf 99517816152213)) (lf 16711885001) (lf 3391773)) (node (node (lf 8191210140627843104910) (lf 123156980039726) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823350956091) (lf 1071944682177413140) (lf 69823350956091) (lf 69823350956091)) (lf 1925283) (lf 3293521))) (node (node (node (lf 40134926082057) (lf 79173159026704) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251149) (lf 950356287525617672) (lf 3020251149) (lf 3020251149)) (lf 1679437) (lf 13503584176538450182190)) (node (node (lf 113811198828687) (lf 819749693805658140) (lf 113811198828687) (lf 113811198828687)) (node (lf 131403384938639) (lf 950352991003951142) (lf 131403384938639) (lf 131403384938639)) (lf 1008921229187940496) (lf 8523735103)) (node (node (lf 3691192343) (lf 109961766567966) (lf 3691192343) (lf 3691192343)) (node (lf 12819292311) (lf 7674701293364533772296) (lf 12819292311) (lf 12819292311)) (lf 2056347) (lf 3227943)) (node (node (lf 1351843) (lf 136351522422836) (lf 1351843) (lf 1351843)) (node (lf 105015642808479) (lf 792724804620124198) (lf 105015642808479) (lf 105015642808479)) (lf 15638241477) (lf 3162467)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 13422362688) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 1062953976402378814) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040911047)) (node (node (lf 9597722763) (lf 9664692240) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577765) (lf 950367283044712462) (lf 130304007577765) (lf 130304007577765)) (lf 8707854109071898132620) (lf 68727329169461)) (node (node (lf 88520417992841) (lf 100063880069148) (lf 88520417992841) (lf 88520417992841)) (node (lf 92484965266054652776169490) (lf 950367285460631602) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 974871) (lf 3227907)) (node (node (lf 10805780629) (lf 123153624596520) (lf 10805780629) (lf 10805780629)) (node (lf 138001528610987) (lf 6494019602851450667020) (lf 138001528610987) (lf 138001528610987)) (lf 2089183) (lf 3424567))) (node (node (node (lf 9463472261) (lf 1335360) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 113263120072776) (lf 57727649128485) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 6494019617145101828134) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136355080093896)) (node (node (lf 81000834017453136196747268) (lf 927825091357048856) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61026184060967) (lf 1098994317488193556) (lf 61026184060967) (lf 61026184060967)) (lf 8781650092566125297862) (lf 8523800631)) (node (node (lf 3422724115) (lf 13422362652) (lf 3422724115) (lf 3422724115)) (node (lf 3557187605) (lf 1099005866588143720) (lf 3557187605) (lf 3557187605)) (lf 5973385241) (lf 3326221)) (node (node (lf 1302559) (lf 954857687324721196) (lf 1302559) (lf 1302559)) (node (lf 4362510365) (lf 7010510423617259749390) (lf 4362510365) (lf 4362510365)) (lf 942187) (lf 3424585))) (node (node (node (lf 11208302727) (lf 774698303697944592) (lf 11208302727) (lf 11208302727)) (node (lf 8633913991695816810658) (lf 139653010145376) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 128107668971721) (lf 68726792233005)) (node (node (lf 81604190059559036492267526) (lf 10603446300) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403519221927) (lf 134155385176180) (lf 131403519221927) (lf 131403519221927)) (lf 123709085573325) (lf 8523833451)) (node (node (lf 99516071190661) (lf 774706005648179230) (lf 99516071190661) (lf 99516071190661)) (node (lf 16443154581) (lf 1062937482117349384) (lf 16443154581) (lf 16443154581)) (lf 614427) (lf 3408159)) (node (node (lf 123705863954585) (lf 7527109350565335220276) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823350956079) (lf 8707655917696434176020) (lf 69823350956079) (lf 69823350956079)) (lf 7315726437) (lf 3473749))) (node (node (node (lf 79791760605869320014209030) (lf 783705504295010320) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 950367282642059272) (lf 26941055082509) (lf 26941055082509)) (lf 59928820162573) (lf 140203773452463)) (node (node (lf 7600842271574581174406) (lf 1116987273641295900) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1450033) (lf 1044951123167608870) (lf 1450033) (lf 1450033)) (lf 1728707) (lf 1148555360443547838)) (node (node (lf 10268893319) (lf 10604216350) (lf 10268893319) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 8781587002582412951560) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510321693) (lf 3244331)) (node (node (lf 1351717) (lf 837769594571014198) (lf 1351717) (lf 1351717)) (node (lf 860289795624386718) (lf 1062940782262845478) (lf 860289795624386718) (lf 860289795624386718)) (lf 15906676901) (lf 3309933))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 954865381221597242) (lf 99517413499013) (lf 99517413499013)) (node (lf 532543) (lf 882798996190953514) (lf 532543) (lf 532543)) (lf 7449944167)) (node (node (lf 110511187435657) (lf 810727106085814288) (lf 110511187435657) (lf 110511187435657)) (node (lf 3020201997) (lf 1062965519663857672) (lf 3020201997) (lf 3020201997)) (lf 100344827939109294114947084) (lf 1144045712696787118)) (node (node (lf 44531361898509) (lf 918829986595848220) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416572945) (lf 950357389318963242) (lf 35737416572945) (lf 35737416572945)) (lf 102762974726248130400632900) (lf 8523849825)) (node (node (lf 12282224791) (lf 918829986595848232) (lf 12282224791) (lf 12282224791)) (node (lf 12215287960) (lf 7674485122781442850828) (lf 12215287960) (lf 12215287960)) (lf 6241755165) (lf 3178801))) (node (node (node (lf 1089541) (lf 8322048028) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 13825065024) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117111747289221) (lf 1098992669026058320) (lf 117111747289221) (lf 117111747289221)) (lf 66527500509225)) (node (node (lf 11476885643) (lf 83567178907672) (lf 11476885643) (lf 11476885643)) (node (lf 8707655931444491223180) (lf 116009215361044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 100949364644900102929465414) (lf 136905641320629)) (node (node (lf 88520417976457) (lf 102262903357468) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816485367955) (lf 1098994319501459506) (lf 102816485367955) (lf 102816485367955)) (lf 2023641) (lf 3326211)) (node (node (lf 2080612379) (lf 6862999537914772619308) (lf 2080612379) (lf 2080612379)) (node (lf 1126002723126591642) (lf 9002803818478277361676) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 123709622460577) (lf 3309885))) (node (node (node (lf 11074117765) (lf 1015843) (lf 11074117765) (lf 11074117765)) (node (lf 90068884532267570048622626) (lf 123158993305676) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874249) (lf 9003074048749571244070) (lf 57729796874249) (lf 57729796874249)) (lf 7449960523)) (node (node (lf 95117487743109) (lf 112160387203096) (lf 95117487743109) (lf 95117487743109)) (node (lf 61027123585067) (lf 116009886548010) (lf 61027123585067) (lf 61027123585067)) (lf 44535523156041) (lf 17114783987)) (node (node (lf 1220629) (lf 13825064988) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 720652915320127496) (lf 3557072917) (lf 3557072917)) (lf 15101272277) (lf 3277077)) (node (node (lf 105014166282395) (lf 6862999539014284247086) (lf 105014166282395) (lf 105014166282395)) (node (lf 8389042205) (lf 765699907515662356) (lf 8389042205) (lf 8389042205)) (lf 1876163) (lf 3440973))) (node (node (node (lf 13356032135) (lf 79169132494864) (lf 13356032135) (lf 13356032135)) (node (lf 26941055131685) (lf 950336496316022792) (lf 26941055131685) (lf 26941055131685)) (lf 8560262142083443769480) (lf 130307900154029)) (node (node (lf 96216999387271) (lf 109955994943516) (lf 96216999387271) (lf 96216999387271)) (node (lf 96218744414351) (lf 950363985986175012) (lf 96218744414351) (lf 96218744414351)) (lf 123709085556937) (lf 16846250171)) (node (node (lf 954862087250813074) (lf 819741997895434270) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437260579116744491030) (lf 6494001586253917896712) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1810587) (lf 3195173)) (node (node (lf 123156108132496) (lf 12080119860) (lf 123156108132496) (lf 123156108132496)) (node (lf 69823216672799) (lf 801730904363253796) (lf 69823216672799) (lf 69823216672799)) (lf 7315693637) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3342709) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 112162668904506) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1614019) (lf 801737501433020464) (lf 1614019) (lf 1614019)) (lf 7449927719)) (node (node (lf 900803497552822404) (lf 79173159223312) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292645) (lf 950340894765252622) (lf 97318390292645) (lf 97318390292645)) (lf 130306155323589) (lf 8255348851)) (node (node (lf 26939175837705) (lf 837768490630152220) (lf 26939175837705) (lf 26939175837705)) (node (lf 11215908654132681342992) (lf 1044951123436044330) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8117540287063797563540) (lf 8389599329)) (node (node (lf 1261021641035644936) (lf 12080021544) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1531963) (lf 747685508469276684) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3162419))) (node (node (node (lf 4630585349) (lf 837765199141748782) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 116556554731584) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 6494001601647080685604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282196222757233557544)) (node (node (lf 24740957888523) (lf 954846689523728408) (lf 24740957888523) (lf 24740957888523)) (node (lf 1433647) (lf 950352989795991572) (lf 1433647) (lf 1433647)) (lf 100949364644899552838074382) (lf 134705544077493)) (node (node (lf 114910844559501) (lf 116553870213148) (lf 114910844559501) (lf 114910844559501)) (node (lf 6863008549520194945170) (lf 1071972722542493758) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1728663) (lf 3260681)) (node (node (lf 10671579275) (lf 837764097012875308) (lf 10671579275) (lf 10671579275)) (node (lf 4362559517) (lf 738678309348737038) (lf 4362559517) (lf 4362559517)) (lf 1013431976714698912) (lf 3178821))) (node (node (node (lf 13221798021) (lf 17047249022) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 13825441870) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147973) (lf 8707746005082144538672) (lf 128106595147973) (lf 128106595147973)) (lf 15906726091)) (node (node (lf 918813498284261508) (lf 1143997876692549656) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 116010423418930) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 44535523123217) (lf 8121131113)) (node (node (lf 46732801187861) (lf 1117015860944044060) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170917) (lf 6493893499862860808200) (lf 12148170917) (lf 12148170917)) (lf 15101272265) (lf 3424537)) (node (node (lf 105014031999119) (lf 837765196524503086) (lf 105014031999119) (lf 105014031999119)) (node (lf 11658900732827557789724) (lf 882793497827508244) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 1892547) (lf 3440975))) (node (node (node (lf 22541666230281) (lf 954842291477217296) (lf 22541666230281) (lf 22541666230281)) (node (lf 3020251173) (lf 1004392885984198664) (lf 3020251173) (lf 3020251173)) (lf 13758980235) (lf 1067481769849749676)) (node (node (lf 113811198713999) (lf 8321826844) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384971407) (lf 1062965521542905892) (lf 131403384971407) (lf 131403384971407)) (lf 941365585509941392) (lf 1024109)) (node (node (lf 1237015) (lf 927828389891932190) (lf 1237015) (lf 1237015)) (node (lf 12819292339) (lf 7674638242969750470664) (lf 12819292339) (lf 12819292339)) (lf 1728667) (lf 3326245)) (node (node (lf 319523) (lf 113261777895476) (lf 319523) (lf 319523)) (node (lf 105015911243935) (lf 1071946882005975076) (lf 105015911243935) (lf 105015911243935)) (lf 6778560549) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 855781796473192498) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863)) (node (node (lf 1006739467) (lf 918813497142902800) (lf 1006739467) (lf 1006739467)) (node (lf 130303739125925) (lf 950356287928270862) (lf 130303739125925) (lf 130303739125925)) (lf 8707854109071898132676) (lf 9224480056519836713138)) (node (node (lf 10035389090457605750796) (lf 98964368424988) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11879694480) (lf 1044957720908464176) (lf 11879694480) (lf 11879694480)) (lf 974937) (lf 3162371)) (node (node (lf 1261056275853246472) (lf 13422362664) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 34638576115755) (lf 6272631652368769122316) (lf 34638576115755) (lf 34638576115755)) (lf 778271) (lf 3326259))) (node (node (node (lf 2483200005) (lf 13087719478) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 17046683712) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893181639) (lf 8560081973902582349860) (lf 13893181639) (lf 13893181639)) (lf 136355080093924)) (node (node (lf 42334217805837) (lf 837753097870065688) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060971) (lf 1044951121959649300) (lf 61026184060971) (lf 61026184060971)) (lf 113813078204559) (lf 1103514964915290292)) (node (node (lf 7674638247921714299016) (lf 8322023452) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8929061901273685835922) (lf 1098994320709419076) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 9076798002143725928598) (lf 3244301)) (node (node (lf 15944730714125) (lf 112161729380396) (lf 15944730714125) (lf 15944730714125)) (node (lf 3959791645) (lf 1062937482520002574) (lf 3959791645) (lf 3959791645)) (lf 942181) (lf 3342661))) (node (node (node (lf 2617319431) (lf 7822104113566684741648) (lf 2617319431) (lf 2617319431)) (node (lf 129205167038635) (lf 139652204838996) (lf 129205167038635) (lf 129205167038635)) (lf 114912455598217) (lf 16040943787)) (node (node (lf 43432789811215) (lf 918821190502694940) (lf 43432789811215) (lf 43432789811215)) (node (lf 131403519221931) (lf 129757338665068) (lf 131403519221931) (lf 131403519221931)) (lf 12396576851988690042896) (lf 1121531563521933528)) (node (node (lf 83418980840616371656237060) (lf 17046683676) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573477) (lf 738678308946083848) (lf 134702322573477) (lf 134702322573477)) (lf 14564270233) (lf 3440925)) (node (node (lf 8191210140627843072142) (lf 1008901982364893230) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738356211743) (lf 1098966279941685268) (lf 35738356211743) (lf 35738356211743)) (lf 1990851) (lf 3375445))) (node (node (node (lf 79790579942186610048679940) (lf 1143993478645350416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315234859) (lf 1004399483054063624) (lf 7315234859) (lf 7315234859)) (lf 42336231399437) (lf 140203773485263)) (node (node (lf 6420178585566483398790) (lf 918828887084204060) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131404458745999) (lf 950357389050527782) (lf 131404458745999) (lf 131404458745999)) (lf 1728595) (lf 115457101795695841518534718)) (node (node (lf 3691241495) (lf 112160789856286) (lf 3691241495) (lf 3691241495)) (node (lf 12282290327) (lf 7674728314962298044424) (lf 12282290327) (lf 12282290327)) (lf 9224371956932425629850) (lf 3326247)) (node (node (lf 1368227) (lf 12080611380) (lf 1368227) (lf 1368227)) (node (lf 140200551833775) (lf 801732003874881574) (lf 140200551833775) (lf 140200551833775)) (lf 15638241445) (lf 3342697)))) (node (node (node (node (lf 1597579) (lf 3506559) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 109959484866624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 1071961175657136190) (lf 117111747322053) (lf 117111747322053)) (lf 16040911015)) (node (node (lf 10403029131) (lf 139647641436176) (lf 10403029131) (lf 10403029131)) (node (lf 130304007577741) (lf 1044951121556996110) (lf 130304007577741) (lf 130304007577741)) (lf 8707854107422429315212) (lf 112434676557187077582389300)) (node (node (lf 97316511015049) (lf 102258876825628) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031319406406334308386) (lf 950373882530496562) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 103367511432038938879508502) (lf 3252619)) (node (node (lf 10268876937) (lf 1015848) (lf 10268876937) (lf 10268876937)) (node (lf 855786745484361882) (lf 8707628891700623392780) (lf 855786745484361882) (lf 855786745484361882)) (lf 1826975) (lf 3506487))) (node (node (node (lf 10000343173) (lf 1597504) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 13422788680) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 6567833615037838524454) (lf 1646665) (lf 1646665)) (lf 136355080077512)) (node (node (lf 81000834017453136398098436) (lf 10201071640) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 116009483894820) (lf 34637904994319) (lf 34637904994319)) (lf 8191291231262545068174) (lf 16712130803)) (node (node (lf 3422773267) (lf 927853678659469340) (lf 3422773267) (lf 3422773267)) (node (lf 7852171315) (lf 1071986467847127148) (lf 7852171315) (lf 7852171315)) (lf 6510288921) (lf 3293455)) (node (node (lf 10551960965571011592206) (lf 123156845821996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389140533) (lf 7674638246268285353998) (lf 8389140533) (lf 8389140533)) (lf 106994141370981130044981282) (lf 3457353))) (node (node (node (lf 10134610055) (lf 9663905808) (lf 10134610055) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 16644014200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 128107132035209) (lf 13429788191944845590572)) (node (node (lf 81605370723237347941498886) (lf 95660598951964) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155279) (lf 950350791846445092) (lf 105015240155279) (lf 105015240155279)) (lf 114912858316945) (lf 17114816755)) (node (node (lf 117110136316053) (lf 783713200876404766) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 1098966279136378888) (lf 134702322458773) (lf 134702322458773)) (lf 104576584825608356753915930) (lf 3440927)) (node (node (lf 123705863954577) (lf 837768495059386420) (lf 123705863954577) (lf 123705863954577)) (node (lf 69823350956063) (lf 9002812830075578630164) (lf 69823350956063) (lf 69823350956063)) (lf 7852597349) (lf 3539285))) (node (node (node (lf 79791760605869320014209028) (lf 95667175669776) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 59926672416805) (lf 936823494854443016) (lf 59926672416805) (lf 59926672416805)) (lf 51132458639373) (lf 140203773255855)) (node (node (lf 7600842271574514024582) (lf 94566321848348) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189365801) (lf 1062965521677123622) (lf 26941189365801) (lf 26941189365801)) (lf 1990867) (lf 1148555359906676926)) (node (node (lf 12282175639) (lf 139648580960286) (lf 12282175639) (lf 12282175639)) (node (lf 12282405017) (lf 9002947931467330224136) (lf 12282405017) (lf 12282405017)) (lf 6241820749) (lf 3260715)) (node (node (lf 88253503491431971867082756) (lf 12214337590) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196298414) (lf 1071947981517602854) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16443547845) (lf 3342701))))))
set_option maxRecDepth 524288 in
private def p19472 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d2c5b681f10c02086c1058b6f03ea084c004804b16aa0cc42058c9286632db41058b6f03ea0abc31f82b70452187c5be421b83ea0ce43bc821b071e1c6c1328331042600343b98b7f0d6a0b5414b8b73072a2db23b9c33903ea0cc4109804b0ffd0cc638d82650ef2086c0fa85fd0ee62db41ca833116e51c6e19c820b16de07d4107820d0bfa011c5bd871b19490cc61c7833907262dd41b78331065e1a4c0a18b7f0fff0d2c5aa477b8e521ffa3b8c8150ee11de60f88b6d067207d43bc87730bfa0a5c107477983ea099464a820c8ee71ad4652898716fd086e19c820b16de07d410d8265041e08342fe804716f61c6e1428b4a84370ce46538b7704162dbc0fa88790bfa083c10982a1052e0034008802700962d2c5b68b5501320d2c19e8b7f16e61a4c199836319320dc41aa8b690ef21dec38c871b0ee6086c35982370da62de243cc339194e2ddc20681f516f61ad45bf85e510f232944c38b6d18c6084c013804700962d2c5aa80990902290c643824a98c71ad45bf8ca5130e2db45bd85e50672082c0fa85c5067e0d2c3788b7316aa318c62c87f919321c643bc8354994f07d40278603042532965bd833903ea32141068b77008e329243cc6b516fe2dec19c820b16de07d432086430c8a2df45b68987190a08345bb800b008e097c5a5849b05de120443c498796f60ce41058b6f03ea0a545a5833f06962dcc5aa804b0286084c2e285f70c06316419a8b7916ee126c1b8836f049e12045b4898716e91ad65bd833904162dbc0fa8601041e084c0068011004e011c027804b16962ddc24d8b5509021ad432086430c8a2df45b6833d16e61a4c16a83330bb20e6412783710c262dd45b48b79130f08dc15c89868d6b2dec2f38481081a180419c81f50cc21fec38f87b1083a140c0a6833d16e61a4c35a83330706231a3bac71f0ee932965a5849b090226da651c5fd05062dea650c6ef1469327e20880630976187421e4c9d8c8a091a64dc66b0c9f1934327857686ab0994105835516dd32665b68b6f0c7e0acc1bd8b74992f1dc440a8786992b011c5a5820b05022dba1aac355048e2d2c32282a116f50d5604c826b0489086e206821b0b6618143078a430bb22df4240864b16f5082e1aa820a894307d41688c95042217042e184a0992b002400582290b96097a350c6a10f1e20544034793827a0c72391c7230f25324e0dc809904ea0f2c1228c870f4132466438732991f103c027860308593236207804f0c0610ba3a4c54b0a251c963928748990f20543bc4c7b8ca219ba250c2290026097a24dc4a10ac6126a1aac1f5053a0a6c1478b7b16962db4643835516ee180c63d8212991707340f14c7b86aa2ddc301829d16f60a6c5a5828f16da321c322826506720d645aa8663069e2dca39dc7ed0e75198e01881b9081e02640f88395027a092c3bc87190e661d0c05e815508ea140c218435585362d2c1478b6d01320a745bd864503e209942f38481006a31ec1aa8b73072a092c3bc87190e661fe405e866303721bc45aa835f16fd0d5601a840d06aa0d5c5aa8b7f0372141405e841d0e6e322640887b098f70a6c5a58035053a2dec24085e7081a0a3c5b68c87013219140f8826503ea084c2e2860116fe1bc433187f90ff61c6438f87790f62092c20e838f072a14145b98c7b16a9321e04c864503e209940fa800d004e013c103804b16ee2d5420685e7090206e405e87330e6e1c6438f87790f62092c20e838f072a14145b98b7f05ab1a4c19a420b83ea32145bb8c870016009c023804b16962d54105820f06720d3c1ad8b7316fe07cc09e86910a0a06e40aa87430e321e3c191838f072a0e445b68b7505a6096a105c04b16aa011c5a58027001a002c20681f50b8617142ed85f70bfa18041058b7916f62dfc2408505083a1ebc3d887190e3e1dc43fa873705aa2db404c8279037202f216ac25f055e0b5c16a82d116fa2d445b486430c0e01640f785bf04421a441b1833316e5321e6428b7703ea0834108833906b20d3c1ad85c30bb617f45aa8b7316fe2dec09e850503e61a4437886a3100e1c643c78323071e0e541c88b6d16ea0b4c12e4c8583ea013c301821099071fec640c8110ed131fe2f48037040931f632c80a904c131ee0a1833494871ccc3d780bd029e107251ec0a30cae097a44cc6610ef220543fc487996960bf45a88137020a21e244ac74101fb20743ad40fb81f6004c07e46b58d260d5c35a48939126290c44a84c71131224e4498a3b099628f263cc7050e2228da521c4d5099e290a4d1c269072a268a3dfc8050f7d18fe5b48b6f05622db231ec63f0b8218f263bc305116531d62cc84fb0a8e14da5b2c237045e2d92639c5990aa216b2638c59909ba11ac25f445985d231ba227c459089e14da637c6570d091b9e1d386e58dce1b942ec46538caa194c2bb462f90321f62316c62f0b6618b23edc5830a1206ec3abc7db10261d5a636c54f0b32138463585630b5131ae21b859909c212fa634c6e30dfd319e2cc84e70b1a16a2632c59d0d961b8c38182ef07491a2632b82628d0f1a242e58686903f1d6c40e874a87431d8c3f9881e873f0e842ba839e98c7191432f4c61830206b40ec4c5d8b2e069c62e4c5f8362074a62ec3d718b705dc0e042c783e20b1c1c9824698b3050c1994c5783da080262ac045019d) (ReplayFast.packedGroup 6 0x97e0fc825e8983166c26044bd8b3612f2261c59b09851c0e2ce87028df7167437d46ff8b3a1bfa19ac1fb06690cde0fd8336866707ec1994c5983f631620ebc59f03ad07462cf81d083a7167c0e941d58b3e075237ec59d0df91c062ce870087d70fac67c4ccf8d8e333a5b9c1f716e531f60fc8c7c89430a3c2504c678a9e319a630c59f18c107662cf81d898d710e429b47f1837e1574254419582ea14fc2c881950fe231aa688c13301211fce36487f29a1f166c21b8536835f167c0d7444d886a1132686c5f70c71038607080e50049342e0bd8c5e9a13077465b4cb18b3207746584d078b2e05c40e04cd783ea335a3dec8130f791eb62a181948ea71d4c22587ad0f811d663d687588f2320443c846cf8b3e0fe43674d0581920092284c4f90a11340e0a58cb499ef161c67b4d018ebe1e741b64cff8be2176265dc1710325316e0da846f0aed2d562cb83e718b51f2e2ce8b548f7f165c1f18c5a889b063c22687bf0ea1146640e87ca832f07e465d418f832e14640c747d989f2160c29e87d9032d33f61f28c6499d716640ee8cea8c4713ec3114cfb8c4e15040398435099e1132666c59d0d821bf251ec6cb147a333266ec53d19b9319610c836c8f0b20143c2451189f6144251ec6e307da06c467c83a518ca28f267cc59f030e06c40ec4cf7816a06ea67ac46b0aed33ce1b8836099e3160c0a58171196932de2cf8cb699df16646754085896a03ea040c08501020092676c4f9082e141a3ccc81d0f3133ae2a985ac99d319e46724ce7886a1f8640e87e10a3d339636386c90bb1338e3d083ce8fa320143e84ce182961a6c65a4cdf80e2065266ec14b0325317e2cf83f318bd14460af851099b7186431c4cd980e2064266bc5f7041d2db627d8b6c99ab163427585aa99a71d7c1b5879d90261e723f8c7f10e9f204c3a74cbd8a3e1d2c40e87e090132044404475b997a1d6a668c6e10dbe1762667c4ff0dbe1a5a3a4c4fb0e9133362ce86e307e61c0a665c4fb0b1e144240fc4fb0a21143627d850c8127207c0c94091812200240494cc98c26331e2f88638998b19e433e85d899871a9c35585d8998317cc35b4cbf864a0e7a65ec81d0fdd06be0d780e103a132d629e84f919691f66659850a8ab713e429e8171029a064c3a5874d103a20643ad87d90382156c2854cbb8ca2097a40dc81d103532e608181ba996f0fac0c38c5e96ab0fb45aa47bb8fb220643dd4cb58a16064c659c7d910321d323f9c6130df51d8e3f987628eab20643aa4cb182f6317a635c53f0b45080601d82008c47163c20f850e88e311c463546218c46188429b4caf8cae1a0a5aac6e30d9f1b2c37e45df8bbe1b3c314471f83ee188c38f471983ee1c641bc85370c462d5238cc1f7044e0e243618718995b17c431b4cab8bea113c31d4c9d83da0e5c1398c9c99531b4c652c5f30c6d328e169865104b932662f88b7f8c3218da5bdc5ff0d652dde32582aa96eb1924164809b04912dce16d86190ee51e9640187a496df07341fe4b6d8b1614425aac06704512d46206848108392d2e64387648f6b1fb43da4a81833a078a53fc5f10cd522663b8876485bf0b7c18b480f855e0c5a3f5c6ed0d3d1ec6206850508351da60f68267013609143be88110ed20812163c649058d1e3e0dc87288e57190c32f4729812e041405c471f80ce08aa38cc6230a6d1c5e394880e8d1f06d40d980248d1b07c41c98405192511fe38b800688630414184432f85820c2a16ac1b307450a562fe866c839f073c07b421b881e1254218420b881a17ac282841c8273082c5b781f50272099410d8211008e0a045a5421b8272082c6518b6e82730b545bf8295001a009c0238b4b009e2ddc0258b550dda04e209dc8150f1d04e628285eb0372086c1058b6f03ea2a0453f813907a20f3c202838f16ea04ec64a813d16e60d3c1b7832e827707d4346869116e60d3c1b78332827314142f5840d0f461c7c3a287b1101205540ab841b083a1a8c09c813b0a8611fc23b868f0abe1fac1aac19506631cac3a9429585aa2dfc10d820b16de07d45a88b5506622dec2f286f1081627dc1a78b7303e61a4409e88990e321e3c191839516da32641088295169606e401883d1192a1ea43bd8354993308244e14c958d460554406c72510190d561988b5116aa0b545bf85030a0a2ddc207835491330b545bf833116f61bc42f28b5116aa086c3fc88070d46140c2828b77081e180c1aac43108ea2262198cb5116aa0b545bf821b03ea17f41088213052e0d3c5b6833116e607c41ca8691027a0c8c1aa8c638f2220443be4b7d8c86181c5bcc65f16d316fc3fc88150fe91de63bc878e96a307d41ac82130bfa0b545bf8b7b0de20d6410d89f69487103c218498780ce14da44cc2d516fe2dec37885e50cc921e630986389017103420e86a30f661ffe401880a8ef320543d0463f8c8a07c404c84810c7d1dce03082288e6b0c3c39a88170f111ad611282270026172c13142d585aa1c6c14a8601052e07d435a8b4b16f6086c027820700962ddc24d8b55090206e4489471b8c0207d438d42d58c0207d416a871b86b6083a16ac601041607d416a82a9008e1ad61ad82128c7f226412442d596da18040fa863f071e0e545b9835705aa0034109463f86b61ad2198cb6d04162dbc31f82b5066201845a846b58542)) (q (ReplayFast.packedGroup 6 0x1dde31587ab0eed365637888ee8a3b187c3b94369806607fa1b3c3690a3a0d9a6b1c6070bc6358c6ca4d2b8c96187c25a8d2a9b2b00cc62b45b980b216e264bc2ef04bd16e630682bb061a325c10e45b38b6616e43304c698aa607846344d9381ea0faa6c1c03d0232360a6c8c64b0cd533de22d85f5008610ba3abc50b0eae33da244c53b0911363e2f885f90dad2df62ee8b7c96cf097413180a105592d8e16b825e96c30cdc1b04a3b888228ea11cc239047a08dc1208b60847308e411f823316cd08e611c8b629a9b195c6a64d8d9b1a09d41438c349b1b2e7c1378b9a99cb005c00c8ce49b1717f41084d8989ba16a26c3c601041d30be32b825c847308e46174d858092360e04e80ce9b0302840674d7f8096013c2874d7d8b861a12694cd290eb931662a3858b1afa1a4c62c8d7e9af714346bd881e9aff1acc2ff850e9afb207c28681431af701340b14d798aca159c1d246238a92188a6bbc0450092143a6bacce50e01038e07180e7004935560238d5499d3334437fc6fd19d21bfa6b1c62b0f561dba21dc1b103a903a621d80e9097d2f9e5f3833d1ac52f9e5e5834717cd324e69f8418835b06b46494d73896a13c26b8c03d019d32d60a68cb49adf093c1cf41858ae21bfa0c0c1850301359e2c68d668127052c29e81a7012535b62a784ed08cd339e2c98ce69ad7153c276843c9a07160c0ba8d029ad3069c6834d6789d616ba6b2c4730aed12262bf84170911358e19d8bc2996b160465a409382ee024c2d14d618aca1bf26afc5290b5935766ae827b04de0a1c5ce4d5d9aba2e6413a8c329abb09a41408b96842b012c30082149ab705c40498d069ab30134521445d88ba114429b4d578c2e185429b4d558bfa0a8410a419382ea064a14cc4170a11065e14c81969a47093c1d24cb984ae17625c1cb83169a043c5d848058292064a3efc46901b6346a0b6c06f031d059e0b6800d02cd1d66402875e837f05c40d3853d0296160c691850b0fae1f7c07e8759197206fa6a9c4b509e5354632b82e904bd0a5632882949a9f158c2d44d4d8142097a209c4130aed16462bd85909a97184c6684d498a6a07626a3c047042935162fc8d438c9617626a0c3250dc60e8a695c2f50d0912ae06b8d2b095534fe3db876e9a7b19ec33b85d8885b17ec2164b55834e2d520e0c1a703811f2620885368913141c3e484888fc71b6c3f14d2d9a5a06fa69dc5cd0d6534e62ff84289a6f1b8c38144bd886e12f269ac6bf0b6110ae024842a9a6717fc21744a7886a129a698c1d901e203cc012475b8eb61642697c6c10df5180e3018a429a5b146c2544d2b8aba06fa401c547100534a63aa81ba9a4f14c42614d17816a345a692c3f903a51fc63a787f09a472d442854d218a9e16b2210c5490d521084286408b80b6022a68fc3f31a3b1b8c37e4d1b8dfa1bec1e98671038a12ac68cc7d10ec1345e2c387550f8a06ec2ae84849a2b06c40ec4d138036058a3ddc7bb0a0d1fc63af87cf0fe1194e28d844a8973194c25c847299fb10dc25f4cf9886a12a20c1c18903051f760b881a7037d1f263e487dc8303060401243ff83a206c41ff40ab8156009266ac5ff0859328e2a8843c992706040a243318b0e052c1984c7f8a9e16a25b2c5f508592d466598190903b162c2a385a89033013c3018214894f11a425348178a1a207c0b0842c902b0134216481399661422198c4170a121f7c1988cdc902316342d4480b82ea3372402c74f19b91c7638e87369007162c2d6418383060092400c483094e14643e14663867a198a3f8c5930fe11fde2f5880a8ed30ad43b441f183e2324a3edc4f90fb51a3635e8cfc8ab7165c2ad463f84f218fa159c2b30d1908062f782008d6b07e435a472b8bba1caa3fac1f919451fb62f38b508fd308d45b2479383e61e4a3f3c1ed18fd070e2cb81c2864307cc190431f83e60c7a191c1f306450c760f9831c843b07bc10e422183de0882124c1f1049109160f88244849707c4125424783e2091a126c1f10499106620684188837103420d441d881a1072102c1ed040912a62c984a88a1713e4285450789f2141a0dfc597037d07162cb81c48def165437b44af8b2612ba256c5930959129e2c984a68957164c255420383da080a0ffc1ed03fd1c76408871c8e8b20443a24767902e1d9a3e4c8050f91147e409851e8e4f206439347c590321f123f1c81d0fc51eae3d587f68f6f1eac3db47d58fda1f5239fc7ed0e7d1cc63f687308e8f200c3a345bf902a16fa23fc81508fd1f9640a88008b7f1fd42df455f8fd2157a3f1c7e50abd1c9e3f3855e8a3f1f8c28f40078e4e001a390c721000d1c7638e8006843f18340f7821e8b4705dc0e0c597038116462c885a28fe716743f94c698b323352105c03904152dd60f88b748ee707dc3b944598c3e116234bc59d18d11a260fc8688842b07d410a421383ea084a214c40f085110be207842e8b6313fc34b41458a020512107c1f5041d08460fa8210841b07d4106422b83ee08aa116c1f70459096e0fc825a8b5f16642d745ad8b3216b22d5c5990b5516a62cc85a8845307dc114422783ee089a112c1f70449145627d85148a1f13ec287451389f6144a239c41308e510ae207842a885b103c21644bf8b3612fa21ec5990b611046208843c84c707e4131425d83f20972130c1f904c1) (ReplayFast.packedGroup 6 0x2e2723c35b106d391602c82bb0439390e0dc88f69c8309ec1448287174938fe71f8283051a2e6271fcc3905022e6a3e4cbf1178614145f546218c421f2271ec6bd06d905060a081628aaf13ec27f86b687ff07740bd83ff1c7914ce365870281db03b42ab81df0ac6159c25f853303a138f60bd81dd03ad38ee37186fa9c73003400483330b9a08aa71bc445083138d604d82449c670e6434446598cb2097a2d5c14b1ab512ae319863119a1007628c80fd0955005e00b801d01ed155e0ef85aa8a3714e428d42998a760a62041c5570105088e0fb82228eaf160c3ab466384ea198a198c53d0661349e69387009c630d5c34986b69a6f0fc469b4e2f8c021ada4cac2a91a360a8a437c86f00e226525dfc5f90d6d2e1e5c3810f177d130633f84c08b7f16fc34f4cf581b633d2383ca370e0e28d2715ce2b1439332e2a58cca832b01d40ca4cf587b60712209c4fd0825130607784df08d613023d9c7470f65146e2bd8506895b166c67a4427884e143a255c0d70956146c2564e2d87e21bfa696c46901ae34b22d1c3e3034e168a2a4c3b71361142e0a5850a8043003c010816288ef11dc03f4515903e14542a48c8e9c5713345134ce3809605aa0bcc13b19c505660ac81789c5305dc1eb81c49c1f0c4c7074e2783f607dc1be4e2585c60fda1f4c32507d1388e0d381491ab5388611a8d9a9c3f07ec0fc839e9c3b03a43474e1b8d960fb469b837d08b20ea2225c435098e112a70cc3f10d2d31960bb83e318c9385e2fd85f90a1934060bb83e30f7e08646804e15808a0592313c6271321172e2e5866c9c27016c0124e118aae13a42334e0f849e0a8a3edc0b5082e1f6a0bcc1b302f138364ec8305113910ae248842a8b7f16fc4034895912a070a6ffc3f11bfd382e23584df093938262f182049c0f0fc46b745b7864616dc10243e987d235ba702cd77019d129e26384a698ef31dc42c4425884a171a4e6c3db07ae2732701c3bd124d38060b8869c896712cc29b4b7b8a1e2dec40f4dff849e35e26fec6cb07da34da6fdc5fb085137e63ba87369bdb153c6f64df78cb211ca6fac52d0df52db62a38b6c8e83082415241178e82045a6f9c5471aee33526f8c5fb0be211821fbc6cb07ee1c0a44ac895022d37be27280e89bdb13842d446358be218d26f5c73100f137a64ea83011335379e3da841a9bcb011c41b4d3b8b8234ea67ec5c119f922be02d80f690af22bc03988568c07013c3014de38a3e157a6f0c3591bb7012c1094db188be18f26c4c09d01ed19be2e485d50cdd357e112822700ca188266ac54716da33544004d59830614da5b2c45516c9050e0a183510665346e2fe82128cd719443354cfd8b9619aa63ec05b01111de63bc83ca98a70dec19b4c4d8d961c02291c5230aed09862ce8c7d014215dc3708260989711a468d417d8b2e05f25d3c65104b920de3008212899313245134835906a20dc0124b898bf6356258bc3ab07620eb44d447e3987209bc62447bb8f7631341ca8c528f770e4c1c88c4a818f030406380248e4f32b42f88b168d370b7416c870282f30c9c0bc4541974e14145c4417982f20512224c3df07aa25820d5c46708c617d4521407f89f215fc393407d8a82161420b869b0f761122000c07d000201fa0bec1ab0fc5020e0be8083034910ee1f7843a83ab07540eb85671abd138e2718cfc9a831b2c363833287eb061c1fa81d68b5713942d585250a5212fc2b981d0853315fc14c4cb583ee36c22dcc2370b711a7634e8cb4900b05d44024d2587da3502670c613195930c62c68d8896c7195c5b14b71808208325b5c1871a4908060f682008feb0a4c3fa47ed806a1fb2400c5471bb508561af82148fd30ca466745898b12338225cc577014a12e22ebc4691001171e2a3858b0a19057e20785d70b8e1534287850d02be1aca11cc23916e21fa4618823b16d5377e0fe82891b1931061cd8576891313542444c3796ce0a925b8c23916e230dc1188c409bbb152c287418b831614da326cd910cd6193437d4ddb8b16143a6ecc3f11a39325e0518657192d086e02485fb0435375612d825d001637520cbc0a1032d16c62d885d89baf196c2ec4a7780ba0222537ca6f14ed362e0238d8a9bab170c1084dd38bee011c10842478c92091a6e8c3730c32089a6e7c691064537362fb8dcb8082084223ec47d11ed370e03c8daf8e621db258bc5cb0cdd23f6480870b11f92bb6282894a95c717b46e149d19b3e16742cc89d1150b298c3868a5a8447094c12882231b5e08aa537ca6f150a08ec5764a6f847a29ba3c7c0310f1d088e2e78223004929de5718a77047e2c5a6e4c619045518fe2f3863e9b8f1a4409e83209b8b186402e822a94df09045374dc3806608126e0c61f044d36fe1e880b90f4f1cec3d34dbd80c208924e8c59d0b3227446cf871314b927463848d9e90fb274406b887c9b77190c3304dad806206e46d64db18c3236c26dcc05d045136de02e82249b6b04141884da58206015403b43a187421bda44cc8991b4936ce2f686910d3d36c61148daf803217626d6c73b0171366e02b8d9a9b57187c114430988120c226d4c6490491369e303862a9b4b01641658d9a9b43190c6d04da380ba00926d0c6ef0cbd367e2ce85991b3b28dc51a87071461366e307821c9b33199c2ec4d9781461a222c8c5390b21))) (q (q (ReplayFast.packedGroup 6 0xe044b089c707b6276a137c15316fd091e18d8be716e6186409e82af05b20b4416e839f0676326436686d30daa0d84380820f13c2091c5f786f517d1091e10783890e461dfc12383890e461dfc1378c0d0dda092a137c26f058e38d45dc4247980a307c137824687130c8c18e869106c62b6c56e845a867704f418d8bed183a1eec6058c2b006e09bc163877d19021e442db415396e6186409e85db0bea17cc2f88c23185a2fb45db834d0d22054c15782d905a20b7460e8c0b18561924126c09b072e0934631832282a70d342828039027a089c114836300ba0c845ae879502761ed439287650836054c03a8dae85a72dcc5db8ad715aa186436986d5185a116c1b1838106ee0dcc1908719183a1c8c15782d105ba1dfc6058c2b0c92026c1cb824c849730345648ac71b66116c403836302760c82109ca27149a1c3452840bd815e02f4041417f938626c438989be817b009c5f08341027a02f436686d3180217b434886ed0d3e201c3ff813b0ed60c8c147824b17f902f60138be1068200dc31e843f017a176c2fa85f30be22fec6008bfd0a0a0a3c69f841a817b009c5f0831b02fe0d8401b80bd17fe0d0431e86370b9a084c5fe86b10c4633f2147c2890fcd05fe0138be1068200dc05e838906c62ffc5618ac504262ff431e843f04961e4c3ca813b0f6a1d9414785ef17f6113c0bf838c851f081413282870e4e2e3c23a849508322fea125c38f07220e545fc87f517e5084e2f487b2817b184c289402784262f1401380bc842717dc12580bd17960dc41a78e390425092e25086190bee0c6c0138aa9154e2f1c1ca8b7f0da61b545eb845b067e0e041b9839f11322f32013c33b0bee2dfc013420f87220e546024027867a04f42fb82d307260d8c3c987950e461c943bf802704ca0a6c147829d171e2fcc5fe80990c8a092a013c5f7041e08446428dd306b6009c5fd8b8f180214146ee439385a60cf409e838b071206341ad8c010d220c8c3ca872507260a6c5c78031037205421c9c211190a009c5fd850502a50cee09e85f70d9a1b4c36a839306760ce44e8844918021a4437685b50d3e201c09d832305a70e3c1c8839517f22fcc169828f1ba916d62da85eb0cc62fea224c31b0c321284113845b05b22b445638adb073e1bb4203839714150cee2fb8213194e083c0048027008e0a746e4833a87271b4c2fb83810426329c1078009004e011c147829d07260cee6008bfb171e2ff41a286ef06750e4e18d861916e60ddc1b9822903ae0e7c15782dd0e02112419e8392889330746028b950c7e306a1c9c39113c211244ed40bd8bee02f436986d50fd61284350838106e60dc460c8c03182e0e7c1c9834b1133101c4ed47eb97ee30041a78213041e011c14e8b8f17fa06e41a586f1122d1a862fb86190456002410989d1069e2b3c22d40bd8bee02f43508b7f17ed1a861a78388817b17dc3508bf706de0d3c5fc8213194e083c013804717f60994147829d171e2fcc5fe81b9090202643228393017a324412546a18bee2dfa041c0af17922fd404185f70c3218dc30c8acd15961b3436986d5182a116c1b183710702303c6538345027a1a4460883210bd61414350408397ea18645668acb179202bc5f280830d9a1b4c36a8c150bda0d3422d836306e2303c09e869106421e5c38b87ea88b71c7c11580650a6d020e5e48be517ea1864057845b04560e2c041863c88b718645668acb06c60ddc1b88cab181e304422d8ca51829116e2f7813d068200dc282869106421e543cb813b0f6a1c5c3b2820b08361a8c102843f0cba18ec2f88c12815f149c29a86d108b60de405781a5071518563b685051bcd116e5e28bf508b61852331c04f194e32141a7829b051e2fdc5c7866317e51ede1a687e68c2b2d6401586150da232b45fe85310a4e18f431b843f0bb617dc2fa85f317c22fec2318c01069a141420d87b50eda1f9c132828b171e04bc18c4513995a2ff431e8637087e176c2fb85f50be62f845fd8c01069a141420d87b50eda1f9c390826505162fcc5c780a116c5116e368861508b62fec6568bfd178a149c31b85f30a263004375850514a91ece1448da11906081222dc45b1cad080e44c82028e4309cc3f3433b89021fda0f6c013001602320aac155068e0d2419d8bde82ab055419e834b187505565ec833f17b502ce1d783c5135d02c66c6828d04ee2e5a057c3791b89001e1a6850503da17ac20680b1040a02bc00387210f6e1d1c10580b702a902be05780b30f660552058c505081a1d943b5876d08fe1d1c3da81550162082a0a9c13d02a50c8634883209b5f17b41a6803704052dd60178daf00f1037e04d8b7501be1cfc3c04e5b8026002c11482510421360e6c28d8308c539660ef8d6a838b036c0bb81c49caf17d431d4c7f89da31fa72ac1e119dd337e2a18cde822f035c00e81169a5b146407e81a71a5903b627280ec901b04f4282869102a62034351487f82a61ece3d9841c8fef141434887f682a304f40a8401b90fe0c1c4e94015802a006c07c4daf9b5e0802537cd5f044e18645374e539a360aa41064e518bee084a727c50109f605aa726c48f0551376e1af8dda9c97177430684470c5539060d080889c7f002c07c4d499c8238fa25cc4b91a9114462a685109bbb06e40aa42cf84320b3a359c6b71bba1aca724c0310372) (ReplayFast.packedGroup 6 0x73417588ae8f5f13742d742998a762d4414c47ad820a2d1a3c1c905120e105c484416b82d6002471f477f8fa2129a2dfc47f0a1217ac2df47578d5a2db23a9c14d19751c9e2a18cd88e2f0fe462646a381ae133c21a81710fe2337a346c58508d2132c69680b50f861a32350c4e500a518864c386208d1b1bbc2434021801e008466a4663903a171c2fa86448cbb05d434643418afa069c3ad87be805f00bc1a043e38d5a058a0e2c3e303891956274849c862b1b0406f8d4b0df905fe03a87ac816726c432a86a10d8205fc6ec8717016505fe32a86a10d8205fc331865d070a26c439383151a3e02ce05988fe862b154428c8983062a26944d889ab04320c043608bf511fe078c351858b103a31fc27584a08e4f26c438bc3c511f519764d8865d13620efc1e288f28cc719544d886a10f960e0438b86628e47327c0ec46638cc626a228cc59d1b8214646af4721987a0e5461f471f85e63702350c6a1136116ae0d3853d0b5518ee2f986b10b9a18ea38cc8fd13611c5e1df8b17134d1b960d38d5a8d4722c44d5895d012626f232ec65d13511a864e187091389198e4d8865d877a23fa32ac9c313621c444e0464988f628ea322c4550c7118fe4e989d50e26276231bc49116c918560de80dc8bd30b746d545e18a0a179c09e880d0cba21fa2edc2650629172e1b98dc0807300e43d845bd84ca32122dbc04b06b208322dac13d1b9d15262828039027a1a441a28c9487eb077c1fa453383be32da25ec54f09c2353c25e44d789ae0a62294cb6b0aea1b3a1fac0eb07e9024e1eb80928a3315b469745138c5e146a285c3ef196114260a5850889af1f5c28c84a6894b1b0468e44a18b16151c35685c7072e205a23fc5830a15063e2a186ad08fe14340a38415031d06160c28d26892b052c29e875688ff1ab466544738026033a0ddc583029606ea0c7c753031d11763608d1e80a7078402944518d5a1442227cd570c71112650089ff078a246a21dc6a50d52331220dc65508e50f76075843a872f17d436b43938b82184c35b86d6871b12446c243898c02376a1a1c6c11ac231ca1a0c5e11c6d0cee0d886e307e60e92167c303059d0c866ae82d3854626c2112c06105ce0892168ca330e1e28d204fc09f019d0b1e163896507622582163c3ab077e25b20fdc1fb03f20ea2162c17b03a1029605280f885232e4c0818b5a84f309e4619428f8b82172a0c9c543032509be2ac86c102f6167c0ee8cef0ac215942b385371a5e327c0e8425b83ba014a126c5d90c6e1b9435383291a69068e0d181990a6d092e0cf803f023e31f2124cd5f06ee1c62123c6bb1a01084e2a886c10dad083e06280cd0049075e29986cb0a3a0df20a9c3af0a91037e360870081a30b9c30c8772817b13f427f856b0ada375a037c0bd10de01d40378890817b215c46140af8bea10ba041c47908861062033c69f0b7a197a032c50513e1014e2a9843c804f17a401b86150f6d001e0578083004e001c5548aa717862f1430c8b7304922eb40298bd30be2326436a86390a6e116c687845100ce0dcc5e8843d04520b745ea8701094a084a029cb73175a2a9c5548619049217a4029837300ca08a402e806716a614dc01686d501a232ac5e88bcf0886042c23c841919121f4c04d8bd50c6e170c3418685097e15c437e406580a60dcc5e685e9154e2aa430c8249055e0b4416e8bc717aa09cc64e877d0f0620243bd80650d9a1b4c5eb869106860b1a032caa7155203446558bd1179e11e46dd405396e62eb45538aa90c3209246e282271b92116c5a982af05a20b7402986d5178e2f54068827317a2042c25280de800f02bc0418027017a054c00380650c32329204dc4a509ad001e0a9806516e6186409e81f3048e001c56d8bf117762b741248cab006e17a4612840d01a2309c23c81d716be015422184190f5e1ed409d847f0eda025404d87e7181a0994168825b044e0e3c1b1879283af18646e2805d06e608a415782d104dd034622e863c800f091c0a9806516e6186409e85e5000e089c1148dd106c60ddc004801300ba0c843ca813b0f6a1d940eb80d10fce099412f85c30c6d03465608abf16ae32ac01587c917d610743f68475171a0a4406841d78d22091c09e820f0e422ebc5f482c503ad083e1478be2800f1794348806516e6186409e82af05b20b440eb820f15922b1c1248cab180e1414003836306421e543cb813b0f6a1c5c3b2820b0d4619743f34007958e2b2430c82491956301c01b813d1b9200240098053000e2e4437587f708ea11e4604812f019d0926294837708b5083e390864504e61d946438c9d0492026c5d941d7975e2fa45f186450499019630c86cd0da61b54123820f055e0b64168826f04960d8c38f8dc900ca075a137c24717e23084606872116963272125c13d0d220b4c19041d7848e04f40eb826f0d220b4c1c483970dd6092c5f142d38bca1e5c38b82c78dd61a7a137cadb15ba14da107c6d50da6186411382291ba20ddc1c08067041d091e1a0834517e1083e0eb82470a6e16741078adc848f15b456d86fd041f1bac4fd89e907ba272a0ebcad315a214da0a9c61906362f9c1238227045237441bb806702a62b4c5688c1d0a6e1b5464c41539ba2054c09e8b7f04de083c0eb426f85a60a4c18a41d796e6374430c822706ee075c18d839f04de)) (q (ReplayFast.packedGroup 6 0x1db439887eb152a1dbc3d585e3017101b6306862a800329cc37a84d900da2c3c0918000871b369c5894309850e09940fe8a8d054e34ac6b18b1282470a1c0fe842b0bfe0a9a000ca730dea01b458785e3160a1364016823b10821dbc3d5876d0e621fac54a800101722a34087886901f3048c56340b98c5618343038af501f22c4a000c6f5160a29cc11d802d10821db439887eb152a01b426c852b0a4213b42738465071a00b4582823b10821db4398873b050e09940fe84fb151a0a9c0878b8900f2000444d8aaf0006052c05c406d960a1364016823b10821db439887650ee215bc2b6806d0fd62a543208b1309b62bd430c8061045608a41b9837107ee2c241d4882b09da0c24546810f10ce21dc1ea8864861300b411d88410eca1dc43208b1309b62bd430c876d0e621fac54a806103ee136427e8501013a0094022830890572c14016823b10821d943b884db15ea186414381fd198e0a92320c23b005a21043b687310fd62a5426c861305ea2bd402b807900f6043c0c68a8d04fe0c261848aae8c1711d4248820116150c26016823b10821db43da830908aa2c2c01c8ca916290c2611d899680db2c14184805500ae01b454a8af50c1216ce17a8b12861310fc58284d9005a08ec420876f0ef61db439887650ee20a1c13283090202043c0848071151a2a543f38b0b0bde182c58887cf1626184c25a80f915ea148c23a85b30cc2087432082af0d091f3e016823b10821d9c3c487650ee20a1c13284db065e2bd458482f11ba1182e016823b10821d9c3c487650ee20a1c132849309de102c25a8b1309b60cbc57a830b16120abc6e84309960a00b411d88410eda1cc403b86091626184c66384d9050e07f4153818d09f6158429085ad025a09fc44d885f02962aba15fc28704ca03e42da8a9516120afc1844609805a08ec42087670f121d943b8828704ca136c57a8619061a0abc16187731529136e15e8e2089b3158429085a882e7045411d802d0bc6111c3f5862b0c5a136403c800109b6181c30586090a8a11a40b9851f0f9e12ba2ffc4fb087e1114585848f1bf5177e27f84fb0c5618a42ef84450d9a2c5458585ff0d611bd6539882b0de92106143826518ae07fc2f685e306722c5440b8b0e90770abc17182db1626366c57a46f5862e0a1c41888730dea2a3414f8b110dde267a37ac56d0a5a0b7c0818b090dfa2a541718b130dea268241ac6130fe920c62b7856d0ad614ac296852f047e08c45878af516e61a6c16e82d9152a2c4c26180d79612076437a80d690571584290882a885713ec21545cb8b962b1a3fbc121158d0a1e05987f7050e2a34563812b063120ae2d68829826a16a240bc4ff09f63302406c1a1158d1fde3fb8b048fff141455747f784f602ca3e4ce45043a1f2454a47f589fe13f42f88d428fe30a8c0594129826a2b1a047c03d0a561484047808902521182215c43f088a111c585842b16191fae02a810900f11f9e27d8049015e18dc21f8b0d022a00023e9c127158d1f260e682af07f90b7e081810f152a2b1c16f8b048337066c5634683807a13f4280809d1c25148e27788931619066e27d85010336059213fc4fb0a02385213ac5210a45026e0858479013509b6136828d04ee2e72136cba504ea3122133c26704fa0a141358c3484cf09b45cd8267173d09b6136827f172d03de64783890a19007e2e085c30d05006600c801f01ed1f1629d8cec8f8729843dfc70914bd12de2cd852b096e15da16fc12105bd1eee4fa89e70e2227da345c683195e2dda32cc4dd03cd15062c68d90873b0e74620409b8106110c64487d3013510a62a08ba0872f10a469c839681f3027408d84b500c203e22f4c6e31c59174e0188ddc840300ec10045cf80523692175c0a305d515262f585488a1314f428440838bce020a2e5c1311c810a5614b82948b6b0bcc2e54345868a16d21c6c11b071911fe29e847e807317ac01c458785da38ca2bec0411c8d0a861508d8a815302a46fb450f81521962254c5451ab5109e3718e1a881f162c6f941c18afa0702204cd49055a02ca197c409065d08062f78c930401100e02e85e885eb0bd428e43e58b1e109a1afc2ef1b2d0b2e2248219133d06161fd867f01ea06120e1c0db07b6070a008c011059620fa0dbc55303c503fe29a8d1e80ff14341af850e8047129c3e687c50b0e11a42c9841709ae01fc0db848480231f0c414883f081e20ec3dd80110f96213a008c0110046007c00c8835081e20ec07f88450eb61efa07fc8310032173c116801f0f8603fc1eb840f1082036c1f283fd177a086441543e59082036c1f28709109e21142e985cf09510f9642287c30ba6173c254801f003203fc42085d30b9e1a2c20183e510a50e861f386bd07422d523e1c83f108a103c41d87bb08ba213a3adc6c11bb112a637186851a5d0f9633983e51781120e10c82ff18790b2e388884c858b03ac16242c9898e11a421a84a709520b2c16182c91879085640082150b8d03e617a80f8816302cc6ef80b083831d6c0e0417d898e05f2207c40f107d05f62c284f9082e14ec0be87c30fae120c37585068f7f213c3ddc7091099103e1d7882487c7103c008802310020f8c2e344138b3e06c4209415f8b16057a2b4c56d0ad214da06bc89f12fe035c52845f98bf217623d9c2db0ee51ec63008e3085d7) (q (ReplayFast.packedGroup 6 0x7f458282a3047a00f409388410eca1dc401c8a7715e900e63068e44804f00dc0078b0f00020a1c0fe8039004e2b1c0d0803b160a08f4420876f0f560a8c01e8683011607dc21f803f15e900ee00081a103fa0a1c01c805b001e2c3c1328091011e10fc546831705c60b6c5898af50466358a013c001004e2c5402d803709f6010c699843f0b96003c58785e3160a08f4420876f00f61eac57a8da70b6500e608f81190545009e000803b004e0474563402780760a1c1328037001e2c3c2f1834d040a1db43da8001004e0124585803908822c340998ac680930004143856f0ad613f4280804300f62bd40fb805d018e02aa013c03b004e000201dc28704ca00dc0078b0f0bc60d3410287650ee200ec585806d00922bd203dc00f161e1834119800100861dbc3d587650ee20a1c0fe84fb160a391454a807b085e10fc01f407b8b9217ec34182a68093003c587860d0466012454a80591c8a08744078b0480930004021804880db0004021805d101a022201fc5e3046601b201dc28704ca00dc0078b0f0bc60d34102876d0f6a1dac3a380010a0a082c01c843f08ea13ec01d889a801f00b40078aae807702440f6818d02ae02d46b88a8c805b000401f819a801f00b4000800f161a117c4068090801f00b4007800109f633dc585828703fa13fc01d8b05054601ec54a810d1136141458a86d30d6101ee000803d005a01264068c7c807713141438265000213ec67b8b0b007617bc1a382050eda1ed439d802d0ad61584024807b151a12640dc847b128101ee2b58561007a0a7c04e8497019d01262628b0b04ca15ac2958561152a12fc0248a8d053e2c4424b8479083210fc2914049820e025c724402d805a2b1c0fe8287000204c4151402d8fa60002007c0010be2003c3e98001050e07f4153802782622b1a007c5f3162a17c4588800109f633dc58585ef00760a1c132800f08be02440f6819f155e1edc282876d0f6a1fb420e8a8d08ea35c2007c5f3162a17c458885c9000213ec67b8b0b050e09940fe800f152a1a0c153824b158e2abc0d08027087e0242007c00109f633dc58585f10be615842b5849716222c3423c800f162a0a1c1328107151a2b1c0d0827f01222abc21f8026801f2c5458886f1112d0006000800f01050006007807b161a29cc05c8a9502160154295856b097e0004016884110da21c43b684cd1bd5003e03d8b0d14e602e454a810b00aa00b404d843f001e370c420400f80921484295807b0136118c2fa8287001e2c14189856b017212fc539856d09fe13ec296823115ea18646e88cb504521bf400486871486199c32d409b850e003c582831300f62c3453980b9152a042c02a852b0ad612fc024802d04ca15b429680af1616110c5ba823115ea374466d86fd0be21a1c588809b162502be024863d0da62c542f680b9152a29cc01684fb0bea02bc66d8639009a2bd43098aaf04622c4c1a682028173003c58287f714e601240078b0516e62bd4118802d017101ee0078b05009229cc016807b024a2dcc57a8231017321043b2877110760c5a03dca73152a0154024800f160a0004016828704ca15bc2b5852b0a5e02e418b8083158e21043b6873101f22c2c03d843f09ea13cc26182e103b2196203dc02d0ade15ac295852f00f608040c6847503d213c40ec82e1098503e62b5852b08aa17d432284f30c26130a05cc00f02522c12041ca73001e2c1441883168093003c5828a73005a2c3c2f1823f10821db43b787310f56020c024842b00e22a342e78a950bbe181430687b315e901265878a73005a08fc420876f0f56178c0248b0d01720e32024c08314e600b411f88410ede1eac2f1800f160a0a1c088810b151a2a5414f8b111c96012205ccb0f01060404539802d047e21043b68731000202e454a805500f62b1c0c681ea81732c3c041810114e608fc000828703fa14ac29084b51ae613cc1d48465091e0aaa041ca73005a08fc420876f0f561db4398873b0bc6003c5828001050e09940418b0d01722c4c07c807900aa015c54a8af50c3e1eca07cca73087e10ac54680f908ea02ec04b8a95024a354a07cc43f025213d205cca73005a178c11f88410ede1eac30385de8107111c03c805500ae2a54024caf50f661814315400f94e600b41438265047621043b2876f0ece1dc43d5878901722c3408a800f1626136c1868af5055e0b045848dd1161e178c2238da6801f29cc05c8b0d022a00b411d88410ece1e243b787ab0eda1f54398828704ca299427b800f161e111c0b9862d0e2a0c42007ca7301722c3408a802d047621043b6873109f6184c02487f503ee003c57a805700f210fc22180af1615012653980b9161a00b411d88410eda1cc43da82fd00020a1c0fe84fb0a56148458882a701062c2c2fa80490fce10bc0d5818d019607ac56340b994e600b411d88410ece1e2417e828703fa02e40918b0f0236184c07c8a9502120f5457a81f7057e1fd415343d5850e0994184c2bb061903e605c811b087e000425a80f909e5046e53982fd0172048c5878b130c1204241ea8a94817329cc016823b10821db439882fd050e07f43f58a9501722a34153810f00f2015c57a83091a560f5205cca73047600b4420876d0e621fac54a8001023602e41d48d7307ab2c3c53987cf16250ea614382650c1502e611d802d1082) (ReplayFast.packedGroup 6 0x1474547403d84d6026419c81b911c600f418183011c9201663d383ca807b09ac04c824503e21e041838dac800b15b42b7824306360e9c1ca826b01320ce415882450f021cec00281b903e2392418388e2800b0ce4135839501320ac4122877d0f221dd4002836506c61e0439f82170ada15bc121831b074e0bf455980591576136c5358aa7034201dc54782fb007901de0e6811d03c5016619c8395056209ac04c82450efa1e443ba800506c602b402c8101021e04145358a8f154e06846454005863a0c7c00285bb044101661ca82b1048a1e0439f856d0ade090c18d83a705fa13fc27e8077151e016406e81bd08020ff4059840b0546082441c8cc480ef15b42b7824306360e9c1ca82fd09fa140417b89a3105e21ec1fe82a3040e038201bc24305fa02b4151803680df0bc45b7406d8c3e0bcc116406b89fe13f46a240658ada37d2024c23715d500f61fe810500b2185201dc209016500de13580b2805b06340164027856e36a2007c101020a023402d8a8e80070104720400180022b8400783590076009c582804916220a0c557800115c2000c023800f0ade15b427d834f06b62c1c1d38b1500ca00f401b83af158e15240d081271616022467b805d161e2bd411b88ee806f00f40008ae1001e0d6c58a834f160e2abc27d8a2f006e052c40688c0807b2abc0248b11004e2c14141800f00022b841a78b070ada15bc1d3835b162a02cc03280571612082400181f514e600f4587806b075e264c11a8af50c3216d405e406b80022b840238027160a13ec2a48b0b0c0618dc0658b0d022a2182032c5e500022b8427d834514261e5c282877b0cca2c2c23a860280af10141c88a0a807b29cc0138b0500022b843128241085600f44cc4049800600041508ae080770004570803b000500fe3bc879280770a843778b10806f009c582800300022b841508b1105061bc42f2800f067213ec2a483d116161ea4301877b08ea1992015c6ed0a91000e0138b05151a0a04007800115c2000c00482070082260c4d88a73048208d42028b0f15ea2c241b98dc8800713ec280800302ca00aa016c11d18f900ae5468aaf037215bc007800115c215b41a783a7126625541d889248007009c5828a8d0502003c19c800115c215bc2b6852f0a4206340158aaf006206e41a7835b06fe2c1c1d38b15027a054434887430e8e04ec39c872f06461ca41c88a951612203453981a5021e073472483fd00060bc403b823515e900ae0008ae106b2003e28084ff0ada15bc007802b074d003e0138b0509fe140419a8b07005a2c242028391006e003c539800115c2011c7288b0f007a10ac50240378a02000457084fb19c62a3427f8501066a2c1c0168b0907222abc0dc833d121d00b627f8501066a2c1c0138b0500022b840168037151a0dcc57a803b0082012c5398aaf046a06e419e88e08077009c0008e5315c100de583800f14e600045708d551622011c1b18027160a39441b98b0f15ea09042ee842b00ae18343bb821e805b13fc2808335160e00b427f8501066a2c1c01b8a8d001e29cc0008ae1008e009c5828e51161e090401d403d89f614ac290846508ce1244301400f80022b846aa802d1622000457084fb0afa003c6538b15155e2c2c3788064806f009c0008ae1015a00dc53980411ca500de05684ff0a020cd4583802700022b8401b8af5005a00f402589950b6d00f60138b05050202b455781b911e623844ca82410012372458740378052009c582810f015a13fc2808335160e00b40138b05046a01ac0008ae109f614ac2908037007a180c64688191c9a119a01ecb0f0c1a009c582823500ae2c2c22280790e5a2b1c3b887c880772c3c035800115c214ac2908ca716161194222898a806f000457084fb0bee00dc40b8de1161626343ff8b14806f00046538ae0804f0004570856f0ada13fc2808027069e0cd4015c33306de0e92013c00115c200ac14e8b1105362a340138a730ade15b42b584fb0ac22c1c1d3803706b20d6c5578b1503721bc4493854907222c2c5848603191a0b7c24e84e910c100de0008ae100562c1c016856d0ade0e9c14e8b1105362a342b58561194e2c2c24f848113ba278c2b0856b194e127c1d78912805b0004570833d067e2abc1c48b1480570004570871b162a00ac00085b715c100ae0008ae10ade15b427d8aaf190a2c2c282802b161e374c66b8a8d069e2c1c1d381b90a9224841dc88f880572abc0008ae1190a2c2c282802714e600ac27d852b0a5e1484312844508ca26cc016818d034a00dc5468047054208345888339069e1784583403789f626cc2b58561015a00dc51c8499026a0c6201bc0b7127500b62958521004e18942328a73161611142b584fb0ac201bc563812b026a2a34586849908f628e2013c00115c201042b7856d09f6391c58a800f155e009c6e58b71190a17f41a78b0b16222c1c1d385050de215240a98a12804f0004570800f155e01047238b150ad613ec2b0829b053a2a3458886f10372252c2828b0b0c06323422b849c801f010427d850106b2067c0b44001800200b45574001958e009c54a8037001e2c3c000803b026200f457a82330c1a016442087650ee2203c10e403d800204c42b5852b08062c4c2618a950ade15b4296852f062e0b6434d80d6807700040d08027152a00dc0078b0f050e))))) (q (q (q (ReplayFast.packedGroup 6 0xbc0098033167600de16181b9121500ce00180010b82010410884fd0a0207e402e802504aa094435a809504ca1814017801306c60ce41a7835b020a06e472487370e661cf43c887e50ef600cc5928dc7168500ce32182c30cea1cac3848902805f004c001800103f20ce427e8501157600bc0fe80330b82186455b824100f229ac1ad8ab10082017455e81f30d2208440128281052e028c1288ab9151e1bc4161883316f900ce19c8003000200bc0fe8013157607e427f84fd006629ac1208079156e0d6c55880d10bee2af454785d905020b0c3288ab90de202cc12b82531ba2273c1c88ab2806707e4056856f0ada15ac27e85010a5a14bc2b080411b72017401282e705ca09641288e5b0e0607645598c850bfa2ae4013849f050a26b44ad83e1137100be0fc84ff09fa13ec0028aab04fa08f411d8ab714d6034430c8cf7151e2ad404b81050bde08143b6873b0176009c3288cfe8027000c000802f00722aac009822f04762ab4535861f05d236e2009c003000200bc0028039155609f401e8a8f03f20bf405683390ada14b40ff87670f1200dc556861f05d200cc0098255055a01ac34583610b0e1bf201ec02f00722aac001800105ea2ab411782ef007a1014030403d867200bc01c8aab000a09f417a8aad045e07fc3b787ab000600040fc82fd192e02b41af82ad106a2adc2f1860d09fe13ec559803d073217041b086290d9a1ac2030c2b9130901261178048807b000c00081f905fa325c01780ad055a20d417780a30cae13fc27e852b0a42176403586690bf631bc1b084b50b0e37c45958b2d0c922ca201cc1b9081624ca01bc1050611004e30f82e900261a22019c61f05d23544009c013045100be019835b000600040fc8657006e0a0401c803d156e2af411b802f192e0a5c55c86f1133d00be0fc8657006e00ba01ec28105da0d6c1a781f90cae00dc0dc803d00c202cc14b806f046e2ce454f86f105762432037c8df11de0aec3788aa080c32a9459e82bb046e237a01ec1b903f2195c01b8339192e0d7c14b838f007a2d0459e823700b31bbc477403d837200f45908b23046e365201ec1b900620a04056856b09f6158409e83450f2a04ec39287a102a2174c1e7818d0a0a1bc456a8b33039a180c646865503c500e614080330b6a000c00082ed06b60d3c19c8b03155a2bdc0dc8039192e0d7c14b838f15fe0d143788178807306e41408039071e00c45818af715260d14394873b0f2900e60dc803105020ce401e8c2f0d122c0c5498297012a041457f86f1121a23bc1808dbe80670d3c001800103f2195c01b83390ade15b4296852f07460d7c01e837d050200cc57c8aad15ee2a4c202803103720e4402c872880670a042b6856f074600cc030802e80672a6c5968033046e37e401c40618372018454c839106ca2462030c2b9080a06e401882810e521ce439d87a50f160f2c2188391046e2c8201ec65703f213fc27e861f05d217641048c2e806f13fc27e86130bee1762017ca8f005e2ada019cab30f1e2a6a017c1050b71009e55c84811569001601980311555000e0308003000a09ac04c824305fa02b427f84fd156206e40138b1f0226392439d878b005e192c05982a3041207d42ec88350c3e2c8457b82b1046e0c32017cb1f015a15ac2b08b230552127423e4027800a0ce4558800305662c6c0dc803104d6026412182fd015a009c724873700de32241218037007a13a423a848f163a3324590802f14f204cc567403d84860bf401e8b21106a07d4151866e807b1dd46408339007a3824572403d8c9613fc27e81f50bfa176430f8af7056208dc01c88df05ee2a6201bc64b05fa13fc27e885d10420a8c10488350bb2216c590861f046e2bda013c101020a2a6456782f7039a0212001c037007a0014135809900c22c945588af7004e00c40dc877d0f021dd439d84db1c921ca453c8acf02022a6402d800280c30d3c01b403d800a09ac04c803d080a018401881b900f62c9458d8acf004e1e0439d8e490e52043c54c8a79034201da03dc1b90062101410b826b04860bf4056833901062cbc03d8ad906f60e3c1a7835305462bc45a188f50bda0d9c3b4879f15461d8c0e68e2911a5020e0dc8031080a09ac04c824305fa02b419c82b7004e1df43c08c810e763924394830706d20d3c57382a315220bc44784061800a09ac04c833915622aec013834f06a61df45558abd19022b8a01ec00504d602640308619007a2ac455d8ab7056e009c6438787061608f403cc34f155500f61358099067200c415981b9007a0e3c03d802700f21e0458d873b0e522a641b982f11b7901ee27f8501011100f612183390ade15b401e81f1074e0c9415782b7056a36f455140618ade001412183390ada01ec041838f074e0c940f882af056e0ad41168061154502265928c53165d020e0dc8339056600c4135809900f22c9458d80270f021cec7248729021e2a6453c82f11b7101ee0028ab104860bf4056834f064101e627f850106e20cda037c2a9016500161ca856f0ada090c18d83a7007a01bc547810504d602640028aad00f20914643878708160c3a037c3950ade15b4121831b074e00f41358099000a2ab403c8245154e321c3c3806100f61014559837300dd01ee135824305fa02b41878101021e29ac00182d280f30abc15b82b51576) (ReplayFast.packedGroup 6 0x2de2b383a6815f02cc05780b704d20a0c61a40b7987209dc61940af84f60a243f1409b813602ca055c32705a902762bf87c4813709b4134828305022e7a037c26700de026c145827881372e641398b9c813318046a3409785fa04540848b86807300e40a08d64812b093c059408f8cfa1b2469b408d82e214fc0e0408b8a720d02044c46509dd01e603c899e81071b0400986fc80f718bc23f407993361c4c4c84077802a05aa037c267187231241388ba480c3097c287825d036a15da02fc52d097101762e3881516d9016e0fc85870b61016629b805f039d015e2aa846280ab00443428ce90d01012e357881e80931b7c3708cc51ae900fe2a38d7a805f0e2401740398016344a009c03f00720eec0094041943a01c4446401380261b8c504403d8a9600f435486d6807f004c499403d8bea17cc2864039946a004e00989f70dc6004c00240378e261c4452c40358a9a2dea009c3bf002500ce0bd81dd03a500c663f81e2805f329c30086b28057012c72840278546357405940138dc6003e1d58e02800b0f141d8890e80070fbc698400188160ce4015800f000a0a0401381ff0ece1e240098003000200bc55d832f062236d45598101021e2a3c53582eb154d00be01581b911c900b651b8a350e0a28ca014c70b0f7d009e00780391555003e140802b000600044c18297001e00a455c400f8056003c009834f06b6009c0dc8058804f2aec55b8ab1157a07cc34886f1105a2df2007c0ad005a01bc015800f004e00a60dc88ec801f00ac01680ad0ac215ac037849f11d2003c0dc802914d5003e6e68265008202b42b0802d0ad601bc24f802b002623a40dc8abb15722ad455385e7006600d43fd87fd19121cec20c843f001e21ac05d811d012e2a3a014c281015a1584016856b00de127c015801311d206e455d8ab900522ad42f38032805300a408787f90ffa1dec3b8873b0f1a136c05d830d155a025c15786190ee62a3a016c003052a0002015c00300020a04015803f00060004015802d009208bc11a8a6d09f633dc32880ad0ad6158453f84991b621b4c579840b0dda28d2015c281005a08d411782fd015a15ac27d856100562aac0248a6d15de33dc24f8ae909020ab4721402b850200b411b823503de004c0018001069e0d6c0158ab716762c8459e81b90c1e1a4401e402b8ac202b42b5806f093e00ac5358a87151606e4017402b815a15842b5806f093e01046e6803115722c8c5a08b33037200aa018c1ef00622aec55a8ab1157a183c321840d0bce00cc3488b68806307e427e8501006206e40178b43166e0af42f384810066241c3fe82510e760094394805b154900be0f786f10bca209c4a18481166a2c7430786430d222de2016c281006e00bc056856b09f6158402a802d0c063234037849d15fa115c1208a70805b00bc02a8aff006e2ab40188013160202b419c856b0ac22bec24f85e7090200cc3fd87fd19121d1439d820b160606e41ab8729017e23dc57b8a93021e081c0a88a71005a2b0a02ac0370006000401fc297016500de0178aad0062004c580800300020ce427d8adf04fa08f411d8afd14e233dc57d85ef040a1dbc3bd803315fe194401b847514fd00de19c8adf155a00c42f782050eda1ed427d8419041610fc58186d30c7500ce32184810cc100be019802f0026000c0008339050200dc2e0861903720154018856d0a5a00fc1128db7055e0b94381805715222b9c0828729080a1cd202bc52f044a15bc6db82e503b213fc280823d153e2cb439480610e6e088c6408043040a17bc598403f86c6015c1b8837315ca00fc573405786c608f41b8837316422cb401fc391080a00fa02ac055047a08ec541405594da09045754037806600bc00980371b72089c0dc805506e6015a02ac40500ba0154578405d84762a2402ac2c1120500de01982810ade02b401780130006000417e856d0a5a14bc17382e50e06076402a822b00ba015c01b81b900c100de27f8501049e00dc5b0406191ea24041f388d280af2b9c11d8a7a80ab000c00082e5002614b42b68703006600bc67980ad05fa00dc1c0828103721c6201bc1f909fe13f412985f9055900ce0018001006600bc009805506b606e4140805703f213fc27e803b0bb2396c0308a89150e2a2c01b86f104a61dcc48682c314d1018627e85010082368a02ac05704820d6c0dc8281006202b40308b3d069e03440378b27154a2cdc0f9813d012e0154394840d0e3901860dc80ad00c2034403781b909f60d3c03b8b23163a1bc45764077837200c40f9813d00560a045998a9d0de2025c02a8729104e1c72037c56b09f615843018c8d08aa1272030cb390de2255202bc1f909fe13f432885fd0bb100ce01780130006000427d86050c3200cc1208b3b069e0d6c5908b3d03e61a4414081b9007a0a5c64288f90a0a2cc201ecb3d1672190c37885e50cbe209c5b440338c3200bc0098003000200cc5448a83050206e41a7835b14f22a2c0f98691006e0a5c54386f1104e2df201bc4fb190a23e42828a7c806717040178013000600040fc84fd0a02010402e8211004a0a5c051825100662cfc01b8aa08067000c00085c10082084427e850103f20174012825504a21ad40518033069e0d6c1b98a99154a2a6c37880568067000c00085c10082084427e850103f2017401282510c32)) (q (ReplayFast.packedGroup 6 0xf942088d58807b35dc6bf82a6806711a409d4007800e07da010c0490dfd001e010838301ce001c0198021007a162c0bc86ad00da06e43e581e880db0f7c38488cd13ee01b4711403d870625f401e86ad0326258c3e583b312d500f60c986c50b1613ec2a8859903a6084c018803d010607c61ba844e83271c244bf41798d8a15445b685c7009a200c40e86d703c613ac5b24021800e00cc2c5802108a202ee1e281f080bb162c72a4021800e00cc073817903e6162c2248c5d0ebe1d3c010805d119a27dc402806d8a8600c451f405d8e120f1c4fc4021889231743b087d107c6162c27d85510b321b04041801318e600f440e80310df6078c272812d026a06ac326805d004210ec1fe80e100da051c1e2806f817628fa036c80119aa323c00482a700de01b44db89b513760b244d240bb98ba1d7c3a78193017505e6073817883e700cc00380e70d5a2db40b085c70b161544401881d0062078c0d5812d026a01fc216840883a71ab45b681610b8e162c2a88c73042620740f181ab16c900ce01981a5878a29520cdc6c10aa2363c2a0417b8a961b5a09dc4c719f1001e00381f30349001e1c2820901ce04ec0bd817303a6069c36081e50d5a152c1c087130336112436b875b13b227344cf853f18ba0b2c180875f1ab61e740a3800706cd04ee0bd86ad0a96039c104817307021b0422486d7070a0794465813b0eb6081e50a83bb14b504ee62e875f0f3a0f5c6f483c513ae267463282190a2e0d9c00381470dc9039e019813b01ce07a410e858b19d60874103820b03e21ab42e3841516da051c1c0821f0892207444e88cd13b213141108a491a2e1e6c32e899e8443207426286ad0b8e162c2a8841f186228fc5278071086a063a10fc6ad16da056c0b083e303620fbc4248003030209641a8839e802b0054630421d94aa082e384820788ba06e61e28a62835f333c03b417b8066038a09dc0e702d600cc52a8709027505ae0ef88028277039c0ef88030275057627d8e17193504ee01980e714ae077c22e880302d5039e0dc820881cb291c3898a4881c703fc52940d18c9e19b2019c03302761efa019c13b00662982040c0e503c205ec0d780ed00220204012815d01a1031e07380e3018e081c70741eb8416280a052c0a50a6d064620385aa827704ec0f4413f832204440dd413b827604fc1c281f0827f00cc09d8709070a0ef44fc413b82760f141c081f082770e3c01984f9078a298c466884b108e11242ca853d07b21af440581751a061d2c3a6874f03d61e6440d87e10c5e17ac1b58e3d0c220ef4348853d0b2a160c27c85bf0d3e1b7440386f70276191c191813f0abd031606280cd030234c210bc58d0556127c24e84e7191908460d883ef1a4508361d78a188417292c4678a4102ea0cc2104ca850e261c2452e4037806e297a102c53b0fb5080e3348d98840307746854033806607de1e28a5e821f0fe436581871c4e0c940878e071479043e0c3810f07d507ae2c18cdd196614220e8c64b0125073e1f98696829f347c1f985351a2902be1528de50551024e15280ae8067024c0e781f7029e0e1401981d10d82004c37d867101060f4c62e83bd0ec227243c280d5059e263a0e8c75b03d500ce1c2850300660ef44b1414f8a0600cc360838500261bec33881f7040231a40f086a11ad6053c62e83bd0ec227b44f7877f13d5053e4b1897712f225d40a784d6838317340e040778cfe004466240338ab21b042ce817b04de0774019825b19d6396427085610ace14dc0e88453070a01dc0684201877a22120ffccd11a5d07f6182898883df34f407d41cf83de073c0f941f7870611220f9c71303e30ef44fb41ef81260e140d241ed8f9611220f5c3bd0171073e1c28092833f1fcc2b68d568127067c0e7809310b207b463b88b303d6078c4558c731946069c06a83db0b1a131444a80b5118d07ae049845d03d507b6049875b03d70ebc45c4093812611740f4c3af078a28620e9c3af02da28520cfc19f039e11742a881df01da39640d5843d18e613142b28d2f0ce2074c45c88c9118a233446386db0045075e6be863883a731cc2b28d2f0ce2052c1d78a11141a135c50741cf8372067a0e6c5550dad07062e8868483731b0468f81b9075e05b20dcc6c11a3e0ebc50a417382e625ea0d5c4eb102106961de83c513e5067e04983c51199066e38988cc8127024c0bcc3c512f905ce389897c8127069c0b88093094a0f4c3ac8d0682db1c4c50c409381260ebc1de83c5000a0e044fe40bb877a02ea019c3fb19d6159c019416b875e0f145094169878202ca018c0311a4105960ef83dc82af3764293881082ab14a41fc81870d96139c2d386cf0e2e15d4391856882a70d543e041519b020a920a0c00908e504f6270843c82531b046c7864c824b15c42b983a282471d3c0b6411f8016098a08ec3850025046e0098d2e823317643348740821f0c9437181d68187030c6824105849e0cea07fca550e2628b207cc0ff18bd017e37181b10b3e0fcc68f805f0d2d035e03f80d681ef0ab41518e170cd50386054839c80ff323c03f40dd86f20ddc31040d79afe03dc41b851481a3154c0ee817b03490296031852b0aee12dc05240b9800a02e205fc33302a902f60238e50801f0efc0074005800a245c1d789de817722d41e288a48173276c4f483bb1221) (ReplayFast.packedGroup 6 0x18bc3aa81bb08ee01b201ec1a71a5235a200ccd7f1aee0ab200bc017003207ba005c58b0a8e00f4005815c807b162c2cc803d013e03da0cbc125032e0e7a0fdc1fb0fad047e08f8c3681df052c10440c78dde2e02008c0ef0022031a0a1c6950285092e6db8a6e82bb381407b409f813e05720cbc497032e126209fc14b0eba1d7c3aa874f027d09163768cf084871344513415182a20ab2120c6c318d508fe0998460847b0ecc505416d82da1684007416d846e168422e800702da08ee1dd8a34846f001c3834235800e0f241db8a0a83d70bb40f5421f898e087a0f4c6bf03d100e672780388097152c025405b8cae016a119c46b09be382c07480c28463001c46e422f839e22fa115cbdd189e1414628422981fe28aa10fc4170afe087a0bec17d128d089e1c281e2844b13b4029400194ce000453a4153882e01d42a18153089505362a1814c844725cc50f86a3145108860bb8de2843f10d42eb414d8afe053420b88130ea505f6234817c8417082c51a421d8a861b5c312844c842b07b4106c7110417001c4aa41138b02044a104c075053107f6431889b10aa220c700888e83f703f42d141138b0a2912088c10d02262d1205fc111170901160068045017d07de51b800712ad07ce27f86df03d61bf20f6ca33000e254a0c7c67f002207e40c741eb8b3a1be405341cd8d8207320f4c54b0d4a1b5a0eec1411b11076e0038178814f15dc1ce80a70d11076622e800e83af242c00389d283ab217c003888c83a71b0469782e10df9073e00388a8838725040038a228373264400388ec835b28c4003894c834b212442187131079064e1c286b681630aac0584191825a15942d4418f85da00820c0c8ef121a086448e40e581ca288a0b6ca1502da28220b9c0790c7e0864224411f906e047c057416389ca075a079c0f311a100b60c7802d0e2a1c444a8410f82e625c200dc163021e006c181888c82c721cc0fe8990810b17341c9403785de0212019c18103b1003e0b1800f006d00b64a7871312b100a6016802900661f0a0c7c93512621c3c49b409b8552026a0c3c35b002505e64a6816992aa1c4c499416385a228c209ec6190daa04f20afc85f12160c1449940618c960a4c16b8ba700c21b8c00f866c82b3184c686414f920e24fc06d88d68293216c451807111cd04f6368845a821f0c0400d409d8c5e0272084c265063104162a7813c80e7215445d80731159036606c887d01aa036c44540d990c625bc06c895e81e7216c45188eb0d46239a075c8d711aa105c46d405f80e2150c3de874f00bd00fe132803f0a8e162c40e8803035604b409a80bb84ca02ea073c4df08d6387425640d3943a105c51140bb9a92357470b8c7a806b153401a881e8103289c33989d280bf194c393400f8e2a0202001c1b10005001e02f800f000e02063888a5a801f001c385800e802b077c1fd80eb03a9003e0f48163002a298c00780811caa37fc0b440818176058c44e400f82c6005404081a701a631a40f089d914921a846b58a4f001e28fa069c0070176058c00a8081034e0ef4443888106fe222435d8d0110e902060b180150102142c4be4081877a058c00a80d301760204100897c81a734241bf8964810322844c0885113f602041ff401582c6005406981911199034e0b180bb01ce25f4069889c81cf058c05d88a1130214cc0b180bb002a22844c081df1cb2359c0f540d383be03e2040c159010102ee05d80d3037207a46ec87cb08921ae41eb80f307820c6c70380b281a702ec0dc81e9000e1c443e581a7000e267c4ec8247089102ee00a800703721c4405d897d000e1c44106810502d102ee003871112fa001c38881011c1a07a40038711039e053c3e582010ce2034c22484070676090c46689d910160b343c2875080671c445314015802a0692007c1c301b600cc3b04005801e0012052c2091b3901be0ed82c480db160c284405f8e2a001a025c58f031d008e2638022802b0054401404997060a4408487ac807b162c2a382ad054a028470240358d2600d2019c7d10065005600380150092001c63c8015802a077400386cd02be162c0b1884912fa02ec28886af06fe112435d83d718ba05dc3af879d06da00f42f481e8807b0b2c4ec401583d20054003803d00931c2c531403f9032085201ecc79000d00562c580070d9a012c0f1803d00be043c1f981b10dc6162c27d8049095a039c00a403d8096078c2c580070d9a017c0f183f30dc606c42cc858b09f615dc256846d007a01b400a803f1a761a140e7403d87e61b8c0d881fb0b16151c2cc84fb07d61b2c01e81870149012e0ef81ed00de04ec0b188cd0b16151c003881d18fe21344be8a49109228fc26284e5034e0f5c62e8a4f09521d8423481470fa233e402580db0bd22762037c163119a058c2c580070d9a1eec63f814900de25f20b1c711000d04ee2a381aa81e705dc6698c5c81e30fec010406381ee02ca024c5990b1613ec0d886e30aee11b423783f303f6104c2a380490302009468a806318ea3394357842481cf0fbc0d8858b0dc6104c0fd83ef0a1606c42c5854709f61664371806d0aee012423781811a62056c19381ac80db316437183f1074501260b083e4807b0fac07980f11b2600440d881870d961b8c6fe808f084e389451e804905de0cac1968203007a058a024c4fb0c46))) (q (q (ReplayFast.packedGroup 6 0xe1c0508399186231541b04033818a057c10981bb0aa215942b685750dc61b8463985a9006615442b28c730dc21b8c2ba856d018a057c10981bb0b3a1be40c080d100960202068c59d025217c40688cc7033e355c0e583fc8303159463983fb03c504266668d2f10f233240ac85c301260bb40e440df8396078a040c1c907fa17dc0f8404b8b3a0fec0e581c91aae17dc0ff403381be33240ac8409012607241778081014219fc277804b0066078a062c15f04261b042a881811b1e17d40fc85650ae215d408e8c73062e04240f185510b5206ec1fd818501be13bc171849f18c203120c0c21302be06ec360855104e218e418b87f30c2e0fec2b2856918e606640f1415f842606ec13781f90d82084c3198631037609bc13881ff040616d42a88c670252024c04d80bd03020e041a78c73035e02dc0af420385da31bc02d80a308e1060610981bb04de18cc13881f90c6207fc2da855118ce04a43608203012602f41c08385069e06bc0f1845d02bf081c003815f124a001c39083b10301081e499820584762822101c0a100b507e60e98316829f093c094409d813a24da075c007029e03ac3c180db020d07de1da83c7123d0276496892b125e027449440bd9bca02f410941f58c02155a0f9c937076a247a0f4c075017d06c60d382531ad1041e00381b1020d0116023804483932d9c0494087810e38420bfc17502fd056e0fc815a808b0ce402240a785da029a0dbc6c703e5021630d80848363105c4a240b78aca02da09cc58b1002103c66a8c8f1a920062083ca1b000e24e2063c09101f603640208b4c80e734642574041808201ca05fc6ed018d025e05f8139012e041a088c5a9036e16ba083c107169d040e0b88208806b06745b68353006902fe08180be812f044404b81388223025c088415b8c26094208ac4b1083504364b387cb12d1042e0ad80a4820f04340838b488207042c08140bf970e045405f419f8b3a0dbc1ba8ccf033e04120d4c59b096505ae365837c82cb090c4464161835a1324511415b8eb618fa04ec4a7043e1f34375809c82a30f3c00383cc8207025c5c3810317450536103895112620ec44914023846a008c48f83b9126d013e0fa80250186013c24c402387860eb44934003800624cc11b800a800707dc001870d0045000e0fb870d000606b2059c26504b1006600c80b2823f047c05940f781ee02ca0a5cd6f0165050e10780b282330464059412382a202ca089c2170165041610180b2818b031405940d184ca0342080c2110165004600880b2815f02bc059409984ca026207ac2650b6d035e1328d8681a7383c05940cd9bfe02ca060c3e901650206132826080e309946a6406f84ca30ba02fc6670165012e06680b280630c4c05940298cd202ca00fc0c10165002e0d68023000707dc0808003037a035c499820b005200c4511800b003e097c025844907060532025c68d144e02d436c83a10dda1bbc3388489097a287200fc80315022db2005c0d71266288c0d381bd0d32002c00f403180521544105800303ee035c49981bd020216342d6800b03c5007e080822f03c61254401825e800707dc06b8971005224cc00188bf0416002e1c2804c800724cc00181f70202002c50e8c671446007c5138469099624cc05a814b0b0606e409187c71942121a00fcc670aa216642708ded020a12f463684370ac203d40e48d83003e09046c88caf062e026a005c14b0aa2160c21f800b144e30c451180d3016a081426a805f0aba1f1c242400b80e2052c29e84f9099e10d400584490d8a087434c87d88017165435e8175197a1c9a001c93304be162c40e8ceb098a08bc014820b0006139c26e8a1d144e01c421a83c700960952001c25f041624cc080806f006206ec105858b0a8e24cc1dd83c71412095403f84a10eae05840ad800b0a6a000c18b406f879202ca018c25f126606ec10580310d5a01361e38254806320742c584210a8e171c5b6804d16ca0eec0f486d714121b14361814303620972011c1ad006207540fb80d7004625c40b5825e8047035c4b880291cb2287429d80ed144e10d40ef8d67144611a449985830b2a13e42a885ad0416159c36c80230de602040b283f500de2824224822f035205d46f140d78e12082a018c1f703aa00c412f80290aa206ac10586d90e12044c49981a701ae0536122822e81af15440d58a2309f2165c35082250706289c50e844908d210d429d86bd044102ee4a0814d127900c6014858b1caa20744018135025a06f401885510356035c031c0bb00c5097e4a480071459097607b825e8197032c05941d983b20292115c22b05020a0c5d48bab0a0a2e2a115c22b051a10a2128c65704b903de12880f6841f0944107411984a20462119c2510465039e12880e68067094401941ff84a207fa078c25101e1080e1288202818b094406240c384a2030a02dc25100b5000e128800280430944010427184a20c52126c251049909be12884aa830709440c1426d84a21a3a135c2511a7909a61288cc284cf0944668425f84a21b9a12ec2510bb10096128802484b738ac518425984a20a3c33685d50c9607fa12bc5c11af909564f380071229094e036875c84a320fc0038824849f124c408423f8b1a1eba0f7c9d912fa035444e41bb907a001c411415d899e287207bc1f91971027e11f846480db) (ReplayFast.packedGroup 6 0x15f406b8de5015e0bb4637801f03aa025c2d28048803f0bb425d80a300b1006600080090aca34bc2c58551010a33342c68015006610240498045014235c40a082ed03921f2c11686d3007900260008033037615442d480090032102404980a10042007c02280930812167435386ab04d601dc017401f804a045400f402f83921294070848d0739009601080010032024c20480090aa216a4246801e8043000400c80930812028463980150d821c0471d8d2f0dc2098c1fd801b844e004a00cc03306b6046c01985510d820d6c00485a918e6005400c81a90332006a00fc1eb01050066019835b0c02000400c809b031e0704017401b81be020a00cc03306b63792004c03300120d6c0fa40098ada333403285510b52000400a84090126011405082ed04c60fcc01b8009152e2c6437781ee801301940008093002a15b466682ed0035000600480010aa2053a004c551186204a2000c0010aa2007c2d480190b3a00243f88129091600841c2811d004a020a010c551037600cc00f8001003200243f8812918ce1b4c2d486c11b1e00542ce80210122001c01c803f04920e1c11c815501e500fe04886d30702146401ec239037100e600f8c730aa21b046c78015037603c40f140218b3a02444c8823901ba092c1728020804b029c69740098012007e2b2819b1a5d0026019835b00121a94017400998e615442d4803306b6000400c86c11b1e06ec2ce8129177e319c02f848b0b9a1b7c2bb81ff0d0a01540e383d3003e10440048d1a803f1d6c00a80330d321b042a8859d0a6e068c0b78255003e07f401282230d3a0ed4503402591820ed445b401f804a007c1174025877e0eac509401f8ab60b1a000c03309f613fc000835b1c5d00060328551006606ec03580150d82363c2b08c730c3e20d409485510ac216a4633855706ba0e146888001047201040038148803315443608d8f0165005600a8551035604a401e80330b3a162c40e86ad18fe395402384e5002600fc09c809b1a5e006432b8038802b15440d58129007a00cc00f845d03be00540768c730aca34bc0e082570d6e0d6c02281c8803f15440d58129007a007c01284090126011c2b28ccd05da34ba023c55118e604b42d44025803e00cc0dd86010042009417681871a5d00960198551035604a401e809b06b602f200fc551035604a401e80330376015c02586a109ca16a42b185650ace37bc697867b0cee09a40b3807307fa07243d8806f0136011c04c801f004a060c0a2406f80de047a039c1bb0096154427285a90aca34bc33d80330cee09a4350805b8f960e1a025c05700661b04025838307fa38ec0e082570325012e025800712e2015c1e9805a8097012c11740578aa206ac094803d0066333425280830dc20d6c0e4404b8aa206ac01e80330d32012c65185a90aca15e469789330ce2020446e8257038219c4094817104be075c4a380730a7a33d4219875d0c5e141c20a8057013e049c0ad809a8103251c49e843500e5012e01e855103561b0426284ed072e012c6398565126623740b8808101d6250462581068103102c608404b8aa206ac094803d006616940968409013602a41ad80331c5e004c0db8d2e807b15440d5812900661544025881d194616a409881210256077c2b18565199a34bc0e9803d09c6070412b86b70da60e041ad8d6d07fa02c42ed843901ed00f62a8804b0b52159466683d303a634bc65181df00a6207401981bb007a02041ad838707da01d412a800503e500f6360881d0aa216a42b28d2f0ac2167430e867b00790206651812b0162195c1e9855103be014c40e81ab04d201d412a88dd045e02ec12f4075800e0202025c03309ca04d463985651a5e074c0e0880304ae1adc2b084ed025e1b042a8859d06b602c4637861d007b14dc0b780330382095c35b83850ce215440d5803d000e08bc12f81b9128224f40a98946807b15440d5809d0aa206ac1178a2304be26440778a1c806715441098033007a012c2b28d2f0fe6074c03a843d1ad6058a03ac04b0aca34bc338803d199a0f4c0e982130fe6162c2b180330aa206ac09486c10262078409a81210256077c03a86330406138c058860300ae10cc05b81cf00e7001c46e890b1282251c0b88cf501b611a40394075818a001c05f8075115102fe003893c80eb082c05f8075037103160408929126e229c0f488e4809700f40198551105231ca01ec1bb042600cc2a881ab0d8200f43808e3b1a5e0f4c2b2826f023a004c63985a90942077c272804b016f24cc040c97100b708bc2d5825e8097001c492820b11ba097c4a0817d127900f60dd8213006615440d58129007a024c04d81590bee02f472c8c7f04e20e041a780b7035e0ff201ec2130c2606ec360803d02b217dc137820304e100f62a88033035604a4204803d06860644666403d842606ec2a88033035604a420480a1009618cc05686570c26198c1e986f905da161c084868507e61f2c35084e5070e16a41b08579028e00f4003822f11ba097c0dc8941020624f201ec971126600f4117404b8c261b04138826700b5011632b81d0806703140af82130aa200cc1c28383023a34bc3f9810910f233240ac875b0b86171420480930d0a01c46188123008a0952019c0c502be084c2a88033199a34bc3f9810910f233240ac875b0f96170c20480930d0a)) (q (ReplayFast.packedGroup 6 0x62007c00f0416000c00f822f002200540e1800500a61a84112805d098a00ec00b825f086a189c03e400f801e082c008c01b0e2207b2007c20b12660134008825f031a06f40078004803f008c0f6401b8046000a008c93302e2082c00a81c3000600441e98589004207b2007c58b18fe003a00ac003000a00040f6801504161c441034019846225c200ac005002a04ec12f4015802a095400f820a802b009400186e3000a163400084eb0b3a06ec01384491bfa0fb46928325197e02ac2b78573036a006422c816b002a0624064804f093212740dc863d0086018411c40199bfa0fb465f8d25036a15cc2b786e301560c942c6800109d6167426080e90cf6006411981970186013c31a8061008604dc00d81b8804f009400b8003000a0024634822f09d606ec014803b08d613ac07486e30b1a16742d781ab0a421494293827518b6039c63886fd073606cc0648121009e009a014c003000207b435d817509f215142c9843519ce147c3a5875f02ae075c66e81c511b90096633800480371dcc11c4019824a0e8c6f7826c801b1b8c1f88095074a06cc6bc814b1bb20014293800d1a81002600c8933003228d41dd80088033083400c40098416006c00480051a3e1b2c10080010715002650a80010012285a00dc16d00361c4c48f401b82da168422e802c803307b400d800100321c4c0a640238002001200dc45d03d90066003801912b2001c0008950803316840024017817e2872008c5971ad206c43ae86e900f5003e2a3858b1006078c09d807f0a8e162c40e8803007204d4031400d802216b2002c00f000a076c0178932800b0014011838500350016002800d002e017c0148699014a1b040d2800d03b624cc0128449006e076401886e31c7606b451a810f078e168c12a875d01fa1a9c35682690c5e1fbc13582290fe6187423f8591045e0064043825a804b00ac0524017804a005a015c7cb006d005e0ed80a50d82069401186a70d5628d4377803703b21d6c71d81e7002e09ac06c8bb6804b076c01186ad04520094262803703b624cc05281d900621f2c22481ad0116043a012c00d01961a6401181db0d5a08a4052849b006e10540ec80310f9611240ed8933035a043c0fd851a8047076c499802304a9001600280a48037029401281db03ca24cc1f9816d029900360ed80a5001e1b040728025001a006c37c802b14121f2c1f98031089225c40bb803e80570e3c01b401b835a029400786c1003500360d680a5001e1b04006801b9c7600d2006c0a50cfe009437c8a350dde06b400786c101ca367c006855902520e0c01b802b09a6287421b8dc102e62bfc0d18bfc801b0294007800d0f960e0400d400d814a19ec33b867f004a1be451a86ef0dda06b4072800f034a00dc01584d3143a15546e0817302520034623402b835a00941e983f312e200ac117808d02d100ae0078d2f0f9600941f9802b0ab204a433f8a350dde37040b98bfc8057079c3e5867b0cee19fc51a86ef0dda06b400781a50056095413487e904d637044c88173188a311c09a813314fe17f411c403f944e05843ef402b82d2008e1e38a34800b00dc007802300f20e0c224838504aa001401283f10062374410c8c0106920d2c5f0802b1789008e011805b006d008e00780050daa069401181290be202cc02f80370dc61fcc1264023808200fc01b8023001e0e042248079067200143668025071e0fc401881511ba208643d187a917fa20243bd85e500cd01060078381089201e4002859d15b6010201fc00f000a16743768adb007e0e0403c8449008304f46008219006200da01fc255003f0efc1e38932800b003c36081cd02f61b5c2ac80050702112403c81ad045e03fc00f857b146a2874376817f032a30a43a684410a25001600786c10dae15640bd802507a6001407c807502f1002e2d0800a807b0004001403b944e001c4a340398b5204b42d6402f800e0f2451a4005817200140174037829a00d60b48033800e0812011c0a500661b8c0114033801e029436080250df600cc17685db0066003c05286c10df600941768071081216f407a822b0e92038a019c0230066003c05286c10df6009401883ed08921c7c03c848305fe086413b8c428067003c05281d30bb500c6085800e804b0094007402f83ee08f449b4025814a00860128001146a129450480210359009600081da80430eec0b4401f800e05a200dca09146a0ed412a401982ca06b200ac18302d500461f88e1f0dc602ac047859d01820404066809502960e94194856f1c3201dc01d80190062004406982f9025a006c00a86c103ca156422d401b9bb2149c2d4800e80333764371810103ce078c2a9800107e2052c1948e1f1c3201dc01d86790cfe19c40668095074a15cc055808f0a6a14c40888035033a068410a801905fa0b8c16e806904da006c27781050286044a00dc1e70222131401d842300a202b44468a27022e25c200cc02701260464670821b0111004e0ae8a26801b09a41c340098e222822000c001002a0c5c0008015006606ec0e98565002631cc35580f10035000600a80330376154400080090ac215942c68d2f00321a9c355807704d60d6c360859d0812024c02281c901420504637845d0f96033c30e800d070a062a00cc0090aca34bc666858b0ac2000400a80330d8215442ce80850032) (q (ReplayFast.packedGroup 3 0x400481e3002a035411f81c3016a005415781b9062e0c0c5d881dd1725000600a820b0012000415780070022036407d8597034e002c51283c713ca004c45e81e30fba05c40df853d0eba1ba409f806d176a288427380c680270dfc00f400b8002001c105801f001622f41bf83c713c9002e2a3858b001206340f185ac801300240014001800a002c004820b0002006434680148003000c004801f000219c46fe80328003005400c81c3000207b4251800718ce005c009801d0f7233ec0dc401f80060014000800903da112400c81a7048e06e200dc20d007a07b200ac00f03a900464b7800711b1003e001800f0012) (ReplayFast.packedGroup 1 0x2801b0002274c0018a3512660eec50483c900190006499800504160eec0078001009a082a000c009003e0d8c0038001021a000a000c01f06fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19472 : (runProg 6 (evenMask 217) (s19472,get4 s19472 0) p19472).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  intro h16 h30 h56 h64 h78 h84 h92 h94 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19472 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,(R (R (R Z5703 u56 56) u120 120) u126 126),Z906,Z906⟩,⟨(R Z1621 u96 96),(R Z7318 u16 16),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u113 Z2557 113)⟩,⟨⟨Z172,(R Z4824 u126 126),Z172,Z172⟩,⟨(R u30 Z1109 30),Z6007,(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z1962,(R Z2834 u120 120)⟩,⟨⟨Z353,(R Z5101 u78 78),Z353,Z353⟩,⟨Z1206,Z6390,Z1206,Z1206⟩,(R u109 (R u107 Z2141 107) 109),(R Z3262 u128 128)⟩,⟨⟨(R u107 Z551 107),(R Z5312 u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1443 92),Z6879,(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u45 Z2335 45),Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3978 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,(R Z5761 u96 96),Z962,Z962⟩,⟨Z1771,(R Z7375 u16 16),Z1771,Z1771⟩,(R u113 Z2616 113)⟩,⟨⟨(R u65 Z226 65),(R Z4903 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1140,Z6154,Z1140,Z1140⟩,Z1995,Z2970⟩,⟨⟨Z387,(R Z5142 u78 78),Z387,Z387⟩,⟨Z1278,Z6514,Z1278,Z1278⟩,(R u107 Z2226 107),Z3323⟩,⟨⟨(R u92 Z608 92),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R Z1514 u94 94),Z6975,(R Z1514 u94 94),(R Z1514 u94 94)⟩,Z2435,Z3598⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4660 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,(R Z5816 u126 126),Z1008,Z1008⟩,⟨Z1849,Z7507,Z1849,Z1849⟩,Z2681⟩,⟨⟨Z276,(R (R Z5019 u96 96) u126 126),Z276,Z276⟩,⟨Z1157,(R Z6236 u16 16),Z1157,Z1157⟩,Z2046,(R u107 Z3031 107)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1315,Z6694,Z1315,Z1315⟩,(R u43 Z2250 43),Z3392⟩,⟨⟨(R Z747 u16 16),(R (R Z5503 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1533 30),Z7149,(R u30 Z1533 30),(R u30 Z1533 30)⟩,(R u113 Z2506 113),Z3660⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4766 u78 78) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1093,(R (R Z5870 u56 56) u120 120),Z1093,Z1093⟩,Z1884,(R Z2757 u56 56)⟩,⟨⟨Z328,(R (R Z5075 u78 78) u84 84),Z328,Z328⟩,⟨Z1183,Z6298,Z1183,Z1183⟩,Z2080,(R u109 Z3145 109)⟩,⟨⟨Z505,Z5236,Z505,Z505⟩,⟨(R Z1358 u94 94),Z6779,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2314 109),Z3464⟩,⟨⟨Z821,Z5607,Z821,Z821⟩,⟨Z1588,(R Z7293 u16 16),Z1588,Z1588⟩,(R u49 Z2525 49),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3845,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,(R (R (R Z5713 u56 56) u96 96) u120 120),Z927,Z927⟩,⟨(R u64 Z1634 64),(R Z7326 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u49 Z2577 49)⟩,⟨⟨(R Z188 u84 84),(R Z4847 u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u30 Z1113 30),Z6018,(R u30 Z1113 30),(R u30 Z1113 30)⟩,Z1969,(R Z2838 u120 120)⟩,⟨⟨Z359,(R Z5109 u78 78),Z359,Z359⟩,⟨Z1222,Z6418,Z1222,Z1222⟩,Z2177,(R u64 Z3268 64)⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u96 96),Z6905,(R (R u92 (R Z1461 u84 84) 92) u96 96),(R (R u92 (R Z1461 u84 84) 92) u96 96)⟩,(R u45 Z2339 45),Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4240 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z985 u84 84),(R (R Z5772 u96 96) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1778,(R Z7390 u16 16),Z1778,Z1778⟩,(R Z2650 u56 56)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1145 u94 94),(R Z6172 u16 16),(R Z1145 u94 94),(R Z1145 u94 94)⟩,Z2018,Z2986⟩,⟨⟨Z392,(R (R Z5148 u78 78) u96 96),Z392,Z392⟩,⟨Z1287,Z6602,Z1287,Z1287⟩,(R u107 Z2230 107),Z3328⟩,⟨⟨(R u45 Z628 45),(R Z5441 u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1518,Z7018,Z1518,Z1518⟩,(R Z2482 u128 128),Z3604⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1065,(R (R (R Z5833 u56 56) u120 120) u126 126),Z1065,Z1065⟩,⟨Z1858,Z7574,Z1858,Z1858⟩,(R u49 Z2694 49)⟩,⟨⟨Z286,(R (R Z5038 u56 56) u120 120),Z286,Z286⟩,⟨Z1164,(R Z6244 u16 16),Z1164,Z1164⟩,Z2051,(R u107 Z3042 107)⟩,⟨⟨Z471,(R (R (R Z5179 u56 56) u78 78) u120 120),Z471,Z471⟩,⟨(R u30 Z1325 30),Z6719,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u107 Z2270 107),Z3418⟩,⟨⟨Z755,(R (R Z5517 u56 56) u120 120),Z755,Z755⟩,⟨(R u30 Z1539 30),(R Z7176 u16 16),(R u30 Z1539 30),(R u30 Z1539 30)⟩,(R u113 Z2510 113),Z3675⟩⟩,⟨⟨⟨Z139,(R Z4790 u84 84),Z139,Z139⟩,⟨(R u30 Z1097 30),Z5958,(R u30 Z1097 30),(R u30 Z1097 30)⟩,(R u45 Z1892 45),Z2779⟩,⟨⟨Z333,(R (R Z5080 u78 78) u84 84),Z333,Z333⟩,⟨Z1187,Z6322,Z1187,Z1187⟩,Z2088,(R u30 Z3165 30)⟩,⟨⟨Z509,(R Z5258 u96 96),Z509,Z509⟩,⟨(R Z1382 u28 28),Z6800,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u109 Z2320 109),Z3491⟩,⟨⟨(R Z828 u96 96),(R (R Z5615 u96 96) u126 126),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1609,(R Z7299 u16 16),Z1609,Z1609⟩,(R u49 Z2529 49),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z932 u84 84),(R (R Z5734 u56 56) u120 120),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7336 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2591 49)⟩,⟨⟨(R Z192 u84 84),Z4870,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1124,Z6110,Z1124,Z1124⟩,Z1982,(R u49 Z2902 49)⟩,⟨⟨Z366,(R (R Z5117 u78 78) u96 96),Z366,Z366⟩,⟨(R Z1227 u56 56),Z6434,(R Z1227 u56 56),(R Z1227 u56 56)⟩,Z2204,(R u64 Z3277 64)⟩,⟨⟨(R Z587 u16 16),(R (R (R (R Z5378 u56 56) u84 84) u96 96) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1467 30),(R Z6919 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3557⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4408 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,(R (R (R Z5779 u56 56) u96 96) u120 120),Z992,Z992⟩,⟨Z1782,Z7406,Z1782,Z1782⟩,Z2662⟩,⟨⟨Z256,(R Z4964 u126 126),Z256,Z256⟩,⟨Z1149,Z6190,Z1149,Z1149⟩,Z2025,(R Z2993 u126 126)⟩,⟨⟨Z396,(R (R Z5152 u78 78) u96 96),Z396,Z396⟩,⟨Z1302,Z6634,Z1302,Z1302⟩,(R u107 Z2238 107),Z3357⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5469 u56 56) u96 96) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1523 30),(R Z7056 u16 16),(R u30 Z1523 30),(R u30 Z1523 30)⟩,(R Z2486 u128 128),Z3635⟩⟩,⟨⟨⟨Z87,(R Z4730 u126 126),Z87,Z87⟩,⟨Z1071,(R (R Z5849 u56 56) u120 120),Z1071,Z1071⟩,⟨Z1869,Z7683,Z1869,Z1869⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z5057 u78 78) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1175,(R Z6262 u16 16),Z1175,Z1175⟩,Z2058,(R u92 Z3087 92)⟩,⟨⟨Z480,(R (R Z5185 u78 78) u126 126),Z480,Z480⟩,⟨(R u92 Z1336 92),Z6742,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u107 Z2274 107),Z3436⟩,⟨⟨Z772,(R Z5544 u96 96),Z772,Z772⟩,⟨(R u30 Z1545 30),(R Z7182 u16 16),(R u30 Z1545 30),(R u30 Z1545 30)⟩,(R u113 Z2515 113),Z3684⟩⟩,⟨⟨⟨Z159,(R Z4794 u84 84),Z159,Z159⟩,⟨Z1101,Z5974,Z1101,Z1101⟩,(R u109 Z1931 109),Z2787⟩,⟨⟨Z340,(R Z5088 u78 78),Z340,Z340⟩,⟨Z1191,Z6338,Z1191,Z1191⟩,(R Z2099 u120 120),(R u30 Z3176 30)⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5273 u56 56) u96 96) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1388 92),Z6824,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u109 Z2325 109),Z3498⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5641 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1613,(R Z7305 u16 16),Z1613,Z1613⟩,(R u113 Z2549 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R (R (R Z5748 u56 56) u120 120) u126 126),Z941,Z941⟩,⟨Z1754,(R Z7351 u16 16),Z1754,Z1754⟩,(R u113 Z2605 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4885 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1131,Z6126,Z1131,Z1131⟩,Z1991,Z2946⟩,⟨⟨Z380,(R Z5127 u78 78),Z380,Z380⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z6478,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,(R u43 Z2214 43),Z3318⟩,⟨⟨(R u92 Z597 92),(R (R Z5388 u84 84) u126 126),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1503,Z6934,Z1503,Z1503⟩,(R u109 (R u107 Z2409 107) 109),Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4514 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,Z5790,Z999,Z999⟩,⟨(R u107 Z1818 107),Z7430,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2677 u84 84) u120 120)⟩,⟨⟨Z268,(R (R Z5008 u56 56) u120 120),Z268,Z268⟩,⟨Z1153,Z6218,Z1153,Z1153⟩,Z2038,Z2999⟩,⟨⟨(R u1 Z408 1),(R Z5158 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z6674,Z1307,Z1307⟩,(R u43 Z2243 43),Z3376⟩,⟨⟨(R u30 Z688 30),Z5487,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1528 30),(R Z7065 u16 16),(R u30 Z1528 30),(R u30 Z1528 30)⟩,(R u49 Z2495 49),Z3652⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4747 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1082,(R (R Z5863 u56 56) u120 120),Z1082,Z1082⟩,Z1877,(R u113 Z2726 113)⟩,⟨⟨Z310,(R Z5066 u78 78),Z310,Z310⟩,⟨Z1179,(R Z6282 u16 16),Z1179,Z1179⟩,(R Z2074 u56 56),(R u45 Z3108 45)⟩,⟨⟨Z488,(R (R Z5190 u78 78) u126 126),Z488,Z488⟩,⟨(R u92 Z1347 92),(R Z6765 u16 16),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u107 Z2278 107),Z3458⟩,⟨⟨Z776,(R (R (R Z5582 u56 56) u120 120) u126 126),Z776,Z776⟩,⟨Z1579,Z7191,Z1579,Z1579⟩,(R u113 Z2521 113),Z3708⟩⟩,⟨⟨⟨Z164,Z4805,Z164,Z164⟩,⟨Z1105,Z5986,Z1105,Z1105⟩,Z1955,Z2828⟩,⟨⟨Z349,(R Z5096 u78 78),Z349,Z349⟩,⟨Z1195,Z6370,Z1195,Z1195⟩,(R u45 (R u43 Z2103 43) 45),Z3252⟩,⟨⟨(R u107 Z542 107),(R (R Z5294 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1395 92),Z6869,(R u92 Z1395 92),(R u92 Z1395 92)⟩,Z2329,Z3517⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5649 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,(R Z7312 u16 16),Z1617,Z1617⟩,(R u113 Z2553 113),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3823,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z907,(R Z5707 u126 126),Z907,Z907⟩,⟨(R Z1623 u96 96),(R Z7321 u16 16),(R Z1623 u96 96),(R Z1623 u96 96)⟩,(R u113 Z2558 113)⟩,⟨⟨Z176,(R Z4828 u96 96),Z176,Z176⟩,⟨(R u30 Z1110 30),Z6010,(R u30 Z1110 30),(R u30 Z1110 30)⟩,Z1964,(R Z2835 u120 120)⟩,⟨⟨Z354,(R (R Z5105 u78 78) u96 96),Z354,Z354⟩,⟨Z1207,Z6394,Z1207,Z1207⟩,Z2155,Z3263⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1449 92),(R Z6885 u16 16),(R u92 Z1449 92),(R u92 Z1449 92)⟩,(R u45 Z2336 45),Z3525⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z981,(R (R (R Z5764 u56 56) u96 96) u120 120),Z981,Z981⟩,⟨Z1773,(R Z7379 u16 16),Z1773,Z1773⟩,(R u113 Z2617 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4905 u78 78) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1142 u94 94),Z6158,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z1996,Z2971⟩,⟨⟨Z388,(R Z5143 u78 78),Z388,Z388⟩,⟨Z1279,Z6518,Z1279,Z1279⟩,(R u107 Z2227 107),Z3324⟩,⟨⟨(R u92 Z610 92),Z5420,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R Z1515 u94 94),Z6976,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R Z2457 u16 16),Z3601⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4694 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R (R Z5819 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1850,Z7508,Z1850,Z1850⟩,(R u49 Z2682 49)⟩,⟨⟨Z277,Z5023,Z277,Z277⟩,⟨Z1158,(R Z6238 u16 16),Z1158,Z1158⟩,Z2048,(R u107 Z3033 107)⟩,⟨⟨(R u65 Z440 65),(R (R Z5170 u78 78) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,Z6702,Z1316,Z1316⟩,(R u43 Z2251 43),Z3412⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5504 u56 56) u120 120) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1534 30),(R Z7173 u16 16),(R u30 Z1534 30),(R u30 Z1534 30)⟩,(R u113 Z2507 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4774 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1094,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1094,Z1094⟩,Z1885,Z2759⟩,⟨⟨Z329,(R (R Z5077 u78 78) u84 84),Z329,Z329⟩,⟨Z1184,Z6304,Z1184,Z1184⟩,Z2082,(R u109 Z3147 109)⟩,⟨⟨(R Z506 u78 78),(R (R Z5243 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1360,Z6781,Z1360,Z1360⟩,(R u109 Z2315 109),Z3465⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z5609 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1589,(R Z7294 u16 16),Z1589,Z1589⟩,(R u49 Z2526 49),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3847,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z929,(R (R Z5715 u96 96) u126 126),Z929,Z929⟩,⟨(R u64 (R u30 Z1640 30) 64),(R Z7328 u16 16),(R u64 (R u30 Z1640 30) 64),(R u64 (R u30 Z1640 30) 64)⟩,(R u49 Z2578 49)⟩,⟨⟨Z189,(R Z4861 u96 96),Z189,Z189⟩,⟨Z1114,Z6022,Z1114,Z1114⟩,Z1972,Z2839⟩,⟨⟨Z360,(R (R (R Z5111 u56 56) u78 78) u120 120),Z360,Z360⟩,⟨(R Z1223 u56 56),Z6422,(R Z1223 u56 56),(R Z1223 u56 56)⟩,Z2178,(R u64 Z3271 64)⟩,⟨⟨Z559,(R Z5343 u84 84),Z559,Z559⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u96 96),Z6913,(R (R u92 (R Z1464 u84 84) 92) u96 96),(R (R u92 (R Z1464 u84 84) 92) u96 96)⟩,(R u109 Z2356 109),Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4272 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R Z5774 u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1779,(R Z7392 u16 16),Z1779,Z1779⟩,(R Z2651 u56 56)⟩,⟨⟨Z244,(R (R Z4933 u56 56) u120 120),Z244,Z244⟩,⟨(R Z1146 u94 94),Z6174,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2020,Z2987⟩,⟨⟨Z393,(R (R Z5149 u78 78) u96 96),Z393,Z393⟩,⟨Z1292,Z6606,Z1292,Z1292⟩,(R u107 Z2232 107),Z3339⟩,⟨⟨(R u45 Z634 45),(R Z5452 u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1520 30),Z7032,(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2483,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4715 u56 56) u120 120) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1067,(R Z5837 u126 126),Z1067,Z1067⟩,⟨Z1859,Z7584,Z1859,Z1859⟩,(R u113 Z2708 113)⟩,⟨⟨Z289,(R (R Z5047 u56 56) u120 120),Z289,Z289⟩,⟨Z1167,(R Z6246 u16 16),Z1167,Z1167⟩,Z2053,(R u107 Z3044 107)⟩,⟨⟨Z472,(R (R Z5181 u78 78) u126 126),Z472,Z472⟩,⟨(R u30 Z1326 30),Z6725,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u107 Z2271 107),Z3432⟩,⟨⟨Z756,(R Z5519 u126 126),Z756,Z756⟩,⟨(R u30 Z1540 30),(R Z7177 u16 16),(R u30 Z1540 30),(R u30 Z1540 30)⟩,(R u113 Z2511 113),Z3680⟩⟩,⟨⟨⟨Z141,(R Z4791 u84 84),Z141,Z141⟩,⟨Z1098,Z5962,Z1098,Z1098⟩,(R u109 Z1918 109),(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z334,(R (R Z5081 u78 78) u84 84),Z334,Z334⟩,⟨Z1188,Z6330,Z1188,Z1188⟩,Z2090,(R u64 Z3169 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z5264 u56 56) u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1383 u28 28),Z6801,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u109 Z2322 109),Z3493⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (R Z5621 u56 56) u120 120),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1610,(R Z7300 u16 16),Z1610,Z1610⟩,(R u49 Z2530 49),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R Z5741 u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7339 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z193 u84 84),(R (R Z4872 u56 56) u120 120),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1125,Z6114,Z1125,Z1125⟩,Z1985,(R u113 Z2928 113)⟩,⟨⟨Z369,(R Z5119 u78 78),Z369,Z369⟩,⟨Z1230,Z6438,Z1230,Z1230⟩,Z2205,(R u64 Z3280 64)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z5380 u84 84) u96 96) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u30 Z1468 30),(R Z6920 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3559⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4415 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z993,(R (R (R Z5783 u56 56) u96 96) u120 120),Z993,Z993⟩,⟨Z1784,Z7411,Z1784,Z1784⟩,Z2668⟩,⟨⟨Z257,(R (R Z4975 u56 56) u120 120),Z257,Z257⟩,⟨Z1150,Z6202,Z1150,Z1150⟩,Z2028,(R Z2994 u126 126)⟩,⟨⟨Z397,(R (R (R (R Z5153 u56 56) u78 78) u96 96) u120 120),Z397,Z397⟩,⟨Z1304,Z6638,Z1304,Z1304⟩,(R u107 Z2239 107),Z3372⟩,⟨⟨(R u109 Z663 109),Z5475,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1525 30),(R Z7060 u16 16),(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u49 Z2490 49),Z3637⟩⟩,⟨⟨⟨Z88,(R Z4732 u126 126),Z88,Z88⟩,⟨Z1072,(R (R Z5853 u56 56) u120 120),Z1072,Z1072⟩,⟨Z1870,Z7708,Z1870,Z1870⟩,(R u113 Z2718 113)⟩,⟨⟨Z300,(R Z5058 u78 78),Z300,Z300⟩,⟨Z1176,(R Z6264 u16 16),Z1176,Z1176⟩,Z2060,(R u92 Z3093 92)⟩,⟨⟨Z483,(R (R (R Z5187 u56 56) u78 78) u120 120),Z483,Z483⟩,⟨(R u92 Z1337 92),(R Z6748 u16 16),(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u107 Z2275 107),Z3439⟩,⟨⟨Z773,(R (R (R Z5547 u56 56) u96 96) u120 120),Z773,Z773⟩,⟨Z1572,(R Z7184 u16 16),Z1572,Z1572⟩,(R u113 Z2516 113),Z3691⟩⟩,⟨⟨⟨Z160,(R (R (R Z4795 u56 56) u84 84) u120 120),Z160,Z160⟩,⟨Z1102,Z5978,Z1102,Z1102⟩,Z1939,Z2807⟩,⟨⟨Z343,(R Z5089 u78 78),Z343,Z343⟩,⟨Z1192,Z6342,Z1192,Z1192⟩,(R Z2100 u120 120),(R u64 Z3216 64)⟩,⟨⟨(R u43 Z521 43),(R (R Z5275 u96 96) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1391 92),Z6833,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u109 Z2326 109),Z3500⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5645 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1614,(R Z7307 u16 16),Z1614,Z1614⟩,(R u113 Z2550 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z958,(R Z5754 u96 96),Z958,Z958⟩,⟨Z1755,(R Z7370 u16 16),Z1755,Z1755⟩,(R u113 Z2612 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z4890 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1133,Z6138,Z1133,Z1133⟩,Z1992,Z2958⟩,⟨⟨Z383,(R (R (R Z5134 u56 56) u78 78) u120 120),Z383,Z383⟩,⟨Z1254,Z6502,Z1254,Z1254⟩,(R u43 Z2223 43),Z3320⟩,⟨⟨Z602,(R (R (R Z5408 u56 56) u84 84) u120 120),Z602,Z602⟩,⟨Z1506,Z6942,Z1506,Z1506⟩,(R u109 (R u107 Z2419 107) 109),Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4540 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,(R (R Z5792 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u107 Z1828 107),Z7442,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2678 u84 84)⟩,⟨⟨Z270,(R Z5012 u96 96),Z270,Z270⟩,⟨Z1154,Z6222,Z1154,Z1154⟩,Z2041,(R u43 Z3009 43)⟩,⟨⟨(R u1 Z411 1),(R Z5159 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1312 30),Z6678,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u43 Z2244 43),Z3378⟩,⟨⟨(R Z693 u16 16),(R (R Z5490 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1529 30),(R Z7066 u16 16),(R u30 Z1529 30),(R u30 Z1529 30)⟩,(R u49 Z2496 49),Z3653⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4752 u78 78) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1089,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1089,Z1089⟩,Z1879,Z2731⟩,⟨⟨Z320,(R Z5067 u78 78),Z320,Z320⟩,⟨Z1180,(R Z6286 u16 16),Z1180,Z1180⟩,(R Z2075 u56 56),(R u45 Z3115 45)⟩,⟨⟨Z495,Z5214,Z495,Z495⟩,⟨(R u92 Z1348 92),(R Z6767 u16 16),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u45 Z2301 45),Z3460⟩,⟨⟨Z808,(R Z5598 u96 96),Z808,Z808⟩,⟨Z1580,Z7200,Z1580,Z1580⟩,Z2522,Z3710⟩⟩,⟨⟨⟨Z165,Z4815,Z165,Z165⟩,⟨(R u30 Z1106 30),Z5998,(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z1956,Z2830⟩,⟨⟨Z350,(R (R (R Z5098 u56 56) u78 78) u120 120),Z350,Z350⟩,⟨Z1197,Z6374,Z1197,Z1197⟩,(R u109 (R u107 Z2129 107) 109),(R Z3258 u128 128)⟩,⟨⟨(R u107 Z545 107),(R (R Z5303 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1397,Z6870,Z1397,Z1397⟩,(R u45 Z2330 45),Z3519⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5652 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1618,(R Z7313 u16 16),Z1618,Z1618⟩,(R u113 Z2554 113),Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z908,(R Z5708 u96 96),Z908,Z908⟩,⟨(R u30 Z1627 30),(R Z7324 u16 16),(R u30 Z1627 30),(R u30 Z1627 30)⟩,Z2575⟩,⟨⟨Z178,(R (R Z4834 u56 56) u120 120),Z178,Z178⟩,⟨Z1111,Z6012,Z1111,Z1111⟩,Z1965,(R Z2836 u120 120)⟩,⟨⟨Z356,(R Z5106 u78 78),Z356,Z356⟩,⟨Z1209,Z6402,Z1209,Z1209⟩,Z2175,(R u64 Z3265 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5330 u84 84) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1455 92),Z6889,(R u92 Z1455 92),(R u92 Z1455 92)⟩,(R u45 Z2337 45),Z3540⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z983 u84 84),(R Z5768 u96 96),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1774,(R Z7381 u16 16),Z1774,Z1774⟩,Z2628⟩,⟨⟨(R u65 Z233 65),(R Z4908 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1143 u94 94),Z6162,(R Z1143 u94 94),(R Z1143 u94 94)⟩,Z2006,Z2975⟩,⟨⟨Z389,(R (R (R Z5144 u56 56) u78 78) u120 120),Z389,Z389⟩,⟨Z1281,Z6522,Z1281,Z1281⟩,(R u107 Z2228 107),Z3326⟩,⟨⟨Z613,(R (R Z5427 u56 56) u120 120),Z613,Z613⟩,⟨(R Z1516 u94 94),Z6978,(R Z1516 u94 94),(R Z1516 u94 94)⟩,Z2476,Z3602⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4712 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,(R (R Z5824 u56 56) u120 120),Z1063,Z1063⟩,⟨Z1853,Z7555,Z1853,Z1853⟩,(R u49 Z2688 49)⟩,⟨⟨Z283,(R (R Z5025 u56 56) u120 120),Z283,Z283⟩,⟨Z1162,(R Z6240 u16 16),Z1162,Z1162⟩,Z2049,(R u107 Z3035 107)⟩,⟨⟨Z455,(R Z5172 u78 78),Z455,Z455⟩,⟨Z1317,Z6713,Z1317,Z1317⟩,(R u43 Z2252 43),Z3415⟩,⟨⟨(R Z749 u16 16),(R (R Z5505 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1535 30),(R Z7174 u16 16),(R u30 Z1535 30),(R u30 Z1535 30)⟩,(R u113 Z2508 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4788 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z5903,Z1095,Z1095⟩,Z1887,(R Z2760 u56 56)⟩,⟨⟨Z331,(R (R (R Z5078 u78 78) u84 84) u96 96),Z331,Z331⟩,⟨Z1185,Z6306,Z1185,Z1185⟩,Z2084,(R u109 Z3150 109)⟩,⟨⟨(R Z507 u78 78),(R Z5245 u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1371,Z6788,Z1371,Z1371⟩,(R u109 Z2316 109),Z3488⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5610 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1590,(R Z7295 u16 16),Z1590,Z1590⟩,(R u49 Z2527 49),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z930 u84 84),(R (R Z5721 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7330 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4864 u56 56) u96 96) u120 120),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1115 30),Z6050,(R u30 Z1115 30),(R u30 Z1115 30)⟩,Z1973,Z2893⟩,⟨⟨Z363,(R (R Z5113 u78 78) u126 126),Z363,Z363⟩,⟨(R Z1224 u56 56),Z6426,(R Z1224 u56 56),(R Z1224 u56 56)⟩,Z2202,(R u64 Z3274 64)⟩,⟨⟨Z565,(R Z5346 u84 84),Z565,Z565⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u96 96),(R Z6917 u16 16),(R (R u92 (R Z1465 u84 84) 92) u96 96),(R (R u92 (R Z1465 u84 84) 92) u96 96)⟩,(R u109 Z2357 109),Z3551⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4307 u84 84) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,(R (R (R Z5775 u56 56) u96 96) u120 120),Z988,Z988⟩,⟨Z1780,(R Z7393 u16 16),Z1780,Z1780⟩,(R Z2653 u56 56)⟩,⟨⟨Z247,(R (R Z4942 u84 84) u96 96),Z247,Z247⟩,⟨(R Z1147 u94 94),Z6178,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2021,Z2988⟩,⟨⟨Z394,(R (R Z5150 u78 78) u96 96),Z394,Z394⟩,⟨Z1293,Z6610,Z1293,Z1293⟩,(R u107 Z2233 107),Z3351⟩,⟨⟨(R u109 Z657 109),Z5456,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 Z1521 30),(R Z7037 u16 16),(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R Z2484 u128 128),Z3620⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1068,(R (R Z5843 u56 56) u120 120),Z1068,Z1068⟩,⟨Z1862,Z7608,Z1862,Z1862⟩,(R u113 Z2712 113)⟩,⟨⟨Z292,(R (R (R Z5052 u56 56) u120 120) u126 126),Z292,Z292⟩,⟨Z1172,(R Z6248 u16 16),Z1172,Z1172⟩,Z2054,Z3052⟩,⟨⟨Z475,(R (R (R Z5183 u56 56) u78 78) u120 120),Z475,Z475⟩,⟨Z1327,(R Z6732 u16 16),Z1327,Z1327⟩,(R u107 Z2272 107),Z3433⟩,⟨⟨Z758,(R Z5530 u126 126),Z758,Z758⟩,⟨(R u30 Z1541 30),(R Z7180 u16 16),(R u30 Z1541 30),(R u30 Z1541 30)⟩,(R u113 Z2512 113),Z3682⟩⟩,⟨⟨⟨Z148,(R Z4792 u84 84),Z148,Z148⟩,⟨Z1099,Z5970,Z1099,Z1099⟩,(R u109 Z1924 109),(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z335,(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),Z335,Z335⟩,⟨Z1189,Z6332,Z1189,Z1189⟩,Z2093,(R u64 (R u30 Z3171 30) 64)⟩,⟨⟨(R Z511 u78 78),(R Z5266 u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1385 u28 28),Z6812,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u109 Z2323 109),Z3495⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5628 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1611,(R Z7303 u16 16),Z1611,Z1611⟩,(R u49 Z2531 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z934,(R (R Z5743 u56 56) u120 120),Z934,Z934⟩,⟨Z1731,(R Z7341 u16 16),Z1731,Z1731⟩,(R u113 Z2603 113)⟩,⟨⟨Z194,(R (R Z4879 u56 56) u120 120),Z194,Z194⟩,⟨Z1127,Z6118,Z1127,Z1127⟩,Z1988,(R u113 Z2934 113)⟩,⟨⟨Z372,(R (R (R Z5123 u56 56) u78 78) u120 120),Z372,Z372⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z6442,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,Z2206,(R u64 Z3283 64)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5384 u84 84),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u30 Z1471 30),(R Z6924 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3560⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4498 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z995,(R (R (R (R Z5784 u56 56) u96 96) u120 120) u126 126),Z995,Z995⟩,⟨(R u43 Z1789 43),Z7419,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2675 u120 120)⟩,⟨⟨Z262,(R Z4989 u126 126),Z262,Z262⟩,⟨Z1151,Z6206,Z1151,Z1151⟩,Z2032,Z2996⟩,⟨⟨Z399,(R (R Z5154 u78 78) u96 96),Z399,Z399⟩,⟨Z1305,Z6642,Z1305,Z1305⟩,(R u107 Z2240 107),Z3373⟩,⟨⟨(R u109 Z664 109),(R (R Z5477 u56 56) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1526 30),(R Z7062 u16 16),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u49 Z2491 49),Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4741 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1076,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1076,Z1076⟩,Z1875,(R u113 Z2719 113)⟩,⟨⟨Z308,(R Z5064 u78 78),Z308,Z308⟩,⟨Z1177,(R Z6278 u16 16),Z1177,Z1177⟩,Z2062,(R u92 Z3098 92)⟩,⟨⟨Z484,(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),Z484,Z484⟩,⟨Z1341,Z6758,Z1341,Z1341⟩,(R u107 Z2276 107),Z3452⟩,⟨⟨Z774,(R (R Z5577 u56 56) u120 120),Z774,Z774⟩,⟨Z1576,(R Z7185 u16 16),Z1576,Z1576⟩,(R u113 Z2517 113),Z3694⟩⟩,⟨⟨⟨Z161,(R (R Z4797 u84 84) u126 126),Z161,Z161⟩,⟨(R u30 Z1103 30),Z5982,(R u30 Z1103 30),(R u30 Z1103 30)⟩,Z1943,(R Z2809 u56 56)⟩,⟨⟨Z346,(R Z5090 u78 78),Z346,Z346⟩,⟨Z1193,Z6350,Z1193,Z1193⟩,(R Z2101 u120 120),(R u64 Z3220 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5281 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1392 92),Z6857,(R u92 Z1392 92),(R u92 Z1392 92)⟩,(R u109 Z2327 109),Z3501⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5647 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1615,(R Z7308 u16 16),Z1615,Z1615⟩,(R u113 Z2551 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z959,(R (R (R Z5757 u56 56) u96 96) u120 120),Z959,Z959⟩,⟨Z1756,(R Z7373 u16 16),Z1756,Z1756⟩,(R u113 Z2613 113)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4899 u56 56) u120 120) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1134,Z6142,Z1134,Z1134⟩,Z1993,Z2965⟩,⟨⟨Z384,(R (R Z5136 u78 78) u126 126),Z384,Z384⟩,⟨Z1275,Z6506,Z1275,Z1275⟩,(R u43 Z2224 43),Z3321⟩,⟨⟨(R u92 Z603 92),(R (R Z5410 u84 84) u126 126),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1507,Z6959,Z1507,Z1507⟩,(R u109 (R u107 Z2420 107) 109),Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4574 u56 56) u96 96) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,(R (R Z5798 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1833,Z7489,Z1833,Z1833⟩,(R (R Z2679 u84 84) u120 120)⟩,⟨⟨Z272,(R Z5014 u96 96),Z272,Z272⟩,⟨Z1155,Z6226,Z1155,Z1155⟩,Z2043,(R u43 Z3018 43)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1313 30),Z6682,(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u43 Z2246 43),Z3380⟩,⟨⟨Z724,(R Z5497 u126 126),Z724,Z724⟩,⟨(R u30 Z1531 30),Z7087,(R u30 Z1531 30),(R u30 Z1531 30)⟩,(R u49 Z2499 49),Z3654⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4753 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1090,(R (R Z5865 u56 56) u120 120),Z1090,Z1090⟩,Z1880,Z2754⟩,⟨⟨Z321,(R (R (R Z5069 u56 56) u78 78) u120 120),Z321,Z321⟩,⟨Z1181,(R Z6288 u16 16),Z1181,Z1181⟩,Z2077,(R u45 Z3119 45)⟩,⟨⟨Z499,(R Z5220 u126 126),Z499,Z499⟩,⟨(R u92 Z1349 92),(R Z6775 u16 16),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u45 Z2310 45),Z3462⟩,⟨⟨Z810,Z5600,Z810,Z810⟩,⟨Z1581,Z7234,Z1581,Z1581⟩,(R u49 Z2523 49),Z3712⟩⟩,⟨⟨⟨Z166,(R Z4816 u96 96),Z166,Z166⟩,⟨Z1107,Z6002,Z1107,Z1107⟩,Z1959,Z2831⟩,⟨⟨Z351,(R Z5099 u78 78),Z351,Z351⟩,⟨Z1201,Z6382,Z1201,Z1201⟩,(R u109 (R u107 Z2139 107) 109),(R Z3260 u128 128)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5308 u56 56) u120 120) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1412,Z6871,Z1412,Z1412⟩,(R u45 Z2333 45),Z3521⟩,⟨⟨Z883,(R Z5661 u126 126),Z883,Z883⟩,⟨(R Z1619 u96 96),(R Z7316 u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u113 Z2555 113),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3842,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,(R Z5711 u96 96),Z926,Z926⟩,⟨(R u64 (R u30 Z1629 30) 64),(R Z7325 u16 16),(R u64 (R u30 Z1629 30) 64),(R u64 (R u30 Z1629 30) 64)⟩,(R u49 Z2576 49)⟩,⟨⟨Z185,(R Z4836 u126 126),Z185,Z185⟩,⟨(R u30 Z1112 30),Z6014,(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z1967,(R Z2837 u120 120)⟩,⟨⟨Z357,(R Z5107 u78 78),Z357,Z357⟩,⟨Z1218,Z6406,Z1218,Z1218⟩,Z2176,(R u64 Z3267 64)⟩,⟨⟨(R u107 Z557 107),(R Z5332 u84 84),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),Z6895,(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,(R u45 Z2338 45),Z3545⟩⟩,⟨⟨⟨Z35,(R (R Z4183 u78 78) u126 126),Z35,Z35⟩,⟨(R Z984 u84 84),(R (R (R Z5770 u56 56) u96 96) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1775,(R Z7386 u16 16),Z1775,Z1775⟩,Z2648⟩,⟨⟨(R u65 Z237 65),(R (R Z4911 u78 78) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1144,(R Z6170 u16 16),Z1144,Z1144⟩,Z2017,Z2976⟩,⟨⟨Z390,(R (R Z5146 u78 78) u126 126),Z390,Z390⟩,⟨Z1286,Z6526,Z1286,Z1286⟩,(R u107 Z2229 107),Z3327⟩,⟨⟨(R u45 Z622 45),Z5432,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1517 u94 94),Z6980,(R Z1517 u94 94),(R Z1517 u94 94)⟩,Z2479,Z3603⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4713 u56 56) u120 120) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1064,(R (R Z5828 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1856,Z7562,Z1856,Z1856⟩,(R u49 Z2693 49)⟩,⟨⟨Z285,(R (R Z5032 u56 56) u120 120),Z285,Z285⟩,⟨Z1163,(R Z6242 u16 16),Z1163,Z1163⟩,Z2050,(R u107 Z3037 107)⟩,⟨⟨Z459,(R (R (R Z5174 u56 56) u78 78) u120 120),Z459,Z459⟩,⟨(R u30 Z1324 30),(R Z6715 u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u107 Z2269 107),Z3417⟩,⟨⟨Z753,Z5510,Z753,Z753⟩,⟨(R u30 Z1538 30),(R Z7175 u16 16),(R u30 Z1538 30),(R u30 Z1538 30)⟩,(R u113 Z2509 113),Z3674⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4789 u84 84) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1096,Z5954,Z1096,Z1096⟩,Z1888,Z2770⟩,⟨⟨Z332,(R (R Z5079 u78 78) u84 84),Z332,Z332⟩,⟨Z1186,Z6318,Z1186,Z1186⟩,Z2086,(R u109 Z3151 109)⟩,⟨⟨(R Z508 u78 78),(R Z5248 u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1381 u28 28),Z6794,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u109 Z2317 109),Z3489⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R (R Z5613 u56 56) u96 96) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1591,(R Z7296 u16 16),Z1591,Z1591⟩,(R u49 Z2528 49),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),(R (R Z5728 u56 56) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7332 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z191 u84 84),(R (R Z4866 u96 96) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1122,Z6102,Z1122,Z1122⟩,Z1981,(R u49 Z2898 49)⟩,⟨⟨Z365,(R Z5116 u78 78),Z365,Z365⟩,⟨(R Z1225 u56 56),Z6430,(R Z1225 u56 56),(R Z1225 u56 56)⟩,Z2203,(R u64 Z3276 64)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5348 u56 56) u84 84) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1466,(R Z6918 u16 16),Z1466,Z1466⟩,(R u109 Z2360 109),Z3553⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4378,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R (R Z5777 u96 96) u126 126),Z990,Z990⟩,⟨Z1781,Z7399,Z1781,Z1781⟩,(R Z2654 u56 56)⟩,⟨⟨Z255,(R Z4946 u84 84),Z255,Z255⟩,⟨Z1148,Z6182,Z1148,Z1148⟩,Z2022,Z2992⟩,⟨⟨Z395,(R (R Z5151 u78 78) u96 96),Z395,Z395⟩,⟨Z1301,Z6618,Z1301,Z1301⟩,(R u107 Z2234 107),Z3355⟩,⟨⟨(R u109 Z659 109),(R Z5462 u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 Z1522 30),(R Z7053 u16 16),(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R Z2485 u128 128),Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4720 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1070,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1070,Z1070⟩,⟨Z1866,Z7669,Z1866,Z1866⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z295 u78 78),(R Z5056 u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1173,(R Z6250 u16 16),Z1173,Z1173⟩,Z2056,(R u64 Z3063 64)⟩,⟨⟨Z478,(R Z5184 u78 78),Z478,Z478⟩,⟨(R u92 Z1335 92),Z6736,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u107 Z2273 107),Z3434⟩,⟨⟨Z767,(R Z5540 u126 126),Z767,Z767⟩,⟨(R u30 Z1544 30),(R Z7181 u16 16),(R u30 Z1544 30),(R u30 Z1544 30)⟩,(R u113 Z2513 113),Z3683⟩⟩,⟨⟨⟨Z158,(R Z4793 u84 84),Z158,Z158⟩,⟨(R u30 Z1100 30),Z5972,(R u30 Z1100 30),(R u30 Z1100 30)⟩,(R u109 Z1925 109),(R Z2783 u120 120)⟩,⟨⟨Z336,(R (R (R Z5086 u78 78) u84 84) u126 126),Z336,Z336⟩,⟨Z1190,Z6334,Z1190,Z1190⟩,(R Z2098 u120 120),(R u64 (R u30 Z3173 30) 64)⟩,⟨⟨Z512,(R Z5270 u96 96),Z512,Z512⟩,⟨(R u92 Z1387 92),Z6823,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u109 Z2324 109),Z3496⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5634 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1612,(R Z7304 u16 16),Z1612,Z1612⟩,(R u49 Z2532 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z936,(R (R Z5747 u56 56) u120 120),Z936,Z936⟩,⟨Z1742,(R Z7345 u16 16),Z1742,Z1742⟩,(R u113 Z2604 113)⟩,⟨⟨(R u1 Z195 1),(R Z4881 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1128,Z6122,Z1128,Z1128⟩,Z1990,Z2942⟩,⟨⟨(R Z377 u16 16),(R (R Z5125 u78 78) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),Z6476,(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,(R u43 Z2213 43),Z3317⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z5386 u56 56) u84 84) u120 120),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1477,Z6933,Z1477,Z1477⟩,(R u45 (R u43 Z2395 43) 45),Z3561⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4500 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z996,(R (R (R Z5785 u56 56) u96 96) u120 120),Z996,Z996⟩,⟨(R u107 Z1815 107),Z7429,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2676 u84 84) u120 120)⟩,⟨⟨Z267,(R Z5002 u96 96),Z267,Z267⟩,⟨Z1152,Z6214,Z1152,Z1152⟩,Z2035,(R Z2997 u126 126)⟩,⟨⟨Z402,(R (R (R Z5155 u78 78) u96 96) u126 126),Z402,Z402⟩,⟨Z1306,Z6646,Z1306,Z1306⟩,(R u107 Z2241 107),Z3375⟩,⟨⟨Z676,(R (R Z5484 u56 56) u120 120),Z676,Z676⟩,⟨(R u30 Z1527 30),(R Z7064 u16 16),(R u30 Z1527 30),(R u30 Z1527 30)⟩,(R u49 Z2492 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4745,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1077,(R (R Z5859 u56 56) u120 120),Z1077,Z1077⟩,Z1876,(R u113 Z2720 113)⟩,⟨⟨Z309,(R Z5065 u78 78),Z309,Z309⟩,⟨Z1178,(R Z6280 u16 16),Z1178,Z1178⟩,(R Z2072 u56 56),(R Z3099 u128 128)⟩,⟨⟨Z485,(R (R (R Z5189 u56 56) u78 78) u120 120),Z485,Z485⟩,⟨Z1342,(R Z6764 u16 16),Z1342,Z1342⟩,(R u107 Z2277 107),Z3454⟩,⟨⟨Z775,(R Z5579 u126 126),Z775,Z775⟩,⟨Z1578,(R Z7186 u16 16),Z1578,Z1578⟩,(R u113 Z2518 113),Z3707⟩⟩,⟨⟨⟨Z162,(R Z4798 u84 84),Z162,Z162⟩,⟨(R u30 Z1104 30),Z5984,(R u30 Z1104 30),(R u30 Z1104 30)⟩,Z1950,Z2827⟩,⟨⟨Z347,(R Z5094 u78 78),Z347,Z347⟩,⟨Z1194,Z6358,Z1194,Z1194⟩,Z2102,Z3237⟩,⟨⟨(R u43 Z531 43),(R (R Z5288 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1394 92),Z6863,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u109 Z2328 109),Z3506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5648 u56 56) u120 120) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1616,(R Z7309 u16 16),Z1616,Z1616⟩,(R u113 Z2552 113),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3885,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R (R Z5759 u96 96) u126 126),Z960,Z960⟩,⟨Z1768,(R Z7374 u16 16),Z1768,Z1768⟩,(R u113 Z2614 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z4900 u56 56) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1137,Z6150,Z1137,Z1137⟩,Z1994,Z2968⟩,⟨⟨Z385,(R (R Z5138 u78 78) u96 96),Z385,Z385⟩,⟨Z1276,Z6510,Z1276,Z1276⟩,(R u43 Z2225 43),Z3322⟩,⟨⟨(R u92 Z605 92),(R (R (R (R Z5413 u56 56) u84 84) u120 120) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1513 u94 94),Z6967,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4576 u56 56) u96 96) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1005,Z1005⟩,⟨Z1837,Z7501,Z1837,Z1837⟩,(R (R Z2680 u84 84) u120 120)⟩,⟨⟨Z273,(R (R (R Z5017 u56 56) u96 96) u120 120),Z273,Z273⟩,⟨Z1156,(R Z6234 u16 16),Z1156,Z1156⟩,Z2044,(R u107 Z3028 107)⟩,⟨⟨(R u1 Z423 1),(R Z5165 u78 78),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u30 Z1314 30),Z6690,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u43 Z2249 43),Z3388⟩,⟨⟨(R Z746 u16 16),(R (R Z5499 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u30 Z1532 30),Z7112,(R u30 Z1532 30),(R u30 Z1532 30)⟩,(R u49 Z2505 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1091,(R (R (R Z5869 u56 56) u120 120) u126 126),Z1091,Z1091⟩,Z1882,(R Z2756 u56 56)⟩,⟨⟨Z323,(R (R Z5074 u78 78) u84 84),Z323,Z323⟩,⟨Z1182,Z6294,Z1182,Z1182⟩,Z2079,(R u109 Z3143 109)⟩,⟨⟨Z501,(R Z5225 u96 96),Z501,Z501⟩,⟨Z1353,(R Z6777 u16 16),Z1353,Z1353⟩,(R u45 Z2312 45),Z3463⟩,⟨⟨Z812,(R Z5606 u126 126),Z812,Z812⟩,⟨Z1582,Z7246,Z1582,Z1582⟩,(R u49 Z2524 49),Z3715⟩⟩,⟨⟨⟨Z167,(R (R Z4822 u56 56) u120 120),Z167,Z167⟩,⟨Z1108,Z6005,Z1108,Z1108⟩,Z1961,Z2833⟩,⟨⟨Z352,(R (R Z5100 u78 78) u126 126),Z352,Z352⟩,⟨Z1202,Z6386,Z1202,Z1202⟩,(R u109 (R u107 Z2140 107) 109),(R Z3261 u128 128)⟩,⟨⟨(R u107 Z548 107),(R (R Z5309 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1442 92),Z6872,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u45 Z2334 45),Z3522⟩,⟨⟨Z904,(R (R (R Z5668 u56 56) u96 96) u120 120),Z904,Z904⟩,⟨(R Z1620 u96 96),(R Z7317 u16 16),(R Z1620 u96 96),(R Z1620 u96 96)⟩,(R u113 Z2556 113),Z3817⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19472 ok19472)
