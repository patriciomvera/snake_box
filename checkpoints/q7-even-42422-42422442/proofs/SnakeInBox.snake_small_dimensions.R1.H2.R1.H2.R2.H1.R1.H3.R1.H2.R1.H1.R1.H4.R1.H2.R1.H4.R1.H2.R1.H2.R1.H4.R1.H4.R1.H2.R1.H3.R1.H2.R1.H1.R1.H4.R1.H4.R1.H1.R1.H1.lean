import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s31439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195197) (lf 129749620326448) (lf 57349)) (node (lf 1008894837821472912) (lf 9150593946049359642640) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17114325151) (lf 123158187999296) (lf 17114325151) (lf 17114325151)) (node (lf 16040927463) (lf 738678309214519308) (lf 16040927463) (lf 16040927463))) (node (node (lf 79790579942186610048679940) (lf 3277173) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 92919873962120) (lf 1116979577059786780) (lf 92919873962120) (lf 92919873962120)) (node (lf 8560262142083443753096) (lf 950350790772703252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 2089199) (lf 738678309348737038) (lf 2089199) (lf 2089199))) (node (node (lf 10671480971) (lf 1144021518340046878) (lf 10671480971) (lf 10671480971)) (node (lf 26941055115281) (lf 9150404802561591132190) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728711) (lf 116009885696042) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 114359947362352) (lf 2056315) (lf 2056315))) (node (node (lf 10671546515) (lf 1144037463741677664) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023577) (lf 7379562415175108132908) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843423) (lf 639585917098639368) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 1098968476816998436) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597579) (lf 3408201) (lf 127550328635448) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 9371657641756916432920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953567392) (lf 139653010145376) (lf 12953567392) (lf 12953567392)) (node (lf 15638257833) (lf 8560027917512914272268) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379382255801213173892) (lf 3277185) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772115115) (lf 1144008871808172060) (lf 15772115115) (lf 15772115115)) (node (lf 8781650092566125297862) (lf 122606956314666) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 936826793187737614) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389073414974177288) (lf 13087637548) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16308953267) (lf 9150593953745941037086) (lf 16308953267) (lf 16308953267)) (node (lf 6510288921) (lf 122609505796144) (lf 6510288921) (lf 6510288921)) (node (lf 16779215084) (lf 127554087092280) (lf 16779215084) (lf 16779215084))) (node (node (lf 119307817394313) (lf 9663905808) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276699) (lf 139649520484396) (lf 105015911276699) (lf 105015911276699)) (node (lf 942181) (lf 738665108900970504) (lf 942181) (lf 942181)) (node (lf 3440925) (lf 1044926379994841126) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3473751) (lf 1099005860212703292) (lf 10000343173)) (node (lf 15503532199) (lf 9371720692151699734552) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276495052932) (lf 116007603994632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181262891) (lf 801717702841729036) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 878301993096364056) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 13422362652) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085524113) (lf 116009483042852) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712114389) (lf 765693304540315668) (lf 16712114389) (lf 16712114389))) (node (node (lf 936836693155233928) (lf 1116999922186387510) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134152365310100) (lf 105564391079976) (lf 134152365310100) (lf 134152365310100)) (node (lf 761931) (lf 127557509644344) (lf 761931) (lf 761931)) (node (lf 8120967233) (lf 747687701318516772) (lf 8120967233) (lf 8120967233))) (node (node (lf 837756402512576650) (lf 9371702673355143708688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1423172670715281452) (lf 105565330604086) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1990891) (lf 8560054936911655288840) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 1098971775351783466) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 7822320290746845429784) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 76972189777932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906726061) (lf 1098955282677432332) (lf 15906726061) (lf 15906726061))) (node (node (lf 774698310208405636) (lf 116559171977244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819194023) (lf 7379454321087469649950) (lf 12819194023) (lf 12819194023)) (node (lf 134704470204565) (lf 116009617195046) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 91270203015206) (lf 17114783927) (lf 17114783927))) (node (node (lf 10182981046451145187332) (lf 1144024269602144328) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 105015642742935) (lf 9371954888128416448552) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 1062972120357503038) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 882795691481890852) (lf 3211529) (lf 3211529))) (node (node (lf 8191075032088930599054) (lf 8264979093723850162192) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117051) (lf 9371810782835944980538) (lf 140200686117051) (lf 140200686117051)) (node (lf 15906709733) (lf 1062924286098374664) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 8560172049193664806954) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 1044942872669356080) (lf 155659)) (node (lf 1008911880453030032) (lf 774702701744455704) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738356260913) (lf 123158724870216) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040911015) (lf 801728703997820940) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325703) (lf 3408249) (lf 92919001325703) (lf 92919001325703)) (node (lf 127554691580040) (lf 864783491727163420) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893197963) (lf 116008409301012) (lf 13893197963) (lf 13893197963)) (node (lf 17114718415) (lf 87970460139534) (lf 17114718415) (lf 17114718415))) (node (node (lf 7600770206283894702214) (lf 900827139132686376) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381414440) (lf 8264979101420431556638) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023647) (lf 1004407181917274154) (lf 2023647) (lf 2023647)) (node (lf 2089211) (lf 134151156957232) (lf 2089211) (lf 2089211))) (node (node (lf 12282159239) (lf 7084234350616960499728) (lf 12282159239) (lf 12282159239)) (node (lf 11511308765289750265880) (lf 8265006130714777223212) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1843297) (lf 738678308946083848) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 8560226089090658467876) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3359055) (lf 882809985133166652) (lf 1089541)) (node (lf 11342749829) (lf 92369177608216) (lf 11342749829) (lf 11342749829)) (node (lf 565315) (lf 950336496316022792) (lf 565315) (lf 565315)) (node (lf 15638241481) (lf 747674507178983436) (lf 15638241481) (lf 15638241481))) (node (node (lf 7379454317793767399556) (lf 107212047613968) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538393350187) (lf 1116992771199516700) (lf 33538393350187) (lf 33538393350187)) (node (lf 8781650092016033906830) (lf 14966587448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 882783596854083598) (lf 2007157) (lf 2007157))) (node (node (lf 88520417992845) (lf 1008913530458210348) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 94569274638376) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101272277) (lf 129757338239024) (lf 15101272277) (lf 15101272277)) (node (lf 16376496348) (lf 104464342564924) (lf 16376496348) (lf 16376496348))) (node (node (lf 972861642219094152) (lf 6198817656675055681552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001260109995) (lf 8265096202707324796972) (lf 138001260109995) (lf 138001260109995)) (node (lf 942187) (lf 7674584199774221926408) (lf 942187) (lf 942187)) (node (lf 3408159) (lf 1044926379994873894) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 15503515783) (lf 9150404799263056248856) (lf 15503515783) (lf 15503515783)) (node (lf 13490512007) (lf 1044951121154342920) (lf 13490512007) (lf 13490512007)) (node (lf 15906726059) (lf 936825693676109836) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888523) (lf 954870333587488792) (lf 24740957888523) (lf 24740957888523)) (node (lf 59927477723173) (lf 13825064988) (lf 59927477723173) (lf 59927477723173)) (node (lf 696403) (lf 950363985986175012) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 81367887446036) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 878307492936286266) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 9371810772940340330536) (lf 31339772796967) (lf 31339772796967)) (node (lf 1007691) (lf 134154579509304) (lf 1007691) (lf 1007691)) (node (lf 3187075) (lf 765702099828031524) (lf 3187075) (lf 3187075))) (node (node (lf 10478164998020038606868) (lf 94567664025616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738356244535) (lf 9371846809433940754486) (lf 35738356244535) (lf 35738356244535)) (node (lf 1597603) (lf 936823494652854280) (lf 1597603) (lf 1597603)) (node (lf 3424553) (lf 1044928579018096682) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 139648178307096) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 1062965519932293132) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 1044912086343712780) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 139651063988252) (lf 1171471) (lf 1171471)) (node (lf 16040583339) (lf 9371702681051725103134) (lf 16040583339) (lf 16040583339)) (node (lf 9002984002601856041108) (lf 122606687027238) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131113) (lf 93469226237994) (lf 8121131113) (lf 8121131113))) (node (node (lf 14295441557) (lf 15033983072) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974220161174) (lf 7379517379178834346028) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956932425629850) (lf 1071972723750453328) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178765) (lf 1071946878650023972) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140077751713934) (lf 105562780467216) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575583) (lf 139650460008506) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 8560226073697495678984) (lf 16443613413) (lf 16443613413)) (node (lf 3309875) (lf 97860561813552) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1062977062656868400) (lf 1204357)) (node (lf 417827) (lf 900803493189877784) (lf 417827) (lf 417827)) (node (lf 4362592305) (lf 9371954905720602493000) (lf 4362592305) (lf 4362592305)) (node (lf 1908841) (lf 1044923083876270092) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454789) (lf 3187075) (lf 92918464454789) (lf 92918464454789)) (node (lf 10994736881380184383522) (lf 1008898681950502940) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 61028331806735) (lf 950373880517230612) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906709713) (lf 6272631653468280750094) (lf 15906709713) (lf 15906709713))) (node (node (lf 44531361898509) (lf 1144006675268616232) (lf 44531361898509) (lf 44531361898509)) (node (lf 11215908654132547092496) (lf 9371810767442782191646) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023575) (lf 1071972721200316458) (lf 2023575) (lf 2023575)) (node (lf 17114816755) (lf 936846589766008882) (lf 17114816755) (lf 17114816755))) (node (node (lf 10330428896601853558792) (lf 9371630615761105649680) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638710399019) (lf 7600959372857044434988) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622460577) (lf 801728703729385480) (lf 123709622460577) (lf 123709622460577)) (node (lf 3375385) (lf 765703199339659302) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 936856480001851452) (lf 4630585349)) (node (lf 8412490009117514285188) (lf 6715389545532692463640) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 116009215262728) (lf 1613893) (lf 1613893)) (node (lf 16712016041) (lf 765688906225369100) (lf 16712016041) (lf 16712016041))) (node (node (lf 2885804043) (lf 878301992559493136) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 1008908577555300380) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412305) (lf 127558315409512) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712114419) (lf 1071934784022216718) (lf 16712114419) (lf 16712114419))) (node (node (lf 114909770817679) (lf 1144021519279570988) (lf 114909770817679) (lf 114909770817679)) (node (lf 12013838485) (lf 100066832859176) (lf 12013838485) (lf 12013838485)) (node (lf 15101272265) (lf 950373882530496562) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443678942) (lf 129753110380604) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2080612379) (lf 9150296708473952649232) (lf 2080612379) (lf 2080612379)) (node (lf 1126004372998013082) (lf 9371954890327439704108) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 747672308692598792) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 801734195516145706) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 31338833174565) (lf 102264782405656) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 1004392886252634124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9224444023324234301610) (lf 1098955282677366796) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 107212987154460) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739125925) (lf 17046683676) (lf 130303739125925) (lf 130303739125925)) (node (lf 1990867) (lf 1004417077119418404) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 90170691289124) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 1144016570873266234) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9371846801737359360040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810643) (lf 116012436029500) (lf 1810643) (lf 1810643)) (node (lf 3252619) (lf 7231889378995314442276) (lf 3252619) (lf 3252619))) (node (node (lf 10551960965571011592206) (lf 9371720687753653223440) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956087) (lf 136351656640566) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258181) (lf 7674647250169005228040) (lf 7047258181) (lf 7047258181)) (node (lf 3260715) (lf 882798990016872490) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3342701) (lf 13356032135) (lf 13356032135)) (node (lf 57728186064937) (lf 9371954879332323426328) (lf 57728186064937) (lf 57728186064937)) (node (lf 119311039013001) (lf 950350790370050062) (lf 119311039013001) (lf 119311039013001)) (node (lf 1648386740300070990) (lf 7674728317161321299980) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 9961593097067841052682) (lf 878301993499017246) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16040386703) (lf 94568603549726) (lf 16040386703) (lf 16040386703)) (node (lf 680007) (lf 950367284655325222) (lf 680007) (lf 680007)) (node (lf 113643491687329514818043960) (lf 1044928582776586282) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1677910035) (lf 1008922875703066708) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558569) (lf 8264961094718503436332) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820701) (lf 6051162634893771505672) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 1062939679261130788) (lf 3326221) (lf 3326221))) (node (node (lf 106113677910161) (lf 109960827043856) (lf 106113677910161) (lf 106113677910161)) (node (lf 105015911309471) (lf 9150593969139103825978) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443547813) (lf 720654015100207116) (lf 16443547813) (lf 16443547813)) (node (lf 3178809) (lf 114354578456624) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 8707718984583891894322) (lf 1204359)) (node (lf 1466531) (lf 1143997876691763224) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 123159530176596) (lf 4362543153) (lf 4362543153)) (node (lf 13282196222757367775272) (lf 738667308461096972) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550774955) (lf 837764092583575580) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929465358) (lf 1098994317488193556) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15973810384) (lf 7010510423617259749390) (lf 15973810384) (lf 15973810384))) (node (node (lf 26939175837705) (lf 878307491996762156) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920813158002606098) (lf 139648580960286) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120901717) (lf 14965735472) (lf 8120901717) (lf 8120901717)) (node (lf 16846250171) (lf 10737909816) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330573028832560971784) (lf 819734300642738192) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 94905178124558541550665754) (lf 113261241024556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1013431976714698912) (lf 936836692550746120) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490073) (lf 936839987327270950) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3424597) (lf 1044949469739221052) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 7600833261072361553944) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026937276696404162) (lf 950352988990685192) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449976939) (lf 8560054939110678544396) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 1008895936393117712) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 927847081589604380) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448521) (lf 950352990869733412) (lf 14027448521) (lf 14027448521)) (node (lf 16712114405) (lf 6272631656766815633428) (lf 16712114405) (lf 16712114405))) (node (node (lf 114909770817673) (lf 954870335600754742) (lf 114909770817673) (lf 114909770817673)) (node (lf 11946721428) (lf 7084387486198430908456) (lf 11946721428) (lf 11946721428)) (node (lf 14564270233) (lf 14965768248) (lf 14564270233) (lf 14564270233)) (node (lf 9408965512754617893054) (lf 1062977066146562152) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671579275) (lf 7084306408210998558736) (lf 10671579275) (lf 10671579275)) (node (lf 35738222026781) (lf 102266795671606) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 765686706665242632) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 936842186350526506) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 26940786663433) (lf 105563317338136) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 122604942131212) (lf 44535120437257) (lf 44535120437257)) (node (lf 200118431989804) (lf 882782497342423052) (lf 200118431989804) (lf 200118431989804))) (node (node (lf 95117487743115) (lf 107214866432028) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983303844) (lf 1144037459110920220) (lf 129753983303844) (lf 129753983303844)) (node (lf 102762089264516544363790356) (lf 1062972118612672548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130743) (lf 1044925284241702948) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190542357) (lf 1116999922857476160) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841255) (lf 139649252048936) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056415) (lf 129757338239036) (lf 2056415) (lf 2056415)) (node (lf 3318163) (lf 8781415881189735350308) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572064459407374) (lf 9150404794865009737744) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 9371954895824997842998) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315693605) (lf 855758700152324104) (lf 7315693605) (lf 7315693605)) (node (lf 3211569) (lf 1071950177185005610) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 92919941079177) (lf 864777994168942620) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 116008006680590) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718439) (lf 8707800028486463782924) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956871) (lf 954870333990141982) (lf 9731956871) (lf 9731956871)) (node (lf 130853293572238) (lf 6863008537417445982238) (lf 130853293572238) (lf 130853293572238)) (node (lf 1827033) (lf 1098994318696153126) (lf 1827033) (lf 1827033)) (node (lf 136905708437720) (lf 10737877040) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10268893331) (lf 1117015865977405536) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136297) (lf 102266124582956) (lf 66524279136297) (lf 66524279136297)) (node (lf 794719) (lf 630578718649188360) (lf 794719) (lf 794719)) (node (lf 3326223) (lf 936838887815741476) (lf 3326223) (lf 3326223))) (node (node (lf 123705863905425) (lf 116557896908816) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200551866527) (lf 8265042170506912530496) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047274535) (lf 6272559594774731063308) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 104457765879856) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 90117) (lf 3244349) (lf 130849266171952) (lf 90117)) (node (lf 1008911880453079192) (lf 9371954874934276915216) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9371810785588751548574) (lf 136352327729216) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16577798375) (lf 747685508469276684) (lf 16577798375) (lf 16577798375))) (node (node (lf 79791760605864921497911300) (lf 3342709) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127554691580068) (lf 1144001175226662940) (lf 127554691580068) (lf 127554691580068)) (node (lf 1663051) (lf 950352989795991572) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 765699907113009166) (lf 1958095) (lf 1958095))) (node (node (lf 13892706443) (lf 878301994170105896) (lf 13892706443) (lf 13892706443)) (node (lf 35737416605713) (lf 9371765731446508404766) (lf 35737416605713) (lf 35737416605713)) (node (lf 2023635) (lf 116009885728810) (lf 2023635) (lf 2023635)) (node (lf 8523833451) (lf 127554087092272) (lf 8523833451) (lf 8523833451))) (node (node (lf 12282159251) (lf 1144050657881211000) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 105564659515436) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 639585917903945736) (lf 1827023) (lf 1827023)) (node (lf 3391763) (lf 7674728330355460833316) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1335443) (lf 3424585) (lf 129749620326456) (lf 1335443)) (node (lf 10773348921001831055364) (lf 6715371531134182948888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953567392) (lf 139654620758136) (lf 12953567392) (lf 12953567392)) (node (lf 136904835915977) (lf 8707601870102859120652) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454313395251101828) (lf 3342721) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8633913990596238000266) (lf 12214255644) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8191291231262545068174) (lf 14161281072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662515) (lf 78069352562702) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389090457605750796) (lf 954857689941966892) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12550824083) (lf 9371954882630858309662) (lf 12550824083) (lf 12550824083)) (node (lf 8120901705) (lf 127557509644336) (lf 8120901705) (lf 8120901705)) (node (lf 16779215068) (lf 129753110380600) (lf 16779215068) (lf 16779215068))) (node (node (lf 720660063086346376) (lf 1008885487810871312) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911211163) (lf 8265069181109560524844) (lf 105015911211163) (lf 105015911211163)) (node (lf 827427) (lf 738665109437841416) (lf 827427) (lf 827427)) (node (lf 3473693) (lf 855775192826740774) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3539287) (lf 1071986461069115452) (lf 11074084997)) (node (lf 127005875314855) (lf 7084369463003828371480) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302198343) (lf 122604673761288) (lf 5302198343) (lf 5302198343)) (node (lf 16040960235) (lf 76969572433932) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 864780748853870616) (lf 13624500363) (lf 13624500363)) (node (lf 59927477755949) (lf 1008916274136809500) (lf 59927477755949) (lf 59927477755949)) (node (lf 14027399313) (lf 122606552809508) (lf 14027399313) (lf 14027399313)) (node (lf 16443547861) (lf 81367618945044) (lf 16443547861) (lf 16443547861))) (node (node (lf 936836693155217544) (lf 1144014371850010678) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16375906452) (lf 7600923341861002149928) (lf 16375906452) (lf 16375906452)) (node (lf 761883) (lf 127558314950712) (lf 761883) (lf 761883)) (node (lf 211114689232960) (lf 747687701855387684) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 33537050976269) (lf 6715389541134645952528) (lf 33537050976269) (lf 33537050976269)) (node (lf 1423171021246398492) (lf 9150449851752004452406) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 1925315) (lf 74770549178376) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 8707664936990316838954) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 116558433779736) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035271) (lf 122604942229516) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941733) (lf 855760899175579660) (lf 1941733) (lf 1941733))) (node (node (lf 94567664820362) (lf 116561319460892) (lf 94567664820362) (lf 94567664820362)) (node (lf 11476983951) (lf 92369580261406) (lf 11476983951) (lf 11476983951)) (node (lf 9003002018649834406084) (lf 122606686961702) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 1044926383753330726) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 13826023502) (lf 10268876947) (lf 10268876947)) (node (lf 135802505322663) (lf 9372062974519473537064) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 1071972722542493758) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 936838887815643172) (lf 3227913) (lf 3227913))) (node (node (lf 8191210140627843104918) (lf 9150422809263519252496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575607) (lf 116560715481146) (lf 12953575607) (lf 12953575607)) (node (lf 16443580645) (lf 1071931485487333384) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 8560226092389193351210) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 1062957271447273520) (lf 77978150488493595035746308)) (node (lf 303139) (lf 819738698689249304) (lf 303139) (lf 303139)) (node (lf 4362592317) (lf 136352864600136) (lf 4362592317) (lf 4362592317)) (node (lf 16577781927) (lf 87970325921804) (lf 16577781927) (lf 16577781927))) (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 127554691563656) (lf 900812289282998300) (lf 127554691563656) (lf 127554691563656)) (node (lf 1053955576127045770) (lf 116008409333780) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040960233) (lf 87970460172302) (lf 16040960233) (lf 16040960233))) (node (node (lf 1187857) (lf 1008898686447255592) (lf 1187857) (lf 1187857)) (node (lf 1369121227708629008) (lf 9150422816960100646942) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1826967) (lf 950367284923760682) (lf 1826967) (lf 1826967)) (node (lf 2056435) (lf 97867272749106) (lf 2056435) (lf 2056435))) (node (node (lf 6715326495144419672198) (lf 83572547584016) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511308769138242289688) (lf 9150449846254446313516) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 12986944728738600517712) (lf 747685508200841224) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 8707800041680603316260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3408207) (lf 936853181466918972) (lf 872488965)) (node (lf 15369314469) (lf 7822176175558769311768) (lf 15369314469) (lf 15369314469)) (node (lf 1614019) (lf 1004379691844468744) (lf 1614019) (lf 1614019)) (node (lf 15638241449) (lf 747674507984289804) (lf 15638241449) (lf 15638241449))) (node (node (lf 1138699) (lf 878288798419763216) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 1144014369366392860) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 14966587452) (lf 1712209) (lf 1712209)) (node (lf 1675405039932162148) (lf 936826793187835918) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 114908697059469) (lf 1116987276527599660) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213631667) (lf 6863008542915004121128) (lf 133603213631667) (lf 133603213631667)) (node (lf 14564368585) (lf 116010422566962) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 107762877497404) (lf 2089087) (lf 2089087))) (node (node (lf 972865490711134344) (lf 6346391609265000529936) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 855786745484361882) (lf 9150539918246993887276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 942147) (lf 8560027915313891016712) (lf 942147) (lf 942147)) (node (lf 3440927) (lf 1062940778772791334) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 9371765728147973521432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503843527) (lf 1071972718918615048) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 1044912086343614476) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740152582149) (lf 1008895936929988632) (lf 24740152582149) (lf 24740152582149)) (node (lf 59926403915789) (lf 14227767324) (lf 59926403915789) (lf 59926403915789)) (node (lf 679955) (lf 1004407181514620964) (lf 679955) (lf 679955)) (node (lf 8523817079) (lf 1062930883168141332) (lf 8523817079) (lf 8523817079))) (node (node (lf 82814444134824463330082835) (lf 13087752250) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638441930791) (lf 109962437656616) (lf 34638441930791) (lf 34638441930791)) (node (lf 614427) (lf 116011227922492) (lf 614427) (lf 614427)) (node (lf 3195139) (lf 765702100364902436) (lf 3195139) (lf 3195139))) (node (node (lf 10478164998020038606860) (lf 7600833256674315042832) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356244511) (lf 113261912113206) (lf 35738356244511) (lf 35738356244511)) (node (lf 8929278100447367282850) (lf 1044909887320358920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 1062942977796014122) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134610055) (lf 3244397) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 8265096191712208519192) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 950340894765252622) (lf 114912455598217) (lf 114912455598217)) (node (lf 1648386740300103782) (lf 1062926485121630220) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 43432789811215) (lf 774708756708950046) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419471) (lf 6715389548831227346974) (lf 16040419471) (lf 16040419471)) (node (lf 9003002017000365523092) (lf 116009617293350) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131065) (lf 93469226270762) (lf 8121131065) (lf 8121131065))) (node (node (lf 14295408773) (lf 16644333688) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 100067101294636) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810525) (lf 1098994321514725456) (lf 1810525) (lf 1810525)) (node (lf 3195149) (lf 1098968476816900132) (lf 3195149) (lf 3195149))) (node (node (lf 88521357598865) (lf 8265006115321614434320) (lf 88521357598865) (lf 88521357598865)) (node (lf 17114341567) (lf 8265096210403906191418) (lf 17114341567) (lf 17114341567)) (node (lf 15906676933) (lf 8707800026287440527368) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 4026990640) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1099005860212703280) (lf 1335429)) (node (lf 1351843) (lf 10200776728) (lf 1351843) (lf 1351843)) (node (lf 35738222010417) (lf 116562057658446) (lf 35738222010417) (lf 35738222010417)) (node (lf 66527500509225) (lf 1062937482385784844) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 10994736873683535806474) (lf 1116985074618007580) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028197556295) (lf 1044951121959649300) (lf 61028197556295) (lf 61028197556295)) (node (lf 15973843176) (lf 738668407435853838) (lf 15973843176) (lf 15973843176))) (node (node (lf 26939175854089) (lf 819749701120606252) (lf 26939175854089) (lf 26939175854089)) (node (lf 1466419) (lf 116558836432926) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 1098994318964588586) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816747) (lf 1044932980823097394) (lf 17114816747) (lf 17114816747))) (node (node (lf 10330573011789929414664) (lf 711647907975233552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064487979) (lf 8265042159511796252716) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976714764496) (lf 87970057486344) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408153) (lf 765703200144965670) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1044942872669356092) (lf 1409392645)) (node (lf 1368103) (lf 7084324427007554584600) (lf 1368103) (lf 1368103)) (node (lf 11953940559313576148996) (lf 950349690455752712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638012073) (lf 765688906493804556) (lf 15638012073) (lf 15638012073))) (node (node (lf 9597722763) (lf 864780748316999696) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 1116994970222805020) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750363153) (lf 130856044986478) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712114419) (lf 87970862727188) (lf 16712114419) (lf 16712114419))) (node (node (lf 88520417976457) (lf 878307492667850806) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443138213) (lf 7822239234749645635624) (lf 16443138213) (lf 16443138213)) (node (lf 16711950553) (lf 1044951123972915250) (lf 16711950553) (lf 16711950553)) (node (lf 1148555360443547838) (lf 130852622024764) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3959660571) (lf 9371657637358869921808) (lf 3959660571) (lf 3959660571)) (node (lf 1126002723126591642) (lf 9372062976718496792620) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925349) (lf 747672308961034248) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 93462246850602) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7231862348606289805445) (lf 3514795) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 9150422813661565763608) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 950352989259120652) (lf 1646665) (lf 1646665)) (node (lf 200118431989860) (lf 801717703512834060) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 9887652990688889487364) (lf 107213926793244) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130303739125901) (lf 1144027563506122780) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728659) (lf 1044951123033391140) (lf 1728659) (lf 1728659)) (node (lf 16712130803) (lf 801730904363253796) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 116559507521576) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810635) (lf 122609505796156) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 7674611236765148987428) (lf 3260675) (lf 3260675))) (node (node (lf 10551960982613777399830) (lf 7084369458605781860368) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 139650191573046) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047258149) (lf 74770817679368) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 936842186350624810) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7305658333200028598407) (lf 3162479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128457) (lf 756691601501437980) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 950352989393338382) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718443) (lf 8560172032700990390284) (lf 17114718443) (lf 17114718443))) (node (node (lf 9961593097067841052678) (lf 878304192522305566) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 16040583311) (lf 8264916051025648255006) (lf 16040583311) (lf 16040583311)) (node (lf 581655) (lf 1044951123167608870) (lf 581655) (lf 581655)) (node (lf 136905775554793) (lf 1062942981286101034) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 2080579607) (lf 1008922877850550356) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558553) (lf 9150404810258172526636) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305045) (lf 6272523563778688778248) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 1098968476816965668) (lf 3162383) (lf 3162383))) (node (node (lf 123705863954577) (lf 8265042144118633463824) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200551866551) (lf 9371954898024021098554) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369543845) (lf 639588116121894924) (lf 15369543845) (lf 15369543845)) (node (lf 3211577) (lf 127550328602672) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 104457765879864) (lf 1597575)) (node (lf 1351717) (lf 7084261376612771282968) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 136353669906516) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13282196222757233557544) (lf 738667308729532428) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 110512261177481) (lf 3506559) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611234443) (lf 11543085084) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929432590) (lf 122606553661476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15839592656) (lf 765690005200125966) (lf 15839592656) (lf 15839592656))) (node (node (lf 44531361882121) (lf 900814494413422636) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 8265096195010743402526) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5973385241) (lf 14160461872) (lf 5973385241) (lf 5973385241)) (node (lf 16846332141) (lf 104464342564920) (lf 16846332141) (lf 16846332141))) (node (node (lf 88520954929289) (lf 837748699420655632) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550600218) (lf 116559775957036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976446263456) (lf 1044923083607834632) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522841) (lf 1044926379994775590) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 1062963868517138492) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 7822194189957278826520) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954873085387358340) (lf 116007603929096) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742763) (lf 8707628891700623392780) (lf 7315742763) (lf 7315742763))) (node (node (lf 10403045515) (lf 1008913528579162128) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350181) (lf 1008911876090232860) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206735) (lf 1004396186398179364) (lf 15101206735) (lf 15101206735)) (node (lf 16712114389) (lf 738671706776043540) (lf 16712114389) (lf 16712114389))) (node (node (lf 720655664502898824) (lf 1008906383028650038) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16376021156) (lf 8264979106917989695528) (lf 16376021156) (lf 16376021156)) (node (lf 16711884953) (lf 116011227922488) (lf 16711884953) (lf 16711884953)) (node (lf 8523817057) (lf 1071984265401319528) (lf 8523817057) (lf 8523817057))) (node (node (lf 12550660251) (lf 92368640737296) (lf 12550660251) (lf 12550660251)) (node (lf 33539064438813) (lf 8264979114614571089974) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 765686707470549000) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 1044928579018031146) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 57727649128487) (lf 7822284261949826400280) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 116007872430092) (lf 57729259970569) (lf 57729259970569)) (node (lf 200118431940652) (lf 936825693676175372) (lf 200118431940652) (lf 200118431940652))) (node (node (lf 95117487743109) (lf 107215269134364) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 1144050653250650140) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632852) (lf 1071972720797663268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783987) (lf 1062939682751217700) (lf 17114783987) (lf 17114783987))) (node (node (lf 46731190509573) (lf 1144021520621748288) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322675) (lf 8265069178910537269288) (lf 135802505322675) (lf 135802505322675)) (node (lf 1826971) (lf 130856044576828) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 801730896981262372) (lf 3350935) (lf 3350935))) (node (node (lf 88521357582479) (lf 9371765723749927010320) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216672799) (lf 105565599039546) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852564549) (lf 882780298319200264) (lf 7852564549) (lf 7852564549)) (node (lf 3244337) (lf 1098971775351881770) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852274697) (lf 3178869) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447402149) (lf 900806791724777500) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 950363984509779982) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911055) (lf 8707908114877520871436) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671497359) (lf 1008895937332641822) (lf 10671497359) (lf 10671497359)) (node (lf 130854635782286) (lf 7084369466302363254814) (lf 130854635782286) (lf 130854635782286)) (node (lf 1777863) (lf 116009885630506) (lf 1777863) (lf 1777863)) (node (lf 1121531563521933528) (lf 10737909808) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671562903) (lf 1144037459110920227) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136281) (lf 8264979109117012951084) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 7674476113383164837896) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 1044925280483246116) (lf 3375377) (lf 3375377))) (node (node (lf 123708011454617) (lf 123154966773776) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819292319) (lf 9150485886046581620800) (lf 12819292319) (lf 12819292319)) (node (lf 7449927751) (lf 666609713886167052) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 107756703416368) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 134148203708464) (lf 90119)) (node (lf 1008911880453079184) (lf 9372062961325334003728) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 765699906978791436) (lf 15638257863) (lf 15638257863))) (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 819747494782369820) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214667) (lf 116008409235476) (lf 5302214667) (lf 5302214667)) (node (lf 17114718443) (lf 87970460073998) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671480967) (lf 864783498371137576) (lf 10671480967) (lf 10671480967)) (node (lf 35737416572945) (lf 7084387480700872769566) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728663) (lf 122606955495466) (lf 1728663) (lf 1728663)) (node (lf 8523833403) (lf 129753110380592) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671546503) (lf 684626310076760080) (lf 10671546503) (lf 10671546503)) (node (lf 11511056563710617518104) (lf 7600923344060025405484) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2089183) (lf 7674485120582419595272) (lf 2089183) (lf 2089183)) (node (lf 3178773) (lf 8560172045895129923620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3457353) (lf 130849266171960) (lf 1597587)) (node (lf 10773348923200854310916) (lf 6862945483724127797272) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953567392) (lf 9150593983432754987092) (lf 12953567392) (lf 12953567392)) (node (lf 136904835915945) (lf 9002749775282748817420) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7379454317793297612932) (lf 878285499884830736) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 954863182198259740) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 14966587440) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577880243) (lf 855761998687174670) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750792) (lf 954870334929666092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16308986035) (lf 6862963506918730334248) (lf 16308986035) (lf 16308986035)) (node (lf 5973286937) (lf 127558314950704) (lf 5973286937) (lf 5973286937)) (node (lf 16779149532) (lf 130852622024760) (lf 16779149532) (lf 16779149532))) (node (node (lf 7969714099905612644488) (lf 1116971880478375952) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001528610987) (lf 9150512896649229615148) (lf 138001528610987) (lf 138001528610987)) (node (lf 876647) (lf 738665109706276872) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 882796790993616934) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3359067) (lf 1099008059235991612) (lf 13221568645)) (node (lf 12282290311) (lf 100065759117336) (lf 12282290311) (lf 12282290311)) (node (lf 13893181639) (lf 116007604027400) (lf 13893181639) (lf 13893181639)) (node (lf 16846266603) (lf 76969840869388) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 10939990040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 1117002666804314140) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101206673) (lf 116009483075620) (lf 15101206673) (lf 15101206673)) (node (lf 2007269) (lf 81367887380500) (lf 2007269) (lf 2007269))) (node (node (lf 1204243) (lf 1144021519950659638) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 8265006128515753967656) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 129756532932664) (lf 680011) (lf 680011)) (node (lf 211114286383168) (lf 747687702123823140) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 10478020865789331144716) (lf 6862963493724590800912) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1423172670715166748) (lf 9371810780636921724982) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 1925283) (lf 74770817613832) (lf 1925283) (lf 1925283)) (node (lf 3260711) (lf 93462515351594) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 123155503644696) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455614601) (lf 1004407179904008204) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941677) (lf 882782497342455820) (lf 1941677) (lf 1941677))) (node (node (lf 94567463469188) (lf 123158389325852) (lf 94567463469188) (lf 94567463469188)) (node (lf 16040419495) (lf 8264898036627138740254) (lf 16040419495) (lf 16040419495)) (node (lf 8117540287063797563540) (lf 950357389050527782) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9372063017957968363702) (lf 93469226172458) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14295408787) (lf 14228414548) (lf 14295408787) (lf 14295408787)) (node (lf 855784546461073558) (lf 6863008545114027376684) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1663131) (lf 1098994320306765886) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 1044925280483147812) (lf 3293449) (lf 3293449))) (node (node (lf 8191210140627843104910) (lf 9371783738148436525072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691372703) (lf 123157785346106) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638241477) (lf 7674701293364533772296) (lf 15638241477) (lf 15638241477)) (node (lf 3227955) (lf 8707908131370195288106) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1044949469739221040) (lf 1106053)) (node (lf 319523) (lf 837753097467166744) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 139651399532616) (lf 35738356228145) (lf 35738356228145)) (node (lf 15503777959) (lf 87970325954572) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 1400875) (lf 11274616860) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 950363984912433172) (lf 1695823) (lf 1695823)) (node (lf 16040960209) (lf 936836692953399310) (lf 16040960209) (lf 16040960209))) (node (node (lf 9346855575561) (lf 1008913530189774888) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369129474381414416) (lf 9371783745845017919518) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 2023623) (lf 1044951123436044330) (lf 2023623) (lf 2023623)) (node (lf 2056427) (lf 97867272781874) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 8264825971336519286800) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 9371810775139363586092) (lf 1531963) (lf 1531963)) (node (lf 123709890961569) (lf 765699906710355976) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293461) (lf 8707908128071660404772) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 1062953972912341052) (lf 1409359877)) (node (lf 11611185285) (lf 8264898033328603856920) (lf 11611185285) (lf 11611185285)) (node (lf 1630403) (lf 950337595827666952) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 765688905688498188) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1006739467) (lf 774708755769425936) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416811) (lf 900822184887795740) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412361) (lf 104464342736958) (lf 53331750412361) (lf 53331750412361)) (node (lf 1675403390463279188) (lf 1044913185855340558) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 88520417992841) (lf 1116999921515298860) (lf 88520417992841) (lf 88520417992841)) (node (lf 133602945163411) (lf 7084369471799921393704) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711885013) (lf 116010422599730) (lf 16711885013) (lf 16711885013)) (node (lf 8523735103) (lf 114359947362364) (lf 8523735103) (lf 8523735103))) (node (node (lf 972865490711117960) (lf 7084261372214724771856) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1126004372998078634) (lf 9371900847131911159852) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942115) (lf 8707601867903835865096) (lf 942115) (lf 942115)) (node (lf 3473695) (lf 1071947978161750054) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 1384489) (lf 7084387477402337886232) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 122606285062156) (lf 13893165191) (lf 13893165191)) (node (lf 16846250155) (lf 1062926485121531916) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 1008913529116033048) (lf 24740957921293) (lf 24740957921293)) (node (lf 59927477723149) (lf 15033171996) (lf 59927477723149) (lf 59927477723149)) (node (lf 1745107) (lf 950367284521107492) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 747687708834709540) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1008908582051905594) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 7822320299542938452008) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 122608297689148) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3219847) (lf 765702100633337892) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020038557708) (lf 8264916043329066860560) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 69823350956091) (lf 116560447045686) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315726437) (lf 1062924286098276360) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 1098971775351849002) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 9150539907251877609496) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 122606285078542) (lf 128106595131529) (lf 128106595131529)) (node (lf 1648378493627318350) (lf 1071933684510588940) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 9961376916589078724614) (lf 878296495940796446) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819161231) (lf 7084324430306089467934) (lf 12819161231) (lf 12819161231)) (node (lf 729159) (lf 122606687060006) (lf 729159) (lf 729159)) (node (lf 66528306077753) (lf 855777398426681386) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 954846693886673028) (lf 16644595832) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220062870) (lf 7600878308063751618604) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510321749) (lf 5239505895649074839560) (lf 6510321749) (lf 6510321749)) (node (lf 3244301) (lf 90163980468260) (lf 3244301) (lf 3244301))) (node (node (lf 106113677910169) (lf 9150449830861283524624) (lf 106113677910169) (lf 106113677910169)) (node (lf 140200686117023) (lf 9150539925943575281722) (lf 140200686117023) (lf 140200686117023)) (node (lf 15906676901) (lf 8781587002582412951560) (lf 15906676901) (lf 15906676901)) (node (lf 3424567) (lf 104457765847088) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1099008059235991600) (lf 1597573)) (node (lf 1368227) (lf 954846689523630104) (lf 1368227) (lf 1368227)) (node (lf 4362575929) (lf 136353267253326) (lf 4362575929) (lf 4362575929)) (node (lf 13282196222757368004648) (lf 6272631652368769122316) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 90068884532266470469812234) (lf 1144006672784883740) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465414) (lf 1062965520469164052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857723298000) (lf 738668408241160206) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 44531361898505) (lf 878301994438541356) (lf 44531361898505) (lf 44531361898505)) (node (lf 11289668611578869858322) (lf 123155906297886) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6510288981) (lf 116010422517808) (lf 6510288981) (lf 6510288981)) (node (lf 17114816699) (lf 1062947379332612146) (lf 17114816699) (lf 17114816699))) (node (node (lf 10330573028832560988180) (lf 756683904920027152) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 34638576115755) (lf 9150485875051465343020) (lf 34638576115755) (lf 34638576115755)) (node (lf 8302034753247350751392) (lf 87970057519112) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3424537) (lf 91263223595046) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3375445) (lf 1062957271447273532) (lf 2483134469)) (node (lf 10846928731713944436742) (lf 7379472332187444281368) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 97926681115941660810297348) (lf 1004392885984198664) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9150634525732254580904) (lf 7231889365801174908940) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403029131) (lf 878307490117713936) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 1144016568389681180) (lf 33538124898317) (lf 33538124898317)) (node (lf 1513262256791027728) (lf 950350791846445092) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16443662549) (lf 87970862792724) (lf 16443662549) (lf 16443662549))) (node (node (lf 114908697043081) (lf 900827140072210486) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443138197) (lf 8264961092519480180776) (lf 16443138197) (lf 16443138197)) (node (lf 15101272217) (lf 1071972721737187378) (lf 15101272217) (lf 15101272217)) (node (lf 1148555359906676926) (lf 1044939577892864062) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3959676955) (lf 6715371526736136437776) (lf 3959676955) (lf 3959676955)) (node (lf 9224227823600260169882) (lf 7084387493895012302902) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 7674593206973476683784) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 93462515286058) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3162467) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 9371783742546483036184) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 1004396184787566604) (lf 44535120453701) (lf 44535120453701)) (node (lf 1639370194860933164) (lf 76969840934924) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9887652997286160605194) (lf 100066497314844) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130303739076749) (lf 1008922871206674460) (lf 130303739076749) (lf 130303739076749)) (node (lf 1744981) (lf 1044957720103157796) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 90170691354660) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 123156577386536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056413) (lf 127557509644348) (lf 2056413) (lf 2056413)) (node (lf 3285391) (lf 8560054952304818077732) (lf 3285391) (lf 3285391))) (node (node (lf 10551960982613777399822) (lf 100065222246416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148511) (lf 8265096208204882935862) (lf 34638576148511) (lf 34638576148511)) (node (lf 7852630117) (lf 936823494652919816) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 1044928579018129450) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 57728185999369) (lf 819741997224149020) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906121) (lf 950357387439915022) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943823) (lf 8707745985290935238668) (lf 16040943823) (lf 16040943823))) (node (node (lf 87420906365067) (lf 878307491057238046) (lf 87420906365067) (lf 87420906365067)) (node (lf 104465014505614) (lf 9150359766565317345310) (lf 104465014505614) (lf 104465014505614)) (node (lf 103367511432038938879508502) (lf 1062965521677123622) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1121531563521933528) (lf 1071950180540858410) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3691192343) (lf 1144030866671910996) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 9371765739143089799212) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843421) (lf 630578717843881992) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 855774093315112996) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454623) (lf 9371846788543219826704) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 9372062984415078187066) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 639588116927201292) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 129749620293680) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 107756703416376) (lf 1204363)) (node (lf 10773096719422698307588) (lf 86871619387416) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12953567392) (lf 139652204838996) (lf 12953567392) (lf 12953567392)) (node (lf 16712016103) (lf 7231862344203410636812) (lf 16712016103) (lf 16712016103))) (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 15772000427) (lf 1008900880973791260) (lf 15772000427) (lf 15772000427)) (node (lf 114912858300559) (lf 116009618112550) (lf 114912858300559) (lf 114912858300559)) (node (lf 1990771) (lf 765690006005432334) (lf 1990771) (lf 1990771))) (node (node (lf 44533509398541) (lf 900827139401121836) (lf 44533509398541) (lf 44533509398541)) (node (lf 12550856883) (lf 9150539910550412492830) (lf 12550856883) (lf 12550856883)) (node (lf 6510288969) (lf 14965768240) (lf 6510288969) (lf 6510288969)) (node (lf 16443613405) (lf 107762877497400) (lf 16443613405) (lf 16443613405))) (node (node (lf 88520954912905) (lf 864770297587531792) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124557991190806554) (lf 123156845821996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843877) (lf 6125057697579801018376) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 801731997163995174) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 1071971067906097212) (lf 4630814725)) (node (lf 12282306727) (lf 8264916047727113371672) (lf 12282306727) (lf 12282306727)) (node (lf 1026930679425286276) (lf 122604673695752) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960523) (lf 8781415867995595816972) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 1144021517400522768) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 1116998268757737500) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448465) (lf 116009482977316) (lf 14027448465) (lf 14027448465)) (node (lf 2040053) (lf 747678906030800916) (lf 2040053) (lf 2040053))) (node (node (lf 936828446616682632) (lf 1008913531129298998) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16376021140) (lf 9371783751342576058408) (lf 16376021140) (lf 16376021140)) (node (lf 9150593986187708924056) (lf 116011630624824) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8523817025) (lf 1099005863165591656) (lf 8523817025) (lf 8523817025))) (node (node (lf 12550627475) (lf 8264898028930557345808) (lf 12550627475) (lf 12550627475)) (node (lf 35738221912093) (lf 9150422830154240180278) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990887) (lf 7231889363602151653384) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 1062942977795948586) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174537) (lf 8265006119719660945432) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 76971384471564) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941739) (lf 1044912086343680012) (lf 1941739) (lf 1941739))) (node (node (lf 774698310208405636) (lf 109962102112284) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 129753983303820) (lf 6715371534432717832222) (lf 129753983303820) (lf 129753983303820)) (node (lf 134704738771141) (lf 1098994318561935396) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 91270202916902) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 13423370312) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 8265096200508301541416) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728715) (lf 134154579509308) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 90163711967268) (lf 3547567) (lf 3547567))) (node (node (lf 105014166282383) (lf 7084387473004291375120) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691405495) (lf 8265006138411358617658) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852564517) (lf 936823494652952584) (lf 7852564517) (lf 7852564517)) (node (lf 3309873) (lf 8707718980185845383210) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40134926016521) (lf 3195253) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402121) (lf 10603446300) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 1071972719321268238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1958119) (lf 9003056020057410568204) (lf 1958119) (lf 1958119))) (node (node (lf 113810124972175) (lf 1008913529518686238) (lf 113810124972175) (lf 113810124972175)) (node (lf 130854635749518) (lf 100066161770526) (lf 130854635749518) (lf 130854635749518)) (node (lf 2023641) (lf 122606955397162) (lf 2023641) (lf 2023641)) (node (lf 136905708339416) (lf 104464342564912) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10268893319) (lf 1144037461594194016) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 9150422824656682041388) (lf 35737953443865) (lf 35737953443865)) (node (lf 1040479) (lf 8707493781512778776584) (lf 1040479) (lf 1040479)) (node (lf 3408145) (lf 1062939679261163556) (lf 3408145) (lf 3408145))) (node (node (lf 123708011454609) (lf 136349106503696) (lf 123708011454609) (lf 123708011454609)) (node (lf 17114325175) (lf 113262583201856) (lf 17114325175) (lf 17114325175)) (node (lf 7449927719) (lf 666609714691473420) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 114354578489392) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 936856480001851440) (lf 155655)) (node (lf 8265006124671624741008) (lf 756688302966538264) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356260921) (lf 116561655005256) (lf 35738356260921) (lf 35738356260921)) (node (lf 15638257831) (lf 87970325856268) (lf 15638257831) (lf 15638257831))) (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 837761893560287260) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772278987) (lf 950357387842568212) (lf 15772278987) (lf 15772278987)) (node (lf 17114718439) (lf 801728704132038670) (lf 17114718439) (lf 17114718439))) (node (node (lf 13892837519) (lf 878307491728326696) (lf 13892837519) (lf 13892837519)) (node (lf 11215908654132547092496) (lf 102265185058846) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1827015) (lf 950363986388828202) (lf 1827015) (lf 1827015)) (node (lf 8255332411) (lf 130852622024752) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282224791) (lf 6198790635077291409424) (lf 12282224791) (lf 12282224791)) (node (lf 11511308769138242404392) (lf 7822284272944942678060) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1826975) (lf 7674512142180183867400) (lf 1826975) (lf 1826975)) (node (lf 3195157) (lf 8707745998485074772004) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3539273) (lf 134148203708472) (lf 7158066364012550996100)) (node (lf 11611218085) (lf 7084306412609045069848) (lf 11611218085) (lf 11611218085)) (node (lf 1581216) (lf 9371954912317672259668) (lf 1581216) (lf 1581216)) (node (lf 16712016101) (lf 6272640659568023879692) (lf 16712016101) (lf 16712016101))) (node (node (lf 7379454317793767399558) (lf 89619861569552) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941055131685) (lf 1008906378532012060) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125265038) (lf 14161281080) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 855761998687207438) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 79724190736521) (lf 1008900885470511148) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308920467) (lf 7084324435803647606824) (lf 16308920467) (lf 16308920467)) (node (lf 8120901657) (lf 129756532932656) (lf 8120901657) (lf 8120901657)) (node (lf 137455329968348) (lf 134151156957240) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 972865490711134356) (lf 1143993478645252112) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 102816351084699) (lf 9371873825534146887724) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 7231862342004387381256) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 936839987327369254) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 8264961083723387158552) (lf 15503646887) (lf 15503646887)) (node (lf 15503794375) (lf 950363984107126792) (lf 15503794375) (lf 15503794375)) (node (lf 15906726091) (lf 882782497342357516) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 1144024264971190300) (lf 33538124849165) (lf 33538124849165)) (node (lf 1008921229322158224) (lf 122606552842276) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007253) (lf 1062930883168043028) (lf 2007253) (lf 2007253))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930803) (lf 9150449844055423057960) (lf 34638441930803) (lf 34638441930803)) (node (lf 679963) (lf 130856044576824) (lf 679963) (lf 679963)) (node (lf 3162371) (lf 8560036937906308562980) (lf 3162371) (lf 3162371))) (node (node (lf 10478164980977407000588) (lf 7379472327789397770256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 882780298319101960) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 936842186350592042) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 136349643374616) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 1044951121422778380) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676909) (lf 936825693676208140) (lf 15906676909) (lf 15906676909))) (node (node (lf 94567664820356) (lf 136352529055772) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819193999) (lf 9150341752166807830558) (lf 12819193999) (lf 12819193999)) (node (lf 9003002018649834406036) (lf 116009617260582) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2039929) (lf 801734202898137130) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 14228676692) (lf 10268876933) (lf 10268876933)) (node (lf 1107989974220161190) (lf 7084369473998944649260) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056347) (lf 1044951125986181200) (lf 2056347) (lf 2056347)) (node (lf 3326217) (lf 1062939679261065252) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627843072142) (lf 7379562399781945344016) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200686117047) (lf 136351925076026) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241445) (lf 7674728314962298044424) (lf 15638241445) (lf 15638241445)) (node (lf 3277107) (lf 9003074050948594499626) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1062963868517138480) (lf 1138821)) (node (lf 352291) (lf 864774695634042904) (lf 352291) (lf 352291)) (node (lf 4362592313) (lf 8265096218100487585864) (lf 4362592313) (lf 4362592313)) (node (lf 9076870068535266164902) (lf 936836692819181580) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432581) (lf 3506553) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994520700901422022666) (lf 954855485616750620) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 44535523106831) (lf 950367283447365652) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040927441) (lf 1044923084010487822) (lf 16040927441) (lf 16040927441))) (node (node (lf 26939175854093) (lf 1116985077504344104) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369129474381381648) (lf 105563719991326) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1630359) (lf 1062965521945559082) (lf 1630359) (lf 1630359)) (node (lf 2056379) (lf 855781796473192498) (lf 2056379) (lf 2056379))) (node (node (lf 31337759285257) (lf 9150269686876188377104) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399027) (lf 109962706092076) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709890896033) (lf 87970057420808) (lf 123709890896033) (lf 123709890896033)) (node (lf 3326229) (lf 9003056033251550101540) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 1071961172301299772) (lf 2483101701)) (node (lf 15369347237) (lf 9150341748868272947224) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 950340894362599432) (lf 1663171) (lf 1663171)) (node (lf 16712016073) (lf 6567806579146423091212) (lf 16712016073) (lf 16712016073))) (node (node (lf 2885787659) (lf 878296495001272336) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898341) (lf 12482723868) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523123217) (lf 127557510103144) (lf 44535523123217) (lf 44535523123217)) (node (lf 1675405039932047444) (lf 1062927584633257998) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 114908697059465) (lf 1144008874291871788) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929061901273685835922) (lf 7379517376979811090472) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564368537) (lf 950363986925699122) (lf 14564368537) (lf 14564368537)) (node (lf 115457101795695841518534718) (lf 127554087092284) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269787) (lf 86871082516496) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 9150593961442522431532) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 747672308155727880) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1098969576328626214) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663461) (lf 7379535382582227583000) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503777927) (lf 950349690724188172) (lf 15503777927) (lf 15503777927)) (node (lf 15772246187) (lf 1071933684510490636) (lf 15772246187) (lf 15772246187))) (node (node (lf 80999653353768227677749252) (lf 1144021517937393688) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 16643981340) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728707) (lf 950373881590972452) (lf 1728707) (lf 1728707)) (node (lf 8523800679) (lf 765702107344224292) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 1008913531397734458) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 8265042157312772997160) (lf 34638307680295) (lf 34638307680295)) (node (lf 1827037) (lf 116011630624828) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 7010528450110397169700) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 9150359758868735950864) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 123157516910646) (lf 35738356211743) (lf 35738356211743)) (node (lf 7852597349) (lf 801715504489578504) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 855777391849996330) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061833) (lf 9150593950447406153752) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668971721) (lf 950349690858405902) (lf 128107668971721) (lf 128107668971721)) (node (lf 1648386740300103758) (lf 1098955282677465100) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 9961593089371192508422) (lf 819744752982736926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583335) (lf 7379472335485979164702) (lf 16040583335) (lf 16040583335)) (node (lf 729111) (lf 950363986120392742) (lf 729111) (lf 729111)) (node (lf 8121032761) (lf 936842191719497770) (lf 8121032761) (lf 8121032761))) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7822239236948668891180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 720652915320127496) (lf 6510321693) (lf 6510321693)) (node (lf 3293453) (lf 1044925280483213348) (lf 3293453) (lf 3293453))) (node (node (lf 123705863954585) (lf 9371810759746200797200) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325111) (lf 9371900854828492554298) (lf 12819325111) (lf 12819325111)) (node (lf 16443547845) (lf 9002947931467330224136) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 107756703383600) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1062947375842558002) (lf 1138823)) (node (lf 1400995) (lf 1008889885857382424) (lf 1400995) (lf 1400995)) (node (lf 4362575921) (lf 139651802185806) (lf 4362575921) (lf 4362575921)) (node (lf 13282128667113555558440) (lf 738667307924226060) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994736881380117200906) (lf 819749693805658140) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100948774286038799349235726) (lf 1071972719723921428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15973843152) (lf 747675607495917582) (lf 15973843152) (lf 15973843152))) (node (node (lf 44533509398543) (lf 864785697394393132) (lf 44533509398543) (lf 44533509398543)) (node (lf 11289920815357227327522) (lf 136350046027806) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5973385289) (lf 14160429104) (lf 5973385289) (lf 5973385289)) (node (lf 16846315707) (lf 1071954578587369522) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330573028832560988168) (lf 774698303697944592) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 32439015923739) (lf 9371846803936382615596) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714764448) (lf 855771899257929736) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473689) (lf 91263492030502) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3391829) (lf 1071964470836232252) (lf 4630618117)) (node (lf 10847144912192706764834) (lf 94568200896536) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 11953940565910645915652) (lf 950350789967396872) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 7674611223571009454092) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 13087408144) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 12885426204) (lf 59927477723179) (lf 59927477723179)) (node (lf 123709085573321) (lf 1004393987374891044) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007283) (lf 1044923084413141012) (lf 2007283) (lf 2007283))) (node (node (lf 114909770817677) (lf 13087719478) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443023509) (lf 9150404808059149271080) (lf 16443023509) (lf 16443023509)) (node (lf 16711885001) (lf 14160461880) (lf 16711885001) (lf 16711885001)) (node (lf 1148553160883421374) (lf 1044942876427747396) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10671579283) (lf 6862945479326081286160) (lf 10671579283) (lf 10671579283)) (node (lf 35738222026797) (lf 7379535399074901999670) (lf 35738222026797) (lf 35738222026797)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 882798990016774186) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061863) (lf 7379562404179991855128) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729796874309) (lf 116007872364556) (lf 57729796874309) (lf 57729796874309)) (node (lf 1639370194860933164) (lf 855760899175546892) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9887652997286160605188) (lf 107214597963804) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 95119165653132) (lf 1117015860944044060) (lf 95119165653132) (lf 95119165653132)) (node (lf 64327135043605) (lf 1062965521542905892) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 90170691387428) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509587) (lf 1008913531800387648) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730988573316399126) (lf 136350717116456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810587) (lf 129756532932668) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 8707628904894762926116) (lf 3293443) (lf 3293443))) (node (node (lf 10551960982613777367054) (lf 8264961079325340647440) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705591) (lf 9150593966940080570422) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315693637) (lf 1044909887320424456) (lf 7315693637) (lf 7315693637)) (node (lf 3178801) (lf 1062942977796046890) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13745036271623) (lf 3342703) (lf 13745036271623) (lf 13745036271623)) (node (lf 89464347826477860678565896) (lf 837756396002066460) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443769540) (lf 116008006647822) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958123) (lf 8560226075896518934540) (lf 1958123) (lf 1958123))) (node (node (lf 9731956875) (lf 13087522846) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782310) (lf 9371720695450234617886) (lf 130854635782310) (lf 130854635782310)) (node (lf 1777875) (lf 1071972720931880998) (lf 1777875) (lf 1777875)) (node (lf 136905708437736) (lf 97867272699952) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3691241495) (lf 1117015863829921888) (lf 3691241495) (lf 3691241495)) (node (lf 31339772715033) (lf 7379535393577343860780) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810645) (lf 630578718380752904) (lf 1810645) (lf 1810645)) (node (lf 3293455) (lf 882795691481989156) (lf 3293455) (lf 3293455))) (node (node (lf 106113677861009) (lf 113259361976336) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325179) (lf 109964048269376) (lf 17114325179) (lf 17114325179)) (node (lf 7449944167) (lf 7674485122781442850828) (lf 7449944167) (lf 7449944167)) (node (lf 3309881) (lf 134148203675696) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335435) (lf 3375433) (lf 114354578489400) (lf 1335435)) (node (lf 10773348923201055662114) (lf 9150296712871999160344) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1581246) (lf 136354475212896) (lf 1581246) (lf 1581246)) (node (lf 15638257865) (lf 7674584201973245181964) (lf 15638257865) (lf 15638257865))) (node (node (lf 6198790635083801870468) (lf 3211649) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12550758539) (lf 1116987273641295900) (lf 12550758539) (lf 12550758539)) (node (lf 131405666967695) (lf 116009886548010) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679219) (lf 78069352497166) (lf 7852679219) (lf 7852679219))) (node (node (lf 44533509398537) (lf 11544059948) (lf 44533509398537) (lf 44533509398537)) (node (lf 12282388627) (lf 9371900839435329765406) (lf 12282388627) (lf 12282388627)) (node (lf 8120967257) (lf 122608297689136) (lf 8120967257) (lf 8120967257)) (node (lf 137455329968348) (lf 114359947362360) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 119307817394325) (lf 900799095143366672) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276715) (lf 136350985551916) (lf 105015911276715) (lf 105015911276715)) (node (lf 876645) (lf 6272631650169745866760) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 91263492096038) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 1062977062656868412) (lf 9463472261)) (node (lf 11342766215) (lf 9150359763266782461976) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 950357387037261832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960491) (lf 9002776796880513089548) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 878288798956634136) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 1144019866924613660) (lf 59926672416805) (lf 59926672416805)) (node (lf 15101206729) (lf 122606552743972) (lf 15101206729) (lf 15101206729)) (node (lf 16712114405) (lf 765693303735009300) (lf 16712114405) (lf 16712114405))) (node (node (lf 936836693155233932) (lf 1116992774085738550) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134152365310100) (lf 7379562412976084877352) (lf 134152365310100) (lf 134152365310100)) (node (lf 761939) (lf 116012436029496) (lf 761939) (lf 761939)) (node (lf 8523620417) (lf 6272640672762163413028) (lf 8523620417) (lf 8523620417))) (node (node (lf 12550627467) (lf 9150341744470226436112) (lf 12550627467) (lf 12550627467)) (node (lf 11658630518499585654812) (lf 9371783759039157452854) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1892547) (lf 7674611221371986198536) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 1071950177184907306) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (node (lf 57728185999399) (lf 9150449835259330035736) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 116007872462860) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726061) (lf 1062926485121597452) (lf 15906726061) (lf 15906726061))) (node (node (lf 79174300680324) (lf 1597468) (lf 79174300680324) (lf 79174300680324)) (node (lf 129753983254668) (lf 7084306415907579953182) (lf 129753983254668) (lf 129753983254668)) (node (lf 134705007206597) (lf 950352991003951142) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783975) (lf 91270202982438) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981044251920580612) (lf 1008916280780783688) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 135801968418983) (lf 9150593959243499175976) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 1044951124778221630) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 90163980402724) (lf 3178761) (lf 3178761))) (node (node (lf 105014032031887) (lf 102264245534736) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 9150449853951027707962) (lf 12953575611) (lf 12953575611)) (node (lf 6778560549) (lf 1044909887320457224) (lf 6778560549) (lf 6778560549)) (node (lf 3326257) (lf 7674728333653995716650) (lf 3326257) (lf 3326257)))) (node (node (node (lf 40134926082057) (lf 3228021) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 1008893184392282140) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 950349691261059092) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 17114718415) (lf 9003074034455920082956) (lf 17114718415) (lf 17114718415))) (node (node (lf 13892722831) (lf 1144003926154002462) (lf 13892722831) (lf 13892722831)) (node (lf 35737416605737) (lf 8264961087021922041886) (lf 35737416605737) (lf 35737416605737)) (node (lf 1777815) (lf 950357389318963242) (lf 1777815) (lf 1777815)) (node (lf 136905574121688) (lf 107762877497392) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12282175639) (lf 1144037459110920259) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023593) (lf 9371783753541599313964) (lf 66524816023593) (lf 66524816023593)) (node (lf 778271) (lf 720654014831771656) (lf 778271) (lf 778271)) (node (lf 3440913) (lf 1071946878650122276) (lf 3440913) (lf 3440913))) (node (node (lf 864779649745617040) (lf 139647641436176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200551833759) (lf 116561118134336) (lf 140200551833759) (lf 140200551833759)) (node (lf 6912794663) (lf 8707529812508821061644) (lf 6912794663) (lf 6912794663)) (node (lf 3178813) (lf 127550328635440) (lf 3178813) (lf 3178813)))))))
set_option maxRecDepth 524288 in
private def p31439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42da878c6ad0156432c6da8dbf041e21b42d1824d051e0a4c85785a50c7e379484090ef9bda43b61798d848d5b423c6e880ab001e432c6df820f10da1efc3e087490e9a21ec3e682930b3e16a431d8deb0bda0cc41998d870d5a37ba847c0ab219636fc107886d211e1f043a687cd051e0e4c6ee508f8156426c865908ea137432c6da8dbf041e21b42d1824d0b4a169c14987cd0f9e1d343a88dd50f821f941a4909b0469423e6da8dbf041e168c126908f046d43ae3e787c3210143a6198908f1ba11d1e3a3800aa19737246ea90cb21cf104c6ee50cba1ce3794865820d21ce37946ea886d0b4609346e482e71b0a42ec86c50e58e924392873d0e70e921efc6ea85a3049a435c6da827b05ca1a62873c86d0b4609346e490e58fae0c22871c10f060d43860de83aea1bf08341a48316a1bb089c2d150d9a1ae016c6f290d90471436e3df88910fae0c1a3a5c74b00150d3e106823704720d3c02d8de505ce361286cc5fd05d237b2436c2a51bba37241548dbf058221b46bd50d7841a0d2c11b82350bfa016c6f682eb1b09435602480e4a1970b846da50c9910a21aa862d0b9061d10de21485db09ae10da592c52b09cd168e6e482130b460a945928231009235ec1608ddc964b168c1528dc90bda37ac16282ad1af636fc436c049016e03923f0c8910fc120062048391077d1d763ae879a8b47168c6ea4755a1961f82390c7210aaa1ca22d1cddd100237bc6e48413218a35ec3aa8b250b3e168c2ed8de721220b446df80af05261f2c3a487ff216e361c198886ca16f35ec6ee81c307892c963aa85ed218a35ec6e48ddd082620046f7886d216e2c9416883311b7e361c10780af03860f143ff88030e921d443e5887f052616a4356d0c90d5942de8628d7b1b92377420988011bde01440268de71b0e070c26b83c510061d4443f86eb0d5d21b64008dd110da2c94026833c90db08443aa8dc91bba104c16890b71b7d1d566e48ddd082620046f78deb0baa43146bd886d1ba20cc46c381c3078a1d54402486d900237bc6f585d50d3e21b4435875110fe434a436c8011bde37ac2ea865a8eab1d54436865aa1a71bac35550d1902e1d44435865aa19f2064440c875110143166e48ddd0826012459282cf1b7e083c8628d870662374485bc393216e433685383c0a19722443ff50c580922c944008def045e4314864c4d509ae379c863c42b088143166e48ddd0826012459282d5100237bc6f585d5059e36fc31d820f218a1954433886b0e921d443e5878910fe0a4c357800300120e0c0af50c5900237bc6f585d50c763724861c655061242ae5938868964b084c11885e70bda1a6a400cddd21562c941678d7b2186372419b83331b0e37546e881c30066104c1088147077e1ffc40088030e921d343a887e10fb21e24856830906ee0572861d0ab164a0b3c6bd8dc9066637546e88413071e379417382e11b0a04f46da810f04ae0d244da83e31371420e3b58b2791261f62592d0ab0be237241098231066e0ccc01480491b0e37546e88d7b0386104c5928dc9071e37941739082964b08440a383bf0ffe200c3a487510fc21e24856815d068e0ddc6f28b2507be2c9a855c5f11b92084c6df820f215608c419b83330092361c6ea8dd11bba35ec2098393215142ae6df820f1b92084c8618ddd05ba42ac02490b70f961f3c19b83330e921d446c38dd51ba21f5c3f28413061a42b4184810b068a0d241388db51bd2181c06f8017049542ae8558dbea18736fc6ee90c321570e4c85550c385aa35ec6ee8dbf041e372419b8d87082e42a2860c8670e921f2c14948718eb621c285fc8910f7d1f0e3a887c290b316bc3ad8858a17b18ec14846458c8a191c2b450b7854a42dc6e450bb861242e63df88910fad42de85a82911af618ec16a8deaa16b02bc155828ea1671f04858c8930f9942be1c88ddca15b051c18a50ab866637423f3c7550fcd42a60e180af056a0efc14790a7a1421ffa852d0a10ed1428e21580510be610f23c6c42b00a217cc22047598eb21e32850c8910f95427e44987e2a13b0844003805506320d1412544818422097c1a484812137001c18c509990de1dbe425876ea12f15dc27350958eda424e4428816a123084c02885f30461423e1a48dd4a11b21ac845c8850f6d42262ec80390449421e32780c30545215e3a888570b5d42162fb8614a10735ec6c2813d021e27222cac5730a521652840c20f00b608e283fc8990f4d41f62f5871ea0f713d43d5888d107d288e1bf83750702288a521c3790706290a83cc0590bf208e283bc4f909ee02ec05f8568a0eb16042c887310ac61282412c8791049418612d824f1b550e862c1906086b71a9410c835b065e0e7c1d080c4a0e71c6438b85caa0e306e4013506f88260e12240c5f9047511ee24084fb08f541b629c81a88c37225441b46198c36167430c506b907222343d050698f3e22544275067891212a2143c213042a0a1a832c70f20c70a641d85061888a129a82fc7150e6941766d78dc304be372a82dc197075b1e9c44c8790835b14ec0d541a3835a13fc0d143ab875a159c1d550598c76195282bc5f70c7e19b282ad05515620edc54e505587720ef45bd50538afe06c482646678cc2199c2e550518376078a827c09d08f941361e7904b82ee074a824c0b5017215a2823c20b0441) (ReplayFast.packedGroup 6 0x1b4c2e551438aea4506387872290ff221443f513f8cfe128288cd1190f4d1c4638987110b9544f626887110d4d44ee26684e6a27305dc883480f901e43d40ea51379e36104c77e44e3899a138a89ac1b307720722899c1c9226343bc3c950cb836205cc86581d2a25f0eb40ca512382e6441a224c5850802448a054c4490a25029e053800d015144b6384912b8aea1c8a88fc6d50b0a1ac435c8709223d43f60ac84c921f944a618e83aaa24f1b54892c58522471c243995121863a0eba88fc731223b19cc33c85caa23714ec0d351199132213287dc53b21f5445e0dc80f503c1441628d84c922094456429880ea2271b64888c5370c5e1bf244bc899112d443e08681c6a21b0a842e5510b87e2061c8285109848e0dba1f9c3f31b6944062c09100a20f15fc1e581b503a520e64468838a20b136c0ca8837906e22543c95103906e22543d451018a66436287ec4db107222343d081c8a1f705fc0d350f98d621ae42e550f590a61eba877c8950f3d43662ba8596a1af1e9c44c8808a19b06c482990cb83921e9c44c879c9bdb05ec82845958b0216526f5c5770a5a139a6f2c6d50d82375629686f8844300f41104dd181061efe3df88910ebd1836306860b0a2536d638a8da98dc21cca6c2c5cf0dd21852038c2150c1a01c21a7cdc9078a36a46f5834e8fc7011c07247cb853a172a3dbc88f10a61e621a7cdc9069e37941e28da91baa098c20690fa8ea302dc06e46ff8f6a224c3ec830a88831edc442886b0ca90d3e1a783c50dfe36a21a7c3c51b52082c1a78db505c20bbc1768dc91b7e37b46c282a71bde1f3c44287b708810d3e6ee834f1b7e0f146d482af069e36fc1e28da908821f8c3d98d8511220bcc8658dec869f1d446e883c51b520ba46e48ded0bfa0d3c3df88910f6637ac2204751878a36a41058dd51b92098c87c90f50f6622443df87511b6a1f2c6f290cd1b7e0b9c86c8d84a19b1f2c6f287511b6a43e487a87b3112237541e28da91b92098c86587e321dd1f2e3a88db521f243d43d988910f961efc6ea83c51b523724131820b0696435c11b82351b7e169486650e78a6e1be23a8c7511bca43e487a87b311221f2c1e28da904160b8417782ed21ce36fa87ccdc9078a36a46f5c2bb1bb91d466ea8dc9081a1d441e28da904c6086410590fd1b7e0b8c6c290f91af643fc6f585d9057e0c24878821ea1f337541e28da91b92098c87c50ff8c9202dc16982a2a1fb37546e4840d078a36a413182a721f7200487a50f9857a043c87a90f7860e43c659387b48ea337541e28da91b920e348788de5081a377415d875121e942be1a585fd215d1ffe3ff87cca1eb37541e28da91b92098c22050f1871a0e7c6ea83c51b5237746e48dbf054e104c13190f0a1e71bbc30a40e7818215a2071c0e3001e039a878c751088143b629d81a8a1d31a9428950cb8c7e432a873cded1b0a37be31f90dc88830f146d4820b08811f8e02d820b0fc608e42ce85a5043e361c86e47e384161efc3e0889111261ecc3e6821f0b3e4372220c21f0fc608742ec8def088237aa83ac4fb09fa41d2402c875100943963848722a1bb02c414950cb8bfa43a285bc57309cd42be1058251046d37a62bb87229bcf41240724d87a1421eca40dc84b1035220e442887f0d5521b685f87b290bf111c23f48038c06172a21ac42909ae10d2400c7b50fff2c9c18444e183861d6a220c5e9078a36a4014803d0072379c6c3842b09c211023f1c20b0bba087a3adc0ad021e033a3a8c7b7110a200c1e046ff9b92098c6ea407180e2092a1e2c3c51bb9168e3ad8882878b37246ea8413078a1bfc2d2859f0b4609ec6f48dd510da09346e483090fb61d44377885f0c291bfe2d183c504f637a43ff85f71bda37743f188011bc91bde37b84fd0dfd1ffe6ee85a3078a09ec6f48dd510da09346e484130ffe0ccc6f785cf0dda0c2430a909b8fb6423e442885e90030bbc1e247e3a19636fc85787e28fff432c6df8dd107261f8e6e488011ba91d360df81bd004d1d261078391081242a2356c055004d0f168658db51b7e083c43685a3049a375484d83c51ba20d2411b87c10e9a1f343f18ddd0726437c2d48290878b37546e490e721ba426c35690cb1b6a36fc43685a3049a37246ee82290662361c85b8deb0c7643a43a487d70ffe0c1c84783c4a16f168c144868b1bda37248658dd50b4642dc436824d1b7e36d484d863f21ca43a610787bf0f9608e4866c005052542de20c8dc88ed7224c3b5509b8b46089c2d182291bba36d42fe8ded0b4a432c6df820f10da426c1488293215e02c48768de4a13737246ea8413216e168c6da90cb1b7e083c12687cb0f9a1d243a687f10f820e1c11a80052136374419986eb1bdd42de8658dd50b4a36d42fe8ded069637946df820f10da42dc3a487cb052602c487650b79b9237542d18db51bba104c8748d870d5a21b412687d70ffe0c1c85b908f8216070c06e8d7a9003104c8658dbf041e21b486682908d5b423c6e890dd001e36d443685a3049a37246ea83311b0e377420990f10f961d243eb87ff060e042c35685fd1bda20046c2810f01ce35ea85bcdc9082621b41e24801a19636fc4368dc901660bcc6bd8de503862002356cdc91baa423c6e885a31bba104c865886d049a43c43e587490ffe0cc46c386ad1b6a36fc8408d850166)) (q (ReplayFast.packedGroup 6 0x164c8ba84ab098a12ec5788b9f0e7a27445d383050eff03ac3bf51c396fa1cf45bf51bfa31a2eba8ded16d20971c2482587411729412e3a091bd03664704370856f0af22dcc1e491a715ea412c3d38899109a453c8df91b3139d469e2c28681234d47062c28a34a37f14742b785790e82162c2568ba48fcb22143f251bd8e822df28ddc6d5237314ec8ce51b78c5e46d635e86f6834b07ac0bd858701f607840db81b9010a06943f1813aa2c316040f991608eff01f43bf51898dc246228d9c5850cfe1cc428680ff22b146c630886f0a35f14bc2734da98b0e0ffc6d451a788021cd28c0c6c50e3d0d9e26484d883330d9c2ba879903310fce1fb873283332ca45c183f303320d9c2ba81cf235a14a48d391a90e1e1c8c3548b8b148246045d651a786ce06640e7857507e646b45948b832352469a8d6c5810b2e164c8d5c4c503fd46a61bf837d147d469e1b385290aea0fcc0cc8b830e1e1c8c354873d147e46045d551a58ae245960ac910487e70d9c2ba879907e537a6877880a87e70d9c29a85750b02164c2cb81f91bd212ac1b384bb173e0d9c2ba916b03322e0c2c08b2922ca4694182807d232622643d3905307e603ac3bfd197024a208c446877ea34b2e2c5cb43f3974e0fcc5b65193903e465c5cc5165971627426f4cb830e7a2e7a407c30501d6203c20d43f9888611821b3c1990e1e2ca41b38b8323260fe451e837d02e646943d388990f22459428d8ba90d7637a28d2c1b10afe414c0e98b7107a62d9c5d85165a2ca06545d481551bd50fe68c9836707f2145429091a714750fe61b38b8307f22d9c39f892f0d7a0c7419d833d009a08c42f6872087f30d9c5c1870f0e7e46941fc8bad234f15dc3cc51a583322e0c8c9873f06ce2ca438783f9036215fc5208b7506fa05cc0ac912f2099464e1b3853b2326249c49491a38d7a46428d0c53b0df1464e1b391931705467e36c919d8d7a1be28cdc2130675464e29d86bd0e7e1be436a8931125e46428c1c6d50df1245e19d891706790d9e5c18367175e1cf45c58bb0a2bb1eac8a483548eaf002c425875686cf45741b38bb317171c3c5c543678e7e2e0a0dfc31d07de20c40de81bf06cd139e36384e6a2bb1d045c1513f8bc2172a828c173032936d61278ef8971b130c0a04b8b87ee46625c3c68b0e412e1603c8196970315fc1ed904a96cf16141f94a358d021cc2519c4c902aa136a48cc3c72331245e02682309053111489f43f987ee460a0ccc3f915e215d43cc81988f37226441447998e1e1af43914199833206ec594879906fe0dc45b983f110611e660cc870f22ea0fd43cd81f30f3120c638791208f3320c459483050aea1e62447c6a90de120c64e7858122ba1cf44e84799a2d61e623cdc5750b02414427f85968f332ca40538dc3090701e403e8a34833316042418b8b0aea14cc48b891903761c3c35e87990e3d06460cc84ef03211e6637c86f70a061b5c36985e10ad2191c2e54483837615d42c0870f165245d4519852707060fd43cc8b8d0e661cd46da84fd0a22140c3348b670b2607a42b481750956127c0748483170e2e143cd857b09322044418479987ea45d451983830a4e06ec38783af1702223c4298799170e05d48c94b818d9615d439186a922d61bc43098b80a2eb15d42c081ef22e946662c2915ca12f133484b51978c26148c03e8443095e11828c6c73d176145b63a08ded8e7e2eca5c4c4ff0a221be2576c6d70c3a1bd21fccb8907f22bcc576870f07ee460c3a08af487f31c3c1fc85851bda45b48cb51838b0a1b543994b87832a065c0aa815900fe2e1c5c08b25899a15dc3638b249bdb0fe42c2870f03760ec40bd81e905d6417a5c4cba117122e0c6f6873f15e5425e35d90969bdb0fd46f691830e7e2eba8c1c70f0376460c1d84ded8e1e06ec1fa83b1075e2ca439f8b71175e0f446f682a1232e463410489cd060a3bf28c6c18501f6144427f8929043246326f6cb7107a22ca41b885871bda07ac4e683051fd9465e0dd858720a207a48cac0fb0411462e28d916489cf13342bb84e681eb05ec2c381eb03c206ac0d380f52315464e18e8b66a0bb3e6c13a905ca3231c8437c86630cba45128c1c6d92306061c171836ca31b463417e824b231f187435e86f4a31b144427f867d21f21c8434586f49bd71af46f5518b82c602125c4cb89171a1d045d84b898e7a1cec5c4518987fa1cca8c3c6a90e4546160b58165004d460e2c38187037607a21b3c17f06ca0da427e8085048a06a40b3802686cb0d942888366a30315c40ac8b2782e644123e6c7cd164e0c1a8bfc5550aae0eba885c587221545f62c09174911316048b0408f8c362222042c08f010a009a8bdc5850e121b841f38732a2f322543fe5177807e03823f5c8990fd545d629a85968d0b1a148b751738166009a8b8c443107b226441e84f4a2df1b6c36f85caa2db1444399516b8b0212fc2988592905f21e4417516980f6065a8b3c6c71bd145960ac8194a2c7160486c5161898a16628afc3ed0b0e1c248aec6810e69139e0b484e6a2b741cc1f783af07620cac8865159897a129a8abc6d90df1455631391510b95454e8a885cb0e161c8a8a8c65d0e1a1c7a8a7c51d0966162a6f5c4cd1bd542de26690b68f6320443d8514d8ace1c8a8a5c7ab06a2452644687eca28f22343ca51458dae) (ReplayFast.packedGroup 6 0x8e211bc20d046d0a4e1078292851f083c1474295841e0a52148c20f05210a5e1078296886710a4219421f8416087a112c20b0449125e2bd849689b7132426d41d98afe07620e8c57f03a1075e2bf81d68e5f15f4397449b8af6126a24ac57b092912662bd84988447082c111421d841608723a7c8850e9d1e2644287888ec722143b1474b91261d2a432c89310f9205644988148f0f224c3c347b591261ed242ac89310d11e0643c87808ea722343a9484b911a222a41fc895107d052e44a814a9083226442047fb91321fea403c807114521264038876908f201c4324833900e20ca40ec80710391dde42587768ecb212c3b2484590ea22823fac8750fe91e2e43a878a8b5f22442d7474791221d1a421c89110e51dce44887728b5f21542d7454d90921532420c8450a9920fe423854c89eb210427a4783908613d23a9c83f09e9052e3c1814a80171d4c005474f8e9e002a89cc2b70c76430610790c120b108ee106823aa22f05dc0e9c57f03a54456290858b8af2162a826c57f2099441e3849198a1ff07f444450d98b0a436221bc03b086d37be1078deea0bf161482f50678b06419a21cc42b087110fe215843e8d4f1344353415389a6054a118c2130461092e10a824a8b3316042cc45978b02165a2c9c5810b2513ae26684ea89cb133427244e9899a13a2245c42f091510ee215843a887b10ac21e44a38b06128a2cdc5810b35114621684508547085c15144a58b061292250c5830941129e2c184a68953160c25447398b0a1ce2398c5850e611cd62c28734865f086419741ad82fe06b20f3c58703cd07862c381e083c7161c0f141e58b0e0792399c5850e651cde2c28736a1931b6c89e5097842e43fa843c217210d41ae30886f69bdb1be437b8aed0da645520f4c58703d136a61e3879e972b07442a58496970f04e40534b7b8e1236a25bbc1870a2528d632e916e9137180c31a47298cc61b1439448539af238ac1308e68904745e43d444498daa112240bc587222d204686488168ffb05fc0d443f38b0a1c541f9408f811e1bc23d7d13303211e7e2bf817303a51dfe2b8815922690696386870b0b9506665c1819916521dfc0d284f909fa14ec29685330a6e1ebc51a879e8fdb223441144d98992056489a906b09b11f265c386f68f5f2e4c5bd8ba9147a1e9e03f837d20951e7e3cf837d0e7e29023cfc8110e7e44e20d2c77f034a1e5638486d52381139e31784c30d361a64331865d0cfa120e2e590f90da61bd213bc6631bd906960d291b70efd06963bf8b8303322ca40d284e704ee1e7c5d08b83079a2e748c48b8316521dfc2739161233e0ee44e483050906106c406888d0f2a2dac51b8b8f02ea14940cb479f83322de213bc2771021139e1b8837d233e28c213bc56f0e7e2e5c520913900fe425c0aa8b76834b1dfc5c18b29034a0dc48cf8b6a834b2e84594819917061dfc5ca8b79077206cc2be83cd034a09dc2c085750b2613148cf89c9060a106c40488990f4e2dac8268af084ef0ee40d9919f04ed0cfe3d79115083509de57983cd0e0a15f42018b710da241340bb87a90f561ebc44a888d10a61ff43f6889b07360d54397828d046619a417b41a597062ca40cc877f172a2de41e68705077206cc8ba8b93124e24a40d289cd060a01f420d88091016203444c8895111a1fec3cf87c907320c4c35e84e7236a2ea4308857104ee44d410d8155067d2e5639f8ba090231cfc5bf477f97060664594877f09f213f44088a358e1228d24e2cde9083520464e28531101d1e9640887a4938b27148b691c3237e14a48d491390e7a28fc5ca9107175544e65208b97175a441e03f904b8ae205645bbc191226244d24e2c535101d1dfe5c1819916521dfc8d4904b123227148838b7b20aa06cc8d38b76a20f27148d485790e822df40d983b9234e2bd41e5918ca0972ca45c1877f2352066489c9193209646245c98b7b15e628f4292807f02e6065c1d69106a32745b48df91898aea46b289cd1a7227145862ba9160a2732e0c5cf8b6d8e7a2e823bfcb8303322ca43bf89c516da462448c8b7b20aa06cc5bb837f175d2dde48c8b7b15e60f2c2bf8929124e1c242c286810e621b8436d86df16e244e482689cd16ee1e9a8c4c7090b0a15e43a08b7d15ea06cc1dc83cb231a0dc48c48b72a31b2bd4495892d0e1216148cc868107fa1cc45b986db0dbe413489c87a7139e2dde44c830516ed44e626186990d2e18a46f6c65d0b952dde404841a96db2e0c3bf91a7138b203c48cc57522d5203e4078ded175d203e3a0918c8eff2e0c0cc8b29237a47142c2877f17262e545bb857521b2164c8ba837f03660ee40fc84bb15de271c5c8857f0796203a3bfd1c50b0a2e0c0cc8b29236615d486c859322ea07e425d8af1173e06c42bf84ab06fe184c29191c90d921b8448c91390efe41343d388991012464c20d83b913891dfe5b6877f138544e618289c51396270c221913902ee1e9c3d58899111a207c3f6846104b20d5248cc7091231472638491c0a36747143848585165206645c191bd16f641545d7837f0a46469c579857f07961a0439886c90dc22dc489c81770f4e1eac44c888d101220fc20d8305139a139c8d98ba91746132422184f4a34f1c248d351c78d6e1b1488e51c583322e0c8de91c5172a1cf45cb51c596522e0c8df85810aea))) (q (q (ReplayFast.packedGroup 6 0x41fc8f5921916c9139e0fa8af10aea470c24781fd08aa1aa437b86910e41123e2ba81f503fa123c5788173230e443c35484e716fe43945ba44e7a1ca2eca247c57503ea1b9c29991c324da22b488786a915da1bdc8c186270d2224bc498920c88ab05642b8851b09b620d483f910f2432270a02ec05d146d0fb630e86f687bb446491a405d947a2a6c5c1805d07da2e7451e83dc87cb1cec57a43dda4920f740b983e515e10f761f2815907ba1aa49338af087bb1bdc3188b290c4e187436c91110e42107c32e83dd091e01fc0c9879120fe1152247c91d123606948ea85ca88ab2bc48f58b7887db2e745c1924902b215c41f681f1091e2ea483586bd08a9123e0ac8571139241ac22a86a909b6456430d807500f2213c594858b0c6212ac14386990d360a243048643124243e222ac6f70c5e2e3a1f6c20102162ea435e86f70c622ca41f6837716d50fb60ac85710992462c3c88793228e186c42883670b162dac83f857d0da2486441e88eb11da11542738aee80bb2a6c51e8b830e8601748bd8bb307ca2bdc0d88173091e499a02ec1590ae20174494892716e22ebc5d8817506f61b348f68709220a1e4435487eb0e42198c51a91250e620f1c88e83510626432202ec05d083e0fb4925405d8402042c5d48af10362499c02e8b73091f1bac8c5889f0f2101762b88b690b1646dc0d8857902b215c4264925f17661e443c9926f0d9a41fc41e90ef0ed2074402e848f038e1dcc05680eea36f06c488383c703a61eac8a391ed173d2da60d8884d113f41fc91f474397062a6c51e81590ae21b9c8db8b6922f61b648888b9720d627440f8926d02e6499c3a186a9113e1bdc3b5863124de49aa8dbc929124e49445d84b6997062a6c51e81590ae22da40f8925b13a241ac8db8b9696d32e0c54d8a3d0dce0564100810b175249b493387430d52227c37b876b0c6218bc594926f0326462c03f837716d149be0d885710f221e4c83f90ef0c3607440e38367015a00dc069526d95ee23ac4769250a4d749ac594506b80f62234259906aa4d701fc0c952698a6e18bc23b5267836205642b884db106a41fc6d4cda9083d499600780a0a4c314cc8cf510f82e606c428d81590ae2456426d8835107641fc3d2910f03a12106420879ca4630fac8924b7f82e605642b8837b23da44143c886a920fe450488b90e516fd461e0ac857124c227448828709230d22be2ba9230915b15d40fe88ad115e273c4e892318a6648c21d6c3ad2431498e05e8026a4c3270c1bd89cea4bf2ecc8f68b74a4bb1784390525b87da449a92cc1070951495e1ee841ea4ab154c2c943e587ca107a929c6c50e414946384911f0daa1f24398524da49a2902927c3e3083d41ae427906b10a1493639d8a3e970b0e0c5c2524b9742492639d8b9ea48f28d4922d11d0e61490e02290c6a48310bc2b4523f83a648f61e3841ea47701f4092523987be107a91bc6a3075d48d62b6858aa46719fc25052318e121b5439891830dfa1c9435c86b10c02488a917c245004d48b630085e30b9520c60dd8830a45708f41415229847e0a02913d07f23d548962f492238c86172a910d0950865487e15083b0a43b03ac0e851eb836a47aa5d4c17502e6270c0f88aea947b28f451d8521175128f628d85151479486e40e87bca43306c45c052178f36125a90ac1b103a547d68fa81d0a427198c21e52118e2a1ce2907c50d08fd48360d2871e946b198c51a520b8da61a9a904c04b0875481e28881a6a40b18c48da52038a7618c437e410183d204040828026a4031c3c39351ffa232162a0d1c097034547f638486d50e6147ee04b81aa86570cac35351f989f6143c0d4462d8c5a172a8fbc4db0c36213c2c551f589e6125a88bc3d5036a445a8f9c531097e166a8f8c70f0e4947be38486e107fa1cca8f6c17506f6462a8f5c3d90f3d47a6025843ca3cf05cc075819323cb451c41651e3816603828f0c6310ded477e22180eb23be20b28acd15909b5477e3f684608487090c371860ea3bb0114050513da27a06428edc0630141228e0b980eb114502a603580a894671aa451951d9808e03728ebc3fb22a9475636e83210d4d474e14f83b08ceb121c33a84a0a3a30ea42b451cf837607a2416c7ab105a228a8e6d16f0e61472e01f80e1002e02828e2caed22a52e560ba837b032d06260c48b94a38714cc2c951c182e606c40e851bf8a52458a8dec181004d41ae30d87ed228e136c0c986a909e641aa2d1c5a30ff146ce2ba8598a35314cc2cd50f7a1ee411a2a5c54b092d466627590a30685464e3848734a31b14c42c9516d8bca10f28acc8370325455611e836ca29f15cc2948592a27b1bac26d50fd8c960a8a86ec7090e61432e198827b06d542f62b79114a16b138c89d816b087942b6027843ca0d741ac23050a98bca10e284ec22b0452431a844c74f0ed941e636c86fa888b111423b506180d2144a5cac183004d290e30e9154914715ec5ca44e78a6e139a450c57f219522662b890fc912b085484e4893841e42a21adc01d06b520a625c88289123160c8ac488d8af2453a110c5df0441222e10690dc910b0dfc521487d84b2418243cc211215921de130907890eb083c85a4873841e42f2434c20b211107562bf81d4846b083411a431984220c6218bc211062d0c6e108831a862b084418a4239841a) (ReplayFast.packedGroup 6 0x4d2602482309ac3358484b8d0898a34d1c62c8c63057631429a3d347197e0b046635347857a0b1c68e4b5f8e7e2d7a9a2c1b50f3d4d0e2c08587040a025c10153418bce4d02979c5810a16161c27c92f2a68309fc99bc04304614c8613e9336a5b7020c68cc7650f75330e15592da98870a7414d82492642092a61ec6090495138601984e08f6f1edc3784c35988630d465f8269187930d613782631869310e68c8cc304ca310a99fc47301454cf6170841ea6771adc2e553398e762b42992c9a5134e2afe39d89a2957b2aec55e873b157d4c76992931c849316fc1248026a64f181c125531580ce018c17c522f853648ba636c0eb18d933a62c28587264e33a45828b11a62a2c42674d3270b0a161c57d8bc5176b0f645da4ce38b420c6265bccb71a3232fc1288ce2996f4ce465b826319d14ce612b824f19854cde303933580ce092a999c8710ca9415e2489056a243156c2ac9120a63f00cc0e1931ea66322b418652f5866e4bd2997c5590a9e499a996c1390d312a4639d8a90a6570ccc391532986922a12993c587264e2be61e983d1079a2be2993c5850b0e4c9c5df83cb16054c9e2c2858707920f3c5865325882a105c68c53238b02161c10253218036172a98fc76f019d4c7669c84191a394c6e548873f15292c161ed83d716094c664dc89bd0e7e270298bc05925f94c561ea8be0a6270e541a38316a6230d2c11b530f81620a4a986c05904754c2e31f8292a61317dc30b53078216037a982c05b25f94c0e0338026a603016c11c52ffa17608da97ec5fd04714bee31f92d8a5f3016c2fc8238a5ef16742d290c2a5eb15642a78722a5e706a410152f1909a4baa977c6fd0df24bb630e90f8a5d7145491a52e98e7e2b92973c7630fb54b9642387c6a5b34b641834d43806a087266accd51a8634641338cc2a5c714ec37e4cd599aa34941358cbe99ab098c1388cd4a5c314dc29d80a481a300dc219909501a14b7e0179046a5b702bc96d52dd88d6428a96dc63f06164b664568292a5ab016c96a52d7a106034a96ac5f925a70c2c85c8238a5a316742d28656a59f00b422c8437259b020c40e8766a59702bc149525b87d2496a964c96712ca009a92dc1f124b54b1e01f8127251d4b1629685770d76138a961c67b08961282960c46d0bca011421f40bb829e02ec01352bf89da13cc2c5911903a54af67228f5f0596400286ac0450bca11b421e4daf859e43520e3c5270ae2056426d883b0eba1e948f681c7019a22c26cec5eb0bde1c820e6c1cd04ce096c1398d9c839b073413682551b5d07360e68da0a5773dac1638e509eab3d547ea8f7b054e3ffa7aad2bb05520aec7aa52bb9eca0abc7dd52b99c423dec73482bd1ffd388695c8e4b0576388295cc2c705823d9295bd2b71ef20ac473352b7856a0abc70f52b59fa638dc1638f52a5670d0c958c151065d1a1689287090d094abe12a821ea55b003c00e816ca557003400c816ca553095412d8f5ea54f008400a80e4a54b067404f52a380864a862f68230a3ef14548fb529f8dde395294ec6ef1f890f7628a83dca53707ec8b1507d955e03344ef50699ef2399c15e8ffc8d8715dc361907d09c52ebe83481ca839b09847a041c5838a150c0e646e58c061b92497c72b125e2eba94cc5770cc61b0c38f449989324a5e2a0858aa52b39bc3748e68a5271cd439b86df0e214a46025928f8166037a946c0b701bd127e263869b093e1a4a1a9c20d04220d4a945c6210cfa1a622a2c7ad105e1eac2bf80eb08861d4c2a28496832b149c0ca52898cce1c92943c1bb04014a162aa855707614a0e14c82d889131224013450f894e1294287856503d1191e323848aa50314ac23f527f808e012c2725271834a1c92838c67d05f1061693881e703ca061483840f781ee03e4013527d8122021c01347338e661a163428734a4f712e433f8698a3631aa48d852798c661a6293bcef71df60e4c772527583760792939c55720c9479e04d91e6a4e306dc0c081e2a437486c219526f8c2e020c431c76510c549b639d8beaa4d700fc06f52678cca1c9292fc2990755497638783aea37b06148de525b81f60792530c5190a46298253ac17502e629d2555c6cd0d962aaa928c3e901f6079a8b8c57b22e149263408692811f146404784daa2cb15c40ba9164a48706c43cf523f8cca1c82906c44320f52ea62218ba8a3cf18cc261847aa36f199416f51879f821ba47dd5105a20a46dc8c38fb5058e38b28dbc2a7057a0aec7195187855e0ac47225105a20a3d7c70b82b51e9144168828e1505823d328acc2a7057e0aec7eb512f855e0acc800510585560aa470d50e5a00a394415a8fc0964f15b4593446f8a3e11ba835c66505b1292e39d8a4aa0c705cc897879e975f1b445244ba980f6479a237c5190a4e29aa231c46f08c6144a5bfc6050c06144a5b4cb69094529b6536852118492da617984a095df069451ec5e324b928e633280e0926305d40ca492f8d961b3452549298d961b345ec492781620a3a476c4bb0b3123ae1ef9062915b42c43ec489f9be235fc08c8e8480bb01745cd47438c5e444437b850d0d7e11fc921847680bb017451b4455897628e202ecb8300ba2a6c927845489cf19a4349448f82e647ac3d586eb228e462a22ac1f503fa123c2738af10aea05cc22a86a922822e7c375918b0f22)) (q (ReplayFast.packedGroup 6 0x2c36109833896070f3c1e58bbe95f32be45818b0ca46b3c6c78c83911dd148ce7b38b951f79406636686cb17893f7611382809f873f0c7ee9019072640b27e1d2331fae0e3c7e15233872a0e4480b4fcb9f961bb47f3522b885a133c289522981b2036c013509da13a0a2a903c323240d394672884d71bf5489e2d985bb0c69481e0bc8152a3f73fec7b082c9201547de27e9206a2ab0924125407382fa01ca89bc219042a0daa897cffb200a135c7624b0387962c0a471c47f08f2179486348e191c2238c01348d591ae2354013512187fa1b840bf915491e30d0c19c86a3065d040e081906691df23bc4788026a2330fd493a43a18d060e820f3c18707f6079a87ac0ff0d12129a581c3c9079a2c0a827c25b25a9358683e8b78970b149c5c248178a4e205a124c21504912c161e88b049a9b0aac9654d2980824a92690c56d23ed347e2e992ae972b0a9c8974a6d88de29b2265c5271729052e265814a99ab161466a4a618a4e2982418c1f124a120a6299918287e30fc441842218b0a20a2105c20b0441139629484e49a1314d494d4ce98aea470a66cc70f22cd122619290c8889b129c252844d0911205e366837b0de106ae0dd81e0810b07ac0bd81ab102e021266ac4cf085a14ec36a8512999744dc20384091df1331e35e8720997f14a42b984e2939f159c392487d8e76233a0e6c1cd139e21f47a382651b6d32ee95b92b4996f18c41444cab82b237f261ad22710692ece1d18568974b2e8c7e582bf1f652e8e15382b31fe92e4e29c842b085a18cc8274b918e1e15a25c0c4ab139a258c256895c930712f4579495992b21d0439f898292b3256439d895a95e710bc2169232939f07346e58f6504a63e6a4e6c42b085a49a24e5c56d175e4baa4e3c945138714ec8cf49ab836611821eec53b099e10b436c817f0a25074e1ee81d2913310ac96247ed87c60cba316c3df084118961f59106832b0e040ca444589721112285c6690c221a4a272c57309c91426312862c88c3146c44c43e58a6a4362103c091083e081c99785090b0a16042c384f908c22bdc579919d07c911861e38461265e081c28485850b0213e454e8aa10e76467454f44618b0e11840858091084e160410081b1265e081c28484f9233a46bc5ce85830fda1cec5d28bab096203ac28a850a8fdb160c2c28ba717662eb425880eb0a3e142e65b923488c34c74997820708c232ac213809088c34cbc61a8207165202442c08461139a07dc8fd4461a65e081c04885090b0a142c27c8461035607dc4e8873b233a273a230d32f186a081c59485830b0a161c03a809d012e2e444e389d1139626ac221851d132e15bc0d8858b109a214483f87ed170211844e1861124552e462c1858119762e445d184af17252e4625884b3172132ee2c18581139a272c25689c6996f44640ea4cab8ab2459c02e4aeb96ea2bac1ec8b64840f0244628820718ca326e626841e98cb319464d8d05057632ea64dc2a926a5319668e8cbf055e33f2626c3df212d30d665b8c35012233543f7d24f26410a8684b82fa840f4d3c10382bb059234a2103ccbf05863362048d31d265e2e0c6268c510122347c64d813318690246997931d170631342c085870122081464d4091a65e4c745c18c4d18a2081c0488581168a160c5a185851692141c27c87ef195612b459f82a1013211fc39d862f168d1fbe997931d1706313462881371935156e02583578bd6431a103d32f263a2e0c6268c5106ae347465f82af059233f41038d2886af4cbc98e8b83189a31441ab8cc705520b0c65d820719b10d5e997931d1706313462882bb054e4d3c6828207a12e0fbc8904091a65e4c745c18c4d19364cbc98e8b83189a0d5c04882072686142c27c93230355081e2c08587040e326a1abc5850b0e100c6748cca812302441e38c4d265e4c745c182a1012e4c749978b83189a0a8463283130a12160428584f9050208cc0d483351a1234845e086d102ee0d5c3f786f921ea334490c8aba854316042c382031935024663283250646353410c8c4d265e4c745c1855b0ab2332c1d880b7054248a40138d610122090414052298b0a161c4ad88f507b624ca6b0c0270b96011c04883430bc60a2a6a6cc4d010f021c9144c65989a4cbc98e8b8318ca358417082811a3e04cc64d4d1f989a4cbc98e8b832646326a665cccb1a9a0aec68f4d218b0e2c3a684c5851809334639d8c02995734846684ca18cfa19dc2e54c4da6b6313497a934325e53196997931d1706156c2ac85090a160ecc6508cab06d233a46a68c651a1132ae28485850a16161c201823d06d532862ac855b07664cbc98e8b830a12161428585871ac24d741b58402989b3294997931d170632ac62682a9194236be05b8dae9ac3156c2ac83af1ac14d76997931d1706156c2ac85850b0e0ecc6b0823d08053586284850b06d233a468f8d611a994d6e997931d17064d6c1188049009a010c9798c4d994a32ac1608c4ca6b715642a785ed0be21c9a632c2b518c92f7e5f08bdd0e762f7a8fdc50b09f247ea9acc2ef05114d5e10c821707654d5632885ca9937329465582bb19354b4e02d92d290ef083443b4d5380ce027a690cd210576354a9a9c2a7198d4d4600980e4a69f356468e82bf198d4a8602492a09ac30b0c1548d609a333464111534d82da00743f1534b8bce) (ReplayFast.packedGroup 6 0x50be05a80dea85b0f3c1e58bbc876b086410b83b4a8571b340bb83d50a4603ac0da81d98a8a0762929ce07021a363a0bec17d20c1491e15c8f48893b085410b82f883bf077c24e47a58aea164a3c1c4c90efe1e943c1517d8aea45f25cad24722b22e547da52479ebe3df41568f4ca41714b42bb91c4a0831bbc3759040a25b198c92946b38d660c9490547298e1215d489687250e521adc92354298db20da21f0c3e1220d509e0fa8424a84b14cca11c5752329508627e91c8a83f14ec8d1506583764192a0ec665198d41961fa9064a83715d43cc539da2de43728cac6bd1bd91afe35f85e10ded078e0f1919503d1101e9ce8ccb080e3c62a0cc3090fb61f0c982541787be0a8a9d5c3b9275543ae875888aa6ab133c268855d0abe4d52867c5db219d4c3e31d930ea82b1164219443988d210e2a09c5350b35433e26b8435219e1abaa08ceed1e520e3c1ca8eea9ddb0e3c1c98eeca81f01c4125806f0a254fce23693f2a81b005c00780a2a8170b449a054099df6093c7704a218222381a50fca210e76287aa03c017001e027a352cffb1eee093c7d243418d421a941a054058d3e0c62a01c5dd0072088aa00c0ef0eee1f4a9ffc00f053608c29fec5d304454c361a4930ca7f71f1c3ea93f98472001414953f7a5224b1c23c53f587a62282498c37312614fce2f28634a31b13048c6516983f245f20f0c52522d106de0db81e0a7e307ec8be53ef828e05729f6c44708f9121e24384a8a7d715b42b78acaa7b3084c10a828091af236446b83d511a13b669ec8ed8a61b42fc3f0930d27d3169c18c53e7851e42cc11b442587d210929f2d1f706d14f2e2e8923b10ed4af608c8d94a39b4af49e54c35a39a0a8a247c51b0ae2123c61a93a8a623095c988464d8c9a0a8a9e3c6d70da6172c87c93c6a7c719fc8fe53e18066070c06753df815a034a9eec06704f202929edcf5d1ede096c7a14ed99da23b541388ed8a57b4f6c95e82bb057a39aa95ed3db1c9a0b1c95e53db85920b2c15f8e44a7974f6c9e58e17059a4af29e5c2c327954f6e7b38e2305823df29ecd3d904ce098c79053d99e0609ac77c53d78da20d529eacca10d2547d63cd907f23e94f4e2bb87090e3d13c62788493107d4f462f08634893312c49e6849903af21340eb523b8f8220542194873856e21ca07ac4c52351021607a81b7010948c636a920296070564831454382b22282277c1b507960752276c17f0db244da0ebc1d703aa13bc2a1449b860a48ea24cc7ad093220bc276849a95f32c0c57c432b8dba0caa621c21518851d0e29b87428a8b12bc2a247378daa48c2311c6230de9147628e84b301d61cda9e7c52d0d76455a978c4b1279a4bc239bc4430e6d4f36258854aa4230fdc90853cb858a386a750c241051137de6fb81191d414e269c486aaa79303dc09e53c78c4e1bda2a5c79b20fe03ac279c1d703aa13cc2a5515b87de4ecc8ad53bf8c524efa9e2c04926f14f0e3ef830aa7832e841138b58a77f187c2e55241899e49029dec19d05114eee8228fdb055a4012586c219161906560b9819480e708fc03953b986060c1459453b78c6611da9dacfb3056a390a9d9c24705f94a5e0898ea28e670fdc39947378f5a41fc417884d252e125a2a1c5430b150f9e37083e70e6d47d607591f489331eb483f882f109a12629d8c1370d352f761dd8bdca75f1c249b650c9a19244729d6c3931de1474e3a691d3004d4eae1dd8b82a2130fbc88453a982b2136a9d3c2f105112d263a98850968b2d1439d8b48a1730c2c85c8234a74b21243e353a382fe100a903c163240d2c0e1e98b02911315d444453a18d8e42da92fc31d24bd4e7e12c9316880f101c2068efaa73b332c794539b8432085c1d552f58aee4bd2448c0ff0d0622429ccc06d04954e5e398848922394e562f585e909c54e4e023816ca507089c941505ba4520b5a0e8c17320b6074284ec09b0c6642748f3482390460e6a9c8c063004d4e3e6f481caa71b0a6416b5207837a481a9c5c54103954e262d7887aa4e70fdc93953878ba608923d1c8250f4528265048227140d4e1606681caa4bf0fbc92f450da0ea19fc25d85530aaa12842868730a7070e0483153818166050a9bfc4c30d352ed61ed8bb4a6fb46bc613537b86fe0dd459a5379859e1d429bbc5eb08714cee362933aa6eb1a0c25d84a4a6e712ec8a753718d061292327c64f091542de29490b6974f12ec5d341258ef604929b7c23d050141d633f84bb11da41d42c9536d8dc21cc29b5c3d3079e2f629b4c87700b237429b3c23d1fb94d9611f8284a4a31c2492891c8a6c71c2493353618c120a229afc60d04954d7610a8217039a3d54594535b88d611a484e5353887610e485180450bca0a2a9a7c68d0e6136766ce8438873b083c108839ca5674acc19d53438c920a8a991c213042e0b5a98ed31d07b20f545ec531d97e60f6c5dd52f58d8e44ea979c4fd09fe0daa96ac22705bd45b6234916c893b12742b452cb80c6027a3aac755077d4ade1ac832ea56b09141b652af82e64872952c4f90ad14a6e1898338844319fc110527b8f56451c5c252758e121c92934c683094d473605e82fc8443088493d8563090e18a48e6505f87c2417a1d0c4b907413f963fd839a9f973f2c7f2522f85fa48bc17d5251946a1c928ccc067014544ee89d852b2331)))) (q (q (q (ReplayFast.packedGroup 6 0x148c41083f90dde1ba40c888372751208641088270c361d7489e40f583e603d2490c1870db2475a48fcb9f101e14cc490891f284515162a287530a8e4872761c4c519d1375625d8ce896d750cc5c144158ae205641e993f5082a2c0a48ec0eb095e110c0b991e503c1246e25791de83ab0754a2843e5901e453c02e8598867f149403d91de83ab2a6c8d3880f0e5637545cf81d5123a41d448d83e5067e2bc21f2c919080a1c242ba84150e4a367407183e503fe46b42cc84fd269d0f9638485750e4a14d41f285930d223fcc7218fef08b6070c6e1819d1d850cfe5cf81d520ea038c5c591c90dc23f947218d61067e2daa7f2c37516d52e662ba8fe4923b203c2028b989237203c48c891b123a1ca283ac80f080a15d483a41d5901e15d420281d520eb45a47f2d42123592e662948fe483ab2724384880f0aea16045c5868103aa2dd4074849d24a1075640791ef082215d448c907523921b245cc8af1036207545c78b6b0a4605dc2a24fe58aea164c86c86c7278246bc9d0816b09c607fc26092128a872c0c20a85429bab2e84414880e973b0dcc8b2492383621182407c923101e492c5ce480f901e1af466391a10d7e1b5c369865d1242172c6d1c21923352eae0f6842496fb480c31893c70cba19dc349451d8aaa19420ebc0eb0a3a4f340eb4b71851a3f9254ec6d7231d265e9a083c4922b370c6d8824f1b45244e88682fa901f248c4898b83101e2454a188a9c922b244c5c189230e7e203ca188aa0922748e4202842700ba459c38586c7173a244c1a28923225a4bd4958816b067608c48f0924a9227493c4918b711226245457a899716dd2bd62bb852d0d7637b24cbc40509aa50ca496c1f7084d24ae0fb8996924751443408b9d0e8247f449690dd125628d43848735078e4db45b989231716469c5be8af5036a24960bb81d309561a5a491cb9d12462eac36389249757248c5ce8bab0c4a2e0c3a0892b125a4f4c51a91c89757248c5ce892597561d04a2849238daa248c6ea8b9a92471aec4928923223d51661b9817528af1dfc898918aa8a318945c154018ce619429e0c6c727a50fce36a83f2a7173e841338f94a707106c86b90528877013c21d5373a3e645ac2b9805c960706c428d8b02a42f12f49b84b75804200940e0924096e32dd45b851f58b7a18d28d5c1f515e1074603c81b503a1150e2b8854296eb2dcc39d8b74a0c706c48315197a37e46ac8a750cf8a461512832c4bb1731412e29991889fbf015c22d808310c6186279ec04b1bcd3c9e2f291e8852f02c42489401052d1df62fc825f0ef9219643290d29caf0d2411b4e058dda2d7a3d7c7af055a0adc77d4b5f8076433a21ac03b086920be0a3930c905742fc43d4825866e1c823d7cee505863baa3d1c345065d1e5e2fc877d80b63f7a3bdc98b019a284a2a4c9fd019a2b3a2a0c5411e4e1bbc79e45418dd61ba47904497892a125c27782c10a170aac77544ef9c1a0aa47024497892a3b9470382b51df5125615280e285b7423c3e741e795a2079c58c81b1092a29a43a08c210aea14d48b485931232142c4ff84ab0976303460b80eb0886048c5d0866523e22fa41e584ef0a9613cc3d6881f0f3a45e44179197092e15242a0839b03960a3406393c105b5048e07581b1019a0c0c091877b0efa47d4877938a8a170ef41dc8ba1287a2fa224ac1e7163206c42938495032a4e0c3c983cf079643bc5e98be924be2e841de81c90ae2336460e449596be515a0f3d45703ce45844ff41e783ce2e84a2c8a6915a22d7c72b8381019a07143d091471055079ea2c8a6915a22d7c3d18e570a4e0e048328be903660f245e981e713fe24643328c0d00f6064482587af0f221e5c60e85410f3620949b9914f182e12ac22184950a160fe20f3c1f303cd395e1de83b9174241945f447a38f4627fc3a0916118411e8ea2b945914d22b445af852707022464606807b03221e4c8778e570f46105c08e81c496bf05645af47a394d22464606807b15a2395c20b8303174241945f4877f183a4dcc60b84430f46043ca268191226a1e442a092168f471b1c3d14e5794d2303403d810b15a251445f4906507ea2e8407180cd1cad51461dc877f08363074406914728a120ae4158190a8b345d4a2bc741184151563b780d296c730342568c1696bf513460e482b80f6246460644f390561ea4279481996be2d8a3a3cedd1da2094c6c741e781f6079a2d6c57102b20f2c1dc88a0867f0f2c1ba833f222d07660bb86d107b607620a5c4290bb610cc409881911021aac2d6869f02961d1a68ac0b31471338668b8d15069233828eac70b23a91e8e85b8cbf02aa10c40e287a308bd0d9e0ac836690531af441451d1874e4742a29c57127515146a268190a89f1b1c65f544d82aa4e82a25c01701bd51260fa9162a39f0fd48e748418afa15c426481b30efe1c1442054478aee15a2a22d16d0ded510e0fc9100835705ec0f581aa810b14ec042544183f2504aa1fc2c51bc14fe604b81a8a23303ec88c4da9836236a21b2c219042a0d92972c5fd0c7e4fe2840d0bf214242042d2888a9fbf08e497286149b7f3f7c22d8dbea87b19948f8543ba20a0b5c5c15439a2de4722073d0870c92039c15154378d8e15dc9d08cbf0e4205ac2f5916b087950d61458289045208fc8e9543380ba109aa18d2050331) (ReplayFast.packedGroup 6 0x170c01085b7258a331c35e941d1472478437b8427054608c43488cbb00b901de03b896889273ca47768f0e87af049403b896307ae121424988cf117a260447484f1217a213483f8d6f1b522402278c4ad20262582249c625090b07644aa43d783b225541eb8493002a0094010801b083e0fa41f188ee87af12142d6849307ae22ac1ffc3e9083d0f5e1eb8d6f11a10f5e03b89630e0a148436883d707fe05d42bd81b317024454426884f112e1cbc278883d0992145c0f883e9195916b62498077117635bc47e4493890a01dc4b1924f0e6e16b41ff86d102e60f640da87050af63fdc264851b23d61ea43d587b1107e1d4c44e84930e5d16b61ec81b500ee16b239bc3d9036a01dc49e85ad8a421e7c83f83ff109a2e042c54485824a2294092924f118212146b788be890b0f5c0928077119a06d40bb842b17024b140e988c8824b04941c680250b8e0d1419785b7283a481435e882083af04646614125890a14ec03b81d912c6008400d8125116a24cc1ee8bad11ea04241028c6c824b0494242807712c6005401280210036270c49e88b1096248c45c98bab128a24d447783d903ad0496242853b002a006c2d68bab024a05fc36c911322ae0da40518335035104962df801b1206092c4588077127a258c00a80250042006c08488ef024a0f6439b8944824b03ac2588ea51d324f3412e8257024916b61f189368adb47fc90a4517885623e2242c1d9125a25521ffc3ff11ca15c47fb43ff8ade15b4470407783b22554684807703b22554299944911ed01de0ec910100ee0f2e4aa81fd116d01de67484ab0aea10ac96281b5039e1604373838d12c615ec00a80250042006c46392c902e6132428d921d16ea237c3d487ab0e0215c488781590c36451c41f83671752064c242803100ed07661ff83cb0a66076428b919f1181145e0ec83cb0b020f7449b41d992c60ffc48488f70796231c2c081b5071a10ac00a80250042006c962857516ea1c2449c80eb0b5a4b244b7895d0a2e07624e3c57516e90f2e1e5896892130f2c1ff88c7121225a249cd443116d24260f7910091f34b1447c43cb92120f2c39f879512010f2e49c83cb036a1cfc5c089c70f2a25d24e3c1d302de05dc66a89c692730ffc48488bf036a0f2c2158b81258a1cfc46488cf03a6449c0bb83fd1181242639f844912dd2266a0e8190882b05ec66a43ff882a27344b48415139a22640ba83ff02de1cfc484877f21de213c5c092ea9213161c4ba86d5245614b45bd89389133242400a80250042006c44c92c8921310544e6851b1ede0d145d6853707fe0ee40d984610efe05642b894570d521e8487784d906fa451c42786f7032618c4486890908b24baa1ffc8e50e7e0ffc4744f6f91be0ee40d9846128ae1aa41b9837d23c2240a4e6cf8f0a662eb446f893702ea0dcc00a80250042006ca2b92c88b5b12fc4e64415882a0e3447b8f6f0b0215d45ba870912ea16b44744f6f9ede3fdc2d688e49edf448c83f884d1ede23845c090bc9edf06d41e58f6e882b0634202873f082a412c47e4415831a1014825873f11ca10547fb5013898627324bac42b258a25d27fbc42b258a25ca470c42b002a0094010801b258a23821ffc015004a008400d88d507fe449a7c7c42b0d8232fa297c70f0a5d109636084248a5f161c0dd9240884b14bc2124f738856513a7b7c1731702074a6b7c1f1084d2eb636c8587030e48aa5d3c54f0aa22dfa5cbc6390bb2195484692de971f0eec9c249cf8aae273a338c70f171d19be33785a50ce12bbe5778724971f45fc3924b6d8aee4544271842b0b950cfe0b9833e95ef3fcc3759012954303344ff4a419cc21bbc73e4a3f826e038a4e8c9d10dd21bac7f98f6f057a39724e8c9d1147e1bbc7b982bd1cc128fe7c782bd1cf9274680989c98dde3fda48fc8490fa9245e173841e829718ec6a6407780ee052a451c10f1add21666c68d9107263652418c89915e9209e7148e4304a2385a410d19b122d207e10685fd10b1203e6d282591e8906e60f8858701f6446492d8831101e15840dc84ff0a22503c2dd860905460bea407c1f101f6446492d82f505fa06e487e479b8c621a6a274c37306ea28fa22fc2511fe5115635b91d48863514c1b385db271110960b484e887cb21b496f41d5808e4d320c8c80f123e075439e8b831a1206449b98b8e83ab203c0c881d512322e5a0c8c91f03aa2db44078191031a10c4a1b805c8323064448f81d5101e15d422a8a41084a1cf41f24455923e0754407853527e2164c5c1873d174d10c64078575101e06448328598884b1154407419580f6148c0b991df0dde24720c8c443123e148c2188821032a12bc03d845f103e41fc3cd88a303222e0c4e4842515e106460ca84af0862110c48f8523104201ec22f88270eba0754407873d07022a841fc8191289a2eb24e4d1ab101d06560ea907513a22a844108431123e148c40784c5229e2eb42b8815906ce20ec3ae89c9032a458457b5075923e1cf44e4c821031a203c2ba83e5098a27225cfc57521fd28de2ba916890432e7c51b4431901e10c4a278b9f10422a6a5cfc80f123e07545cf81fb1fca2e0a5cfd17d101d208651b8b9b104201ec5cf805d101e22244e44b9f923e07547f24821923e075441084ab173e01747f2c73d03cd2e7e8d9880e9043247c1fcc1590ae2)) (q (ReplayFast.packedGroup 6 0x141427b83370662344c37d8cff06d61bb41a48b7283ef33ec6818c530582321465c81f71413089c0c841f798a630e467d81191b62101468182c1190a32e426684d30a0613dc70a82dd045a34041378a09066e344c6888d0d0df61bb464f89bf03ee05b2688ccfb04de3442504cc3919f634041378d0318a60b046428cb90a0a13dc64181a90386063c5044db7a17e4e7a688ccfb190a32e4109868b1b6e344466f90db273d36de26884cf1b6d385667d8b2904de34026ebc12d259536c66818c531b62320c0e18cfb0582321465c821309a2133c680841317060b741138a8904e2095c6868dd599be36de30386669b63321465c8da98abe0cdc2a8872288fb133428084f70f1a11f26b7c55f0aa21c9a687c5d304aa17e430b4cd588a6029a656c60119592ed62668bb49977135c5cd493788b624da642cd0118db340c67d82bb04c631b43da87d9190932b626884cf0bc2488a642ccfb1a06104c1844c6d99f6098c68182bb043a087c63685d91a1d31b6266803d006a342c2ad8c5298770b5c0c84bb588a6116c9048d0a9767015c0898082975f1bbc20c838a975b05b40ce8c9e97272e4c64f4bab807e133c2698ba981664e425c9c4cd09a606740b64b91991a063c6234b819916063c6224b7b986e063c6404b67990a063c61d4af389ee4a924e6d3a50cd9271e22c89bb0c6627c24c1c2a91cd50ae64c182b91c5a0adc72242b9859a0ae47da49839c9a3ef415a900092d325a415e82c505563d5a4b4c9691c460a9c71d4969855a0afc70a4963857a0b1466b494b929630124b0c4bb0409257e33391f09297079c611494591820812258c20b096240d249ec63f262e42cc14943a5874a2eca401c6dd100524e67288e468e67375403b47158e2a1cca49bc03127950a1e10982868b5b00f42d643d7839e0f5a389c713280101ce044807286cf146c1b349358bae505224cc0eb09312456156930e921304ac94849038a36514a21ac5db0869240602193dc91db15d447648fd85aa4a82327c0c30c9d23e6579807691ef260c03b449d893a456a479c715272d23be24e922e850f0a1c9ae48eba6b64d4a470c6e3221123262ba9266918f0f4c5da48bf87c64c822b6c56f0ad922de123836c916b0ef49c248b1807e478a195c717065522968e687cd85be064206ec03f016e04d406e474788220c222d6c5df2436082a2bdc04b0ab64a0490942918c7e1f3414844b18bb2411a247c7470962123c76644b184b2095c48a448f84c63b7a22fc45f091e4174138826f1b6d123e22f8db11f2a09cc7d0445f88be123c12c825b1bad123e22f8dc304c23fca22fc25704be09746e543e188be0f849ed825704be3d9222fc45f2716098c1358f9a88bf3d0c7a082711e8d0f86127825508bd0f2e2ec92de87471f7418641c784e218520d7c70f0cca273c475407780ee0e8c45f84b112d225541f0848e80ef0e8c2ba807721fe255203bc077039e22fc1d184b112c6008400d810911be22ac9538191123223240d780eb1be225544ae83cb1a12065446341af9156064445881af0aea22d468491411ee6229435489f924ae071a1d1c8bf00ee073c2588963080a15ec2d683a3118212ac4558191024622da464c0cd116d23062ba85998b321e9429a81fe874712c47f2857b098a1e9427e857522d212c445f85ad0e1e22c45b3912511820e8c9338191254e0ef47f58e5510fb0aac7e245ad8e7a2e2c474457b896216b43a0857a8b5b2e2c45f407780ee252c2d6896910fa2322460c38106ea23022d6c5ad1191233e2bb852e8b5b12c437385ad09621cec8af896e919301dc47988c911ea12c439e8b8b1201232603b923911e50f2e1e584af12b922fe03b894a917b3b0c20281ff220122c62c0842f099e15d45c844b180ee12c44a548ab8aea50f2091c3bd024512c6258941b12d912c62588968913b1ebc782487d8aea14ba258c4b112d920fe138826b1b4112c603b894b00ee12c439f923912a912c64a583f312dd0fe61e3921483b305644984125898a453a03bc07703b225a41fc8125071a12c441f848f0b0a457c883917b0e120f1c5ba857710fa4d143d59147126e47b44b3487da2be23da41fc62510f91ec6363923e8963049439d862511d10fe61fc892d02490fe60ec896912c622dc1fc84b1078e441c24744b18962147c46f856f0b1621342a588f6891f1cec4b743f9975604920ecc1251a1204945cf88c703b2123c092896311be23dc4ae88b703ea01ec25791bf07f2259a247c581071a073c7b989c70e12231c46f896f091e259a39bcfd91f7e0aec7ac44799fa63ee415d8f52824b01dc09289550e8224644b441d988560054216801b0a62076425f84788af71cf44c0407780ee25b2278c5c70b9216fc2db8736824b255403b84f10af616041c681248af715ec4b6479f8cca06422bdc73d12dd13c64aa807709e201dc4b6896312aa15ec2e385c90b7e16dc3a0873d12be23f44c08523088606d48f791c9127a13f43648177209a1eac3a984c912e61cde3638b6c89e313c44bc85ada34e2562278c7410e7a469c4c04479813e11e20e8c52707060742272c4c503e61652242c4e5066e32fa1ebc58904050766215842d0a6212fc9db41258e1215d48d38b7480ef0f5c085812503b20e344b18077096213c42424517836615bc85e80cd07762eba278c42b002a) (ReplayFast.packedGroup 6 0x1f04858814a872f1f143e887570b4a3532039c81d0692095c1098435072a0e5c155828d018e15842ae84cf099a134c2808d5b1a960b7454b8b2916de118411482f3146203140398026903b0d2410984d1099e17b46ad86430b9617d43ab87c1213e42c46a685a90632051c64541d79a6e0aac057930b0f9e1f0c0eb87f119d51fde3c68cf08fe3095c1a487598bfa08da3abc2571cad075e05782ab26161f4c3348435072a075c117822d0eae181c3f84757842602bc146820f018e15842ae84cf099a134c9aa83571916352c6a78033028e10a43ab80550eb2009a0ebc1d705562ca4138826f1aaa4d0462241d7849a09e40eb8c448fe71e3469e4435886a34da2d5c22d032110d615580af051a083c06385610aba133c26984350fee1ecc23e8c8b0066051c3f9831b10f216ac2d4834506920d1c14a87cf0e9e015467582150c120bc412580c505de009c1148cc88fef42841474435886a356a3f9c7e70fa20a3a21ac2ab015e4c2c3e790a10fae10643f88435191511f601a8263043910d63f2908b055602bc1078033028e21e418d834506920d1c2d085ab044a1d3c02a847d049a10d223ed0e308fa31bc65a82ed19911fc615580af261642843eb84191aaa1e1e138830888fb10d413d8cea886b4c9c67542918826141427b81a90522224c6174291855604641378a250522063c64b41f78476179c0ae84cd055607dc21a847d0f0e08c45cd804d09ae30ba3c3c0c705b911f6063815d05560b742668231165201341378cbb191110d60ae8227070f0aac0c841f782ba0aac11d85db085202bc10984cd0a0a13dc6568387049a09ec113843503ee055426b81a91476063c5bd8c4b186217f4985805d0f9e0dcc3e1823683ef09ec126815d055602bc0fb863f26161f5423e8c2f186e0cc440f869f187d11f615580af023211f20fbc22704f605742b0855f0a06141464b8d5b19ee432c19883b31a6a0e4c0fb447d927a4bec2098cea886b31046a3893d19cd0e1e1098cad02ba0aac11d85db085202bc2f3820f09a2133c21a847d1912351c02683310c7e4c2c11883871a5511f611d815d0556084c6568435015e1e1c3c7811908fa0cc46458c9708264bea23ec23b042632b40ae843505561e1c3c78119165202bc2b0855f07661fc4209847c8fe3179c10984d1099e140c28292fb1ab634d41c992d90c6e172c303836b19ee0d24595478f82ba0aac0578c4b185e311431f930b0662104c96c87cf187e043c3f283930d3e30b498990df188e0bb461b47878426179c26884cf04de095c6178c37009a181c3338230886b1aa426b84f70a0a05540d482ab015e133419e843503861d245478a150f0e31046a38119261642949f04787899a09bc5c8825706ee30dc1ac8aa4886b13dc28281a9099a34dc6228b8104de28aa0b0c4d7006e057405781c30f0e207421a84530f1e4f843b687690f1242840b0930b031a35a45c38cb28f1f042c98a80a28f0f02bc3b8878f0faa1d6c0b0930b196631f43c2c18d1bad1d6617680c4847708ec332934088fb084c65682a50bb610a410784d1099e322c6ad83310c7e34b414983878d3e1f3c42b85f50ccd08ee3548d6e82bb321465c8da902b907de1a48b6482bb157c2a8872503ee321465c88fd05aa00046818cfb0a061414680841304760ccc67f815d268209e46868cdf06d60d2435e86ef178505766418c85197208ec1998cff028e157c2b083b3000207dc16a8d0319f634042098b83099a156c685803b11fa093428284f7187206a40c78a4d07761af40ae8a5f0f0a1bbc4178d0d04f6337a11dcd0319f6340420981f7099a156c6858c85197223f416a80011906141427b8d130476135c2ed8a5b070e06a2000cc851972157c2a8932b00010e1e12681f7190a32e41098bab268209e46398d0d19be1bb497c882b0d5d08ee68081f70abe13342a8823b1a16156c393423b9a26157c2a88727190a32e40fb818f1872327c099818d05aa4d048e58d0d08a63812000cc8319fe22fc000824d1a0210140fb8c851972084c0c78c39175609e413f8c7319be34341a492f90f8a1fd43778386800322fc126847d190633fc0a38d01080a1d6466f8349070a1fc43f990bf0fc21e1c18c93ef0b4e000411d4759917e093423e8cff1906340467d8c85197209e413d8c391a1a00b49f787590fee2eba3aac347071e1d5443c447d917e321465c82271906340c2af8561076633fc68081f70a0a13dc0c883bb16e60d2466f827904f630e40d48d0d08fa063c5da8a4e96e7321465c8227049a34042028d0319f621e43f087f1070e41bc377818f1a1a4d0461c48bf990a32e40fb855f0aa223f439241f796e6321465c81f719f6340c62982c1042613442678d011a220b745d688bf04ae375245fc1f7099a2eb49608d0b1a022dcc6d88c531a06321465c85610abe140c2828b931906070c54784d71a260ccc67f83b3150e0e3c45f8d069727321465c81f700862e4a45fc8bf19be0dac9944bad990a32e40fb8043099a134c5d68cfb1a0234341388b7318a6340c28184f71906070c37e86ef1525344667d8c8519724d0459482711a192dce0fb8cfb1a06314c1608c851972140c27b822704f209fc6808d0d16e6320c0e18d110666344c37d86ed153d344666f8d010a06141467f836b06922a5a5b9cd0d19be34046428cb90a06))) (q (q (ReplayFast.packedGroup 6 0x1cc003815d05ca339a10cc14b043107de3b787e8829701cc69b8073029634ec644800702ba133416081c3081207dc1758b8318ee1074087892b00b907de10b84d1099e08bc650414b800e0ba40ae4073800e0574174800702ba085c03984d1099e052c2f88ca08297140c282800702ba01cc0a582c1058a07dc119836d09ee106437c8d5d1a96107c375834b178507de10b84d1099e0b9467a85ed1941052e003815d05ca01cc003815d0c96085c26884cf0296172c115822f0bce07dc594414b82960644003829902b9052e003815d05d2001c0ae82eb0c0217d42d88073042e158426884cf09a6140c282836d03d20cbc0a58227223a08ec6728ceb19de0d1c1c78b6484771344269832f04760d2c575423b9a5e352c646834903862a5a0a5c4d109a6140c282836d065e0cf435481f7000e0574594822d04762ca410b84cf09a6052c14d86ac8477134426985030a0a0db41978ce519d633bc1a3838f165507de12b827119e5052e282856103d2133411c87c10f8a42fc3b587f50fae052c206834b060e2a145998385221e2b720a5cd4b191a138463d4073800e05743258217018e134c10c82a506860b7c0fb80730bea182414183e10476052c478423b8672001c0ae838d063a0e7c11d847d198a31fc65a8cc903860d2c542423b8f661ee485f8805051e4c446a5823b19190a3e6758c810477104c0e183be8297140c282814a8433001c0ae864b042e0d0c17281f7043208de15e82c1198907de26884cf2459052e17282e906d9001e063800702960a340fb838684330a0c1f08b2883ef1a3416e41d7806a00cc63f41c7899a140427b81f6819f09c46604007800e052c06781c705560a3406381d683ef0d5c9bb804508fd075e6488219195a324c266850109ee064416b82270f1a3224647847704e2115c5a541c7818e0aac14681d6819f0aac14680c703ae001c10c814b05560a3428184f7195a033c6a88d6703860a3c1998d3f0df635ac13886ed153e089c54940cf800e052c06382ab051a047406781c3187608646568d550c86134426785ed0522172c69b85cf0dda17d41388615108e4f0a067c11d043232b43218033055602bc26884cf019e1db4845908f03ee35549c38cc50bda0a442e58d370b9e1bb42fa81c683ef02bc019811d0556033c3b787dd018e064410c8cad0c860a3426884cf05ae08bc2e5860903ee3504679841304ae0c1a0fbc1f704b609c467341f7882e0c42003c14b000e0aac057828d018e13442678c871a5a070c0fb8d31023a4f843b787dd046e190c0c882d7045e084c2e58cad0c1234cc672825b061508de06382dd153507de0a582ab051a031c34681d682c313343c6414b8296001c15580af02c234d46968ce5261642843eb8d2b0826095c184416185b6052c15580af051a13341998387044e08b411d81f71912351c6738d4926161f3c3e987c30ede4e7c9f08c41023a05843f941f782960b6c11d8387044e1344269841303ee325c67b87490386095c6b18893072a2a220fbc14b05b608ec2098333055602bc14684cd261642843eb8787046e33e467981f70fed08de155814b05b608ec20980af261642843eb87870f9e1f0c1c3822d044e0ccc14684d109a617f412b939f046e4bec97e83450216047402a832f071a224c64c8c930f1e4cfc648423b86660aac057828d099a33ac6ad8d5d1a6e095c11d893d1aaa31140fb92c11a9d0e561c687ec85b70aac146828f818e30ea0a5c007029634b41478291055602bc6ad8d37198a4c2c6c3847c85230ccc6ae428f82960a34266828f052235540fb878d1a9d0a463548342851f0aac057823b8b9e356c69b930b05b608ea10dc5f70b9e086a11dc5f7043709c437686148297001c0a58413191234ac2098d47038600cc2048413055602bc14684cd26161f3c3e9908b0ede4f843ad811d02320c146a1821b06661e346208d491a7a09e40218160843733241768c6e8297001c15580af0296181c10d8c9719264c2c85087d70f0e322210dc2ab015e1d24449838d04764c2c10d90a11a661f5c3c38d2a84771344269828e8297001c0a5823b071a224a147cd35256e358a11dc1c30e9200cc15580af043634d4697930b0fa61dbc3ad82ed18e9086e3a482ab015e1344269832f06b234ec6b1930b0f9e1f4c850908b0ede1f5c23e93e10f0e332408c8d5f0666311c11d8d648297001c15580af09a2134c6438c97261642843eb821b065e052c1ac83911919086e14685610abe0ec41ef8007190e0c7414685610abe0ec415580c7170650ec113824b19120bb40338c6b185e09bc871414b815e0aac64b930b21421f5c3e7908b000e321c14684cd191211f43c38c7f19260ccc13d8c99052207dc9608c8e800f0aac057828d0ac2157c26884cf0626001c1c983b30296322419c833d161a104c2f8821b192e4c2c3e790a10f861f5c3f887871902324c303827b26aa0a4433393408437001c1c98561018e157c14683130766052c6448b0d067a0aac057821b0bea18043048c93190209c41a493e6843701cc0ebc2dd0321052e155828d018e070c54c82d7044e2a1c15580af051e224c3e98305263d001e003821b253501ce26884cf2449001e6628435072a075c0038d4b05de356a003cd370626140c282836b03ae33ac12b8349103a01cc1cb87e7280a001c0a38235192a) (ReplayFast.packedGroup 6 0x285648191032485260e1dd89aa92d30e0c8d243ed8d7a0fb2274c6eb0dd23fcc27482a92041258e87289631cde0aac7ed496385820aa471f492b8c42069245fc25d1c5122b609e889385d61a5a446ce311c6e38fc6b98df9056638d243cc2ab055239546fe8e6f1cce35e473282b38dd60aca434c5632586069242bc82b1a3a316415a8cfc905720ac68282c118a920ae15582a918c50ae615c882b10ae0aac4c1485790563f5c1608e3a90570b0c16282ad1c65208e00e801101c9207e26187e6903b2ba439d8ae6900b1334a2347ed897a128a3ddc7ed0f75200629d8a9d21f24f1c8d047bb8f763d723fbc03f01c91fce3d78ef289d70c046c742b192d20ac2165c57709d50ace22c8b5e85630ac415982cb248d0ace70b82b31c591fb65d28f4b055a3dc23f4cbef24da2fb23f3cb7f0c691f461378f708f9b05fca1447c5836a208c88b47bf8e762ac23ddcba31f651e3e39d8a808f1327843c2c73b13c91db608f81131bed1d6e14c81908d0f1a1c36f92108eaf0e0c581449382e614842b64387892650441c383911dcd1d5638791d28e730c9435342b192d23d9c7de82b11c991ab69c7841a8ac3271445a4509a85a2c041e48b0a8a0b2a141bf8aa88a0341243f144e99f9a1ba47e44101830e0fec08044e18a121bda23fccbf215a42da23ec5d708ef00dc219446f88de045c08f8d7e88df363c08a8e84887310e45138a23145d10e621c8b2d06f62d1a21cc37314462cda21bc6ef1fbd10d604087bf262d10762e9826d208d0f6635886a6877f00ac9b44397855a044c48a88ad06150e56536846f0a2a146c5374387a8223c32183c56f1119098616b8237a20a0642112c2d9172a06420ebcdc504c23ffa0b0c18701f607a2067c53b22ad01ce1fa81008067033c01981d702c201cc10e87b50fb2001c0ae8225082e10446a582e705b631e2112c0cf02c200cc0eb80731002087210cc621047501ce0b0803300e6086463f81d7019e001c0ae8cc5038608dc6378307044a0b8c65a430785c60a0a11bc10f072d08660198161043208da148c419151108de06387cc843300cc0b080cf000e08640ae422599b6157c2818731152a105c396941919920b9c6374219847606446628607196a17d4269841725fe0a641a288f082c308dc019c073000e0574280850302c200cc10c838707290866504803380e6033c0b08219000e05740198b2905a21a4a019c5010a060a9416083952122322c6aa85ed060e353c01982310c1e010c1718c4518f204647ef421982c2033c039800702ba15842af84cd0a02140c27b8219044a0a9416083952122322c6aa85ed060e353c118860f001e010c9a18c4527da0b8422d83af169a135c1484225800e0574067821916520b442a882248433089c10c839503210e5e3ad908306150e56160836d858a355a10cc22702c201cc003815d0a02140c28284f7060e183c121827903520db410c8d3686db13341b682c10dde35521b6c6e706da2daa1c3c3070482183a1b6c38109d228c20b0c55102c208962af872482c3033c003815d042e13442678649060e0b44a058621277e1a445949091058231146a78d5108b22d2a067c00702ba08940b0828f019e093c12b8cc082c3033c127825719820894067825b04b2095c039800702ba085c26784d306da32246a38d451882350401981c300864d040b08d3d0bae0844437829b0ede009c3ad806318ed0db606782571a6d08960678257058a351415280cf04b2093c12b824d19824a8c62040cf819e08941608cea844b0894266878d019e0db467a8225190200cc0398cf7049a33c42eb821110d621bc84987890ede10dc6758cf903860ccc3ad80d7153633946388119045a4fbc61b878519390db6112800702ba0a3e1688190844b033c65a826319cd084631c8656819f01cc003815d044a00cc10880cf05c6181c11d8963051e098c6a2886906da1eec63e876f015a043c069436d8bb221a41a3c63908810a3e303823b12c60b8c2668cdb18de0d1c4378cd70c720d5c66692c1051d0d5e2eb86568477085c26884cf04750d1e08780ad0066085c26884cf0ede206c1a38ccd086e034c66e89630bd219242e543478eee043c05684cd25821794619805701de124421c8cce819f08441a380cf19a50d1e13182671a810a3e619826f19810846112824d000e057410b84cd051e0c1c1088357068e0a6c9ff90910be2355c6ae8d4f058a32ea1abc211188a08441378d368423001c0ae828f044a093410b82c1038608441ab83330be24ffc1a38c3f1882104c3aa82e1188d0d5e1838d6e868f133c269804326050846183826f1ade070c1608033066634ac108814705c6058463b8d3d015a015c3ad842921110c1e10b84d1099e19242f685ca851f181c147826f04e63502147c607051e31241388c40851f0934003815d0b62010c11884cf09a6085c033829b004d0896003815d044a01cc126828f185e09bc644428f842e15842af84cf09a6140c282804300ce009c17182e1053e0a6c9ff873903d232342f68c95058a2de457883d91741089626681d718fe0af41338265192630bc17192c118d6323c056810f0bbe0894a2a87ba8477192489f407380e6001c175815c84330b040c8414b84b64be2039c14b03ae01cc10c828f04750b6e087830a851f0a946608c77049e043c37f821c8477)) (q (ReplayFast.packedGroup 6 0xdec3a247758eea3d7c7bf8f4d1ef2369474a826f00ae02c4248830f01de1ddc3ee477594962a6415390031b8a3a7c02b802f04d202c4248877501dd2a667da8dbb1d3a098c02b802f061e1f6c3b1808308a611648f48fd0950b1b946328a85055e31b415d873708f23a6c6dc849100ae00bc1348a8f01562a5c2ee85df1f823edc38d871d1e792a5e11187b30ee603ba547c269005e1f8c0728ebf0096063c7db80810bbe34623bac7750ef2422c4248223150f16742cf866c950b28bc52a8a811e923da47498da10c7e02c42488057052e03bc1c987750ef23d6c43f88490cde19b439d85f50b3a169c2e586ab0d463daa540c2a91eb2367c748826f00ae124418787db0fae1d8c3b980ef0156000c3f18081031e3ae252ac47905523d8a525cfd3054e3ff2512c3bb1675234e42788d3055e0aec77248d39da20aa4767484f9dae3bac1538efa902f10b421784a100ed19c633887f7826e109a3f4c1910dcb2e5437287e905520b0c7ab47e99ece0adc7a446e5972a456416492328ce31a4410c84f98572064210cc4050fd2213c2138721043247c42bb805d09f2473419983df0ce1086610c84f9909e109c3f48a3f0dca1a5a10cc4270fd2101427c805d109e1c8435481f103fa0864927886914ca205c66387f690d321a44698e430586397a469c2cd05823fd2434cfeb1caa0b14811484f884e1fa432e8663095a085c927841f189a505c007801d247213e40b682e905c223c411883950d2209fc9e44817954e2f541fc8afe8fef0dec6128ad707f22c82191c32321c112b6216842f00ee12f425645518c9a1c9227cc5770fd21ad410b9087249e107c21382e705d20b843f6912d0d8e459c89d92b3034a05ac1188621072b1a6409c8288843348e42c488170aee13e466383950e421adc89687f70432493c50f86970956109c2b781f10b16213483f8a51143a445c52244f9902e15dc2a985510a9e16243f4924f0cc6109c38e81f12472425c9a18017001e007405e818b02da213c118841f213a13e419e853d065e0d6c28985bd242e1142427d343003a23c240bc8170e4a326c91c8817084e07c431287230fee086492788d3095615bc2c486bd0d8e0e542c5884d20fe2924434884e91a71fa48438725268603042138017003a00840078723042e10149e488d32516197499d48d38e4a198c11880a511a609dc26886b5149615a2469c67d0c3e1a6240bc7e9042e1c3c385870d0c9a005c007801d004202dc40b827711a61a449df8621014a4f22469c817084e1fa4387864d0e16198c50f871b249e007419786990272107c1708289104121a688b921914a9205e3f4870f0c9a02dc010870d0e161c2410c8817106a1a4a40bc721042e289497691cd24991fde10c8a128e8718b41514579816e1fda2b5c0b7054512b634184a0843308649278aa30c4a086499c8219042e234c2568acf10621d0a256c8d30ad619743128663084e07c410c8217249e12b446f8acf159221a48a286bd07da13e439c8276895b29d42908579159e2b045688831095a205a469c625249e109c10c81f114ea14842bc82170956130c25e8ac9159e2b045688831102f110c36893eb1596162c2648b488ad7109c10c85210fd2493c39086a911a612ac25e8137032201dc8e688350d26184435b8a250e1a1c942b5858b10a2212c5518817198e2b3a512c7210be2085c2e586210462107c007941691a71fa410b84050d2e1a6c536864b05d628f4372813d2682473402e88d3103b1ad42e546e58c9602dc249d2390545086651287e924724d0c060925b0c4a107c21383c705c213e410c84ab0d2204e4249845f0512207210cca25247213e43f4841f05d2109c9a1801d002e493c060925b031602f4010800f212e421c3128589080a04f49b886992682086437286b50d4205b41a14219a682197410b8a81014a0864310827708a21ad402e853d18a2144a540d341277e11d423384d10d6a144c525cc5100b913e63f49343017a00840078017212e19743318217228a444427c86910c62029409e44f98dfa1bdc27b84f90e361c740734a49962e1cec58c4a3b8e1e0c9435b83410d4d28ae60d873b183928963908a25225a1adc50f8697095648f42494a25944a1b1c3904a258e4228944e7925b1625289635481591a4212ac34b883585d2107a3f4c2990fd10fe60b98903106a107c83f83f8943f085c518484f949629223f4c6650e42493c20f842703fa07c41748697026e04e426184bd0d8e085c3328721053a107c174869300ee4bb48db86110d2e12ac31283c70d520a341138395150a1fa451593eb0b163484426884f10a241fc30d884b143e289440b8a50943f445c50f881702b22a02515ca6514562b323f4c3950fd228ec60783951476309c5358b1b15aa2d74382837720c601fc3e281c31aed28ee9f5858b109a41fc88b8a3a950b2a8c57e8bcf09262912537ca6f1eda3f141538fea94df29bc7d982bb1e9529be15782a91eb929b634b86010d35296e09b93b10c021a5a35ac5770e161ad43914a539e7e3d041548f44949f293c7c982a71f2d293e15d82af1f211fb621687ed00ed2936862875894772c7c39d8b1c94631a0c03b8ca08047004c011816d161928be00f93509457240c41a907f24862c5250aca6718362b3c50a8b16944b2fb4559890314a5288e53384611835) (q (ReplayFast.packedGroup 6 0x4c4000800b017206440e08da104321b943318f550d3208fc9538a2f19421ad42ad847b169507060998ed0837304c40008219001606447aa8405021607040dc8133026a049c21186991d220bbc529832784b60f6a0dcc1c1043200040c88f55026210140858d9f086e000410c924f001602e40c88f55038204c46cf82730dca198c1938a5300e21fdc34c857b05de11ec88381b9072a3d3a0e0c2190002002c92780b903223d54372866302620c9c202810b055207046d28273086e294c2748779826e3b5a274c0710d320bbc2bd910703723dd423d839596a20e54597443784e6431443b43dba18a4be2193c45323d20c9c1548f7708ae116c7bc81351b490c9e7a8845708b611e409a8d9e82630864000800b03221b943318f5502620aec153832708a647a47e8845708b611e409a8dba864f493c000800b0172064409882a7057608647aa86e5064e130c34c83db149e01c41778423026615ec23d43db84ce174c0858d0f10b642fc97c8e9d024e36ec0178228864f000410c924f001602e40c88f550262099c15382bb0ba61b94331810b23d23f4401e83270d320f6c52782291a1e36ec42d8127217e4be474e43db965e0bbc88381b91f9e2d441cac3db15c10c9e09b8eea8263002c3fb8219249e000400580b903220704062802f1eaa04c42e986e50cc6042c34c823f0452293c15cc60904960956006801701c908fe229845d08b647a4803422980b217e493741c18266109a098c25504da293c0628133026a108c1778698818b37141578db88173000421380b9083d002e10c800b046d02e6141828b05de4cb202ec4fb09fa183a02dcdfb1aea063c721400b801617c40e0821300020864202841f0d8e1adc213805d0572197402d8a310729016e3bc82410b95002e0e080010e42002c02892130986026c93c93a70279002e39086630382093410980010432101408580c506620134213813105120e54096800b0d6a28c2005c7210cc605b402e814512c628c434e80b90a7a176c00584e90d55002e214887b110208a4107823f015e00dc15a800b1f2e016c74f423f8fc242fc7148e4b1c82120472142298fc242fc7c88fbb1f6212047d940b9817208a411f830e8453176c2e79033058239ca098c721084e00040e0841f0cc609341098219080a042c13c877905de1a640988241034a09dc8b3869d00ba258c1148807061e02e42ce823f91061f6a114c9630a7a08a411f8d751c9637cc27482b380623f7a11fc037056a3eec21b8fb28453258c7228dc51ffe3a7c01b84e91fbd03160e0841f05661de410c87210cc6084c12082ed047e069413b8723018a084c114833d064e009a3bcc42d085e01dc25e8b688567109c0e0821300020a241ca812d067a0acc338c42f0fd90ace213812d0e42198c10c924f056649f40628723228217d6385832e818b154c2ab80c485670c9c51841c1a12244b41188015008601340e086710426086408582b90cba1a3409e82f10cfa4cec159877912c514f67fd8e47056a3eda0e0d12d046201340218011001e003484880010432493c202810b0d261a6432e84c3097a122c29e824b0bea19c4403882b1bf6391c6ba8e4b18b2315c0e0482b843220ac50b82b51b8a3b147fd8d1b1ffe070622d887912c61c6c38e8427247215a40f881c090f31ba45af482b9f6a36e47db8ebf1f76116c0e18a11031e3eca403c82b05560b047ea8dbb100e3f42415c82b055238e46b988071c6920ae6bc8e651cd2201e22d85d104e6185c3bad09b061d19c6202842725ea017229ec0010d320864213813105f110de6dc8fb7086e3a6a05cc6e901720aac14bc2c11fa902e694a82a91c7100060c88671052e4d041098a3d0432493c202810b00020cdc198804d0e422084345824d0c4218c4319827b2146205c0d287750e4605b42ab801d028a0ecc3f18963017214f44038e491c8238a47218e451c8e35d41a4839308b22eda403c2b51fd637147fe8ffb0dd61164605453d9f7236e47c88fb71c5a3efc22c802b0bb648ec98b40b9861e1f6c3eb87c3017214f416087379b763f649cf8f928a7b38bc6b98e27261a38c205cc2ab0552001e6bc8e6d273e38aa000c297084e28f410c80012696012409492a70c4209ec07280b9000e1c8434582f8800f084c0d2933b0d6e19745188650800319c414b842703fa06440f89341042628f410c924f021604f415c865d0d164bd440b878d0e6e201c41582b325da4cec310861f046214f4006801103162dfc00080070552317a159c96310f222341608fc51b763f4476082b31fa51cde13d8736900f0ae497a878d0d16205c32e9341042628f43bc896325da0ccc99d861f0a7a29bc3108231001a00440c58807142e2dfa537cce11a2e2d9c5224a179a3a0ad462c480782ba33f45bf47798ef2201c15a8fb91b723e447db8fb31d7e097402c92ce900f39246fd8e431c8e0acc6ba47799fd637147628ffd05663fea3bac213147a459c97a816b034a1884118429784320a5c11b47378c0e4e622eeca3105ed0a5e3388219249e1014085842703fa04a40998191254e28f453786e50cba1a2c5178775150a0a5c15782bb0e6e11e474d8db90922015c0178269151e003c00e80ab152e11342ee8b5b1f82188499d429794aa2a047a48f691d26368431f80b10922015c14b80ef07761de45538a17100e) (ReplayFast.packedGroup 6 0x23148ca4367875a03d4a0d926106ce2464a0e920508162ee45e387a716610d9e4ea945913bd0d4e0d986ac83b318bc22241498afa146c2648b9d02ea07641b986d107a20d9c3c88793228e20f421485db0fd6225c30d93d706a605241a843ad8a120eb4207873f07e22992207ca6907e30fc439f840f0db21af48f090e717d22d643d38c0c881f2fa4a2c8bd287e30fc420786d90d7a47848738be518121e9c5aa440f880a1af4a0e91e120aa06642078bbb166a0f343bf837d05fe2712207c1d928b20f448a3863d16750fc65f981b3077251642308bd90d521b6420743ad8a120eb41f8873f1196233420286bd0a9a1c8413b8aed09fe078a1f8c509075a101435e941d07e247840cc873f077a2f3c5aa81d907a2451c31ec80d1209162e5c481e2875b06ec38783f126ae29a42b8851b184218f42c584ab0d7a1c8432e912d0f3225bc8a283ad21ce2d8a31ec851228e07645e94543a8aa21ba207d0e723c225020d5cbb105fe2d8207ec1ab01fa02120a4c5ff0291102e0ac81d9226207c20e4c543081606c42b881c90f42451c28d88a1081e41422a6c70f0d65021e04b93d9010d0416441810700ee041438783f503760ed40bd92070d7a1d540b38343008643b21dfc45b077d0ce651983388637089c9c641498d3e146c2be8571099210c4355870310f61cbc3f0863d063605242a641f190f207c40c8494197e629c460887a716c124fe368857d243205dc83d41d98a3607620f1c1bb07ea078a45ac63326fd151e38487310aea491434691808a1347bc284879512d625b439445098a121e542a3893f12824944332912d0aa650e414e87128a8f469c3ca85090a8e14542b886650d021a5c255858b109a41fc8298b168a8f14243ca91a70ae22f5c59090530f5243bc45a8bf11102031c4bc89770cca4724896854705b922d63ca897912ee1424244868724e6257a284c79517a21e5450b91a703220ef45c58b17036214242b89053219a1ea483f815521de202445a8905149514fe523853e949727f45ab8a472391241617f8904948f13f428893f889131adc244491d923a464a516c8550ca922be20288ae942f1e5453391a70f2a285c3709125078e150c58b4a17a34e1e545c585090a862c041b98a16945748fc0c84a178f2a05d4a2b8be6906f199c94143678ae2462c41b836692cf154c3284965807e503406f492d8ba21e5a158c2170426066451782b08fd324b478c42d985b21fa2496c4191df524464888a46923b19fc03b491186e228b2482c371083522be8d38b98911b199491f91b10d25220e0bd91ce910306cc1dc81ca838b37a40e24879877a0642415c1f32231206629d86bd198e46d458687c923221a4440b4807a51a0b623f6d38102811eb614e933a8ceb0034a2544a18aca12822dac7ad0f0204822b2c5630aca0eba043c227010e416a2aac5530ac61c8a24dc3ff093503f607e807689db161c27683dd0109151e14e916e8a7f08148fb451783662e3a24cc4a900ed0eb68a285530aaa4b0c87c87390b95090e8a2851283e303340e241e18486078460c853f1626109c0f68a6303e227e4565849917c60eb451586bd0dee18bca0e8c07173612cc28b453f8a7e0eb40f08c1912ce2594a0f8a2a8a7f07840e784cb8002126e10084268487090c5ff4499848648e45ff43ad875a2c4c3f68806875b090c8af8bfe8487078424d8c1883c3259c4b2853f03c22c4c24c8bff000227e448c8c071032298c1218c13032b12bc0ca42439056307440c8a6303c22c4c24c8bff000227e448c8c0700f62b2c1d68bcd02e6259c4b284bb0f4a13ec33a84cb0f56451c5c28b5308aa44b42e586210cf6090a265d1c101d249a21d6c3ad099514fea128c1a83c320ac60e8879183614cca248bff0b6a2f34368881914c605d41b980f513f22b2c674857d123212ec6038c130a4a078422187910f2620f4877941d0a8e14fc45a8b9a90f320ac60e94270e7a2ffa40cd1751a122c4c40c8bfe9057469c5898499100f18945ff449b8b12126c4034819893230643f688078e7e30723f6c499093730643a087951835126624d8499183614cc0e784052311126e24c8c1b12ce2594a218acb13f21fb460e85b5179a414c3d6878119d2246425584bb180e304c075849b16fa2d4a3f6c4991836259c4b288ae89331cf460e849923de2f3224cc49913f21d0460c87ed146e298a24cc80714c612643f68c1a8933201c5318373079e101440c849918312066531810b039e1434609891d180e07fc8f94807900e30643a08c1b079e12668fe93e30cd212646094807879e05dc56592152376306c366850d1232304c8678c068fdb073c0c684050e7a30743a08b99183116d639e9261183513a632783a488f3093c7cf42d7a20a0b5c5944437a1f21c82211d0f91bd90ae615c881887b72414488873f12150e565a28b4685731d0439e8b60847f293c12782530189086610c823f05760af4737423fa576401210ccf811ed60b0471241c1a1924e720dcc47903720abc52541b994aa3de205cd06b032100064968000801716d48fa40018432000433282dd20d61c841098427026e296c09486970ce219dc99d40018002002c05c8049225a08c4213813702661a64098d359083d02e609881b9249e000400580b9047e0e5434c81c1057207321cac1371da108fe00587f70372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbc20e44d98e2e1ce21ecc6d307b1133609388b082c30fec0b044a3806224d2230c04b22d910c63a08124809f1b9c027441b8cf219cc33f80770b95100e8fe86730cf24f8c03b90f8879b4f64a1a439b8d76482a0efc58303bd0dce12e882e867f12bc19f42b1913e494c08988a2820b28c49d9810483e31cf4092414989d20bf2092c39b056204940278cd912320f3420191af0d8e4e8465f923f02aa05ac909819103e24f0418190ef10162f440a4841b06e6299a212c1772296414a201c2b1229e131402789fc88031b6c8e443d188021a121e4d1bd00e505261e486ad17e904960a481e1056215cc8b5812507f60f4403b83db8ae614a436393a1216a05ac0b285b90d86159c08043d1820e1a0c25d850e824b04941588405237e46bc0ff4125824a0ac21e6c7b110f10ed633486968563013c15883b50e7e308a1dac04f183d0eb62db85c707590ac6384814922ce078207ec42d085e1262027c04f056203f21cec1a511910ac645e8405056103f6027839b0a5a467c1ce80fd0ade4b142158deb02aa1014a0e92050f2a06641de90cd0e7e10c21cec0fd1bca20c439f88fe81fb46bc1ce84050406481466c879501fa4c742018f1a873b4b1421588fb15e90e6e0a481e086a70f3c9c141c580ee12f440b41059462244a07ac6c101e903f61a9891081eb2e2407a4085a1f24782027c149010a33a40f086bb1bd64b140279444810b02140a483db01fa1cfc08291af03c104167fb8105038a4f3c49d8af4838b2fac5358bcd07720e6a082c1051fee0f440f083cd06e60e741dc8deb02aa4814a0e8191277203340e2841a873b15dc29686bd129a37b2082cff713f222e457a40fd87b602140a4810501fa0e74202820922161cfc5ea439d81fa1014104873f14d60dcc1e8839c80e706ec1fa83b500e50e761fa8f1a81eb1b040b4842521da435437b408581ea11840a48085073a1cfc1e6d1af258a10ac4658af4873b0524230873f010a14b427893cf240a0d4c6f592c5009e1aec2bb923f0322424437b8ded0c5e085c90987ba81fb233c1ce4085810a2f3407e873f09da29aa07ec73f01fa2fac1dc8085179a0e6e1e683fb12422d741be901a810b1cfc1cd897312e20214535439b8e7e05d41b983d10da203f45f581b307721c1435e923f240a06445ae890510121fac3fd889727ae0e6c3978233051a19a407d82f881fb1c3c0dd935701fa1af4202858a88c303d41edc149089225d461081e1073a46bc6f581550a5a15bc8cf83db226a1e848a3843114d2148449844318d7615dc29689431bd90f6e35d85770a5a25446f6439d8e1e06ec9ab85870aee06ec2668deb258a013c35d852d0a9a48049098645272a451431185ca8733128c03b435386e60df459a41eb8c3a1a620b8c215042e0bd20a4c35307321c141dc839d07b610140b88149146e230425d84ab03d614bc31e85170ae22c5c60a812301d6152c0c884f30f3a19948bc88810736031c14682dc873b0f6c0a48a3703d627f20b8c3db22ea05261a981eb14ce15c428d8149073206cc38283cd0efe13643ce84290ff60e740b843998a5e07ac5f3417190820f3438281b307721dfc3ce87fb0736190423083990d3e1e8441c88970ae2146c26c85db0afa1aac218887b0d9e1f8439794050bf605c43c1452f87b607ac2978a37115621e40c880e30a92391420c8e548a5f1acc1ed88ab032221e42ba835303d610148a180e30a9244b435b852f03fe3832297c70f03760fd429793571cc632843968e6c8d670f6c455887903d613548a186a90d6606c451146b387b620ac0f58b168d5b0f441e68bbc810f0a64903808681ef01dc07b46518aae453219cc339067518f61e683d31615145e0d881b31615142610287e887b70d4c39f81eb183d0526a2c814886a7142461181eb86a6101415881ea86cf033472242b18a762a7435e941d236a481415841eb86a6270c28b83db03d614242028af906ce4814a0e81990c7a1cfc5e7463d877a414c83f8809120a1cfc5aa436783d6142428b8af9080a100c1ed8367080a4814a0e819925d20dc417f8fec8a2f11141a9442381f203dc914822d27190f6e28481eb06a6111429d919f15f20f6a158cce90aea12ec348915100ee0ac421143db880a4814a0e8199233e2c641de8bd307b62d62222c70f0d7a46e48da87990c4e1f2439085570cba1a449ab88172289103e34888a48817451497743dba0a6435c48243678e7e2bfa1a9c1eb080a412c1018405283a48140cc83bd0fd107260ac81c883d714241b381eb020a45d42b883530e7e46d48dc86d3080a4814a0e81990a76467c35e840f08162f3c1de86270a762a742028371121a0f6c59d8801148609dc0d28a3103661c1428b85530ca22dc43ce440f87a20f345dd440b880a4814a0e8199019a0ef49dc86ad03662f921a9c1eb080a4814a0e8199019a0ef48da862f2772041429d919f22ea15c41a9844508160dc459e840f16a1102e0f58405240a50740cc80cd2772042c2054445977e2f24207c1b30966272a205d41d01c6390a1a9cb6117b22fcc1e4837106a50eb6518842f24b201da0f5c571075a1014902941d03320ef48ba81eb07e31cfc4fd43ad820a1014902941d03320ef429d919f03d627044ed89e506e20bfc1e481b315421ab20f5c1eb0fd10d9e1d6836719d212ec03b85330aea) (ReplayFast.packedGroup 6 0x152e09484268a7f1184297854a89db13b429f854b0b15159e2fe89cd262d158610b90730c99152e2fd8191057e188a29fc05908c20a942978f5f200600bc25887b3217e4bf2297c2a50a7e14bc2a58eb11efe0d4c01790f10961152e9cf87c1217e1ed43eb83cb06a63a5229fd0431efa4e7c017886d096114be152852f1eee3dfc2eb8639273e28b43e0452f854a089401784b10f661ed485f87d9273e1d1c173902e89db13b423085730b16145e11280b70a2e3ddc74a8f6d006217fa28bc1910b0a15f2281c5671e8913b615284ed0ac2118411280b70a5e118401784b10f7a21c42818ffb2002400c2ef82108a07140c28b82e10a9513b611284ed05c63d12276c2a508c2089401784b10f6a1f64276853f1f2d188e3bc80e28bff015c0898419061e1f6c3b18081031e1f8c75d45fb81c616e609b8f308b1728fc77d4585805e064408982bf204640d420c85df061e1f6c84582228afb3a7c15f8eae8ae704ac07145679f2e0afc7d545619f2e3d147d58e970a120f2a2a5cea91d3e3a9c10590f10e8d151e94682248a7f1d1c1738fa28a5f3d7c7bb8f6d1d2a044c018835300ae1f6c3b18081031e3aec76b8047026e037a281c02f206a40747fd8ea90bb210642814517841614263da87d906a5140e08990f689db0b8c11244e3902210ca24fc03b086512762f0821700ce4c84171803f212e1d3424e4489821e413a218c5f114610c6e031831a884b045c969830b21564b42211c06704fa0f3a1fec5ed042620721fbc0310ba22ecc4319308879f00fc09a933e877b00c496684a2877317e430b884727f50e06095849e86ab4e7c9d284ec86a7044c1854351a17e1fc2068c0ad01a10ce601b811d2442035a068c11101a10c6e09780a281a3115c2e880d0862717ac8f44305932a281c03d8a8a85eb2684546807d158101862ff80610471038615280e0853315d493a41e79312295c03e8a26839f26740758ab883931ebc79841c19c1a06fe15e8ed68357013c06689e882af0a6c17d8c3d05e9049695e8e0c8247048c4dc807f13cd048e03d8079167d013e218804f23de0492027c123009e06fc09281c903c21b1c0ab893b0355055e0df812520a60f3c3d591472292055a0dfc431060906ae38491c9253213f436f86db16d9066637188b6824b3f9409241759fd60af47b641578e12013c092852707021b340ba91ed12620d440f08155062615dc94c86c7164a0b2c8a8842b087a004c0e040c9a25a1c2420d936c809f10c4092873d009d021e6e28ffd08b23fea027c1cf03ce03240ab808723de0ef41dc8123024a013c0cc8bbb20aa1b341ba9053079e46bc11384250f5213cc5f583130c36146419c41998246064424483f727361a1c41b831b080e10b403b88bb026e43d2027c3bd0772048c027840503322e2c4f085850d024724332912d0d2e13f42888503103e4922043c15701920ef41dc81e7039e048c092897d1302280c5f98bb10e1e481c0438423037e0a645ec892926d64dec0d5842504660c4c17c83b30ca20bfe36281cb8d6e28c20d5c123024a2f64494837502ee4574829415781920ee428b812316462e2c58440c989c6079c09183050192055c5e781cf235e145c0918405239213cc86681550a7d055e091812526f62f3c0bb81250d9a0f3c82987ab22920d5442587a921de0d4c0e791af0362472436f84f30396031c0ab88f70356064491f866505ba4c8c3d641ab82460bfc5aa4157824604944fc89bd03e2146412d83fd0321032618281b10afe079c0e78123024a25ec4bf8a0317b224a49b5837502ee414c1a987a90f5643bc425914906aa08cc9be84c90a3215c43a990cd039617fc030815702b606ac12680971fba08e40c887c101921d2a0d5cb610356096c1fec88f247d0c1609185171629079e28b81cf02460494202810b040a079c1828509077241545f991af17d614642978bbb07fa332a297c1250d9a0dd482987ab10961a0444645098a2e048c202810b0a110c160f38517024610140858205039e04945848b230a5e2bfc8908ae506fe0c1477c452f8772145c09184050216081409283751e31079e5c581e68a2f049439e85168a5337140868e9e8a2f469c0f3450f8bfa08e49d2866a8a1b1bb47ff44e5a53e39a20f8c0cd13f5073e092874114ca048e092873d0aea048c20281f122d2073c27291ac8247049439e812289e715c40f0416b89762302091c12309e647bc0f8816b13f2246428691c90d9227dc0928519099215fc4ea89f120a605dc90644f393fe048e09184e3a3de079a091c1f1039e101446084ab09c6064443c830302460d4c25d8bca86a704941ba835289c7079c2ba936283e307c427144f1a67609dc38f44e389c613143d284e589fa47240f344e383ce22bc8ba89af09c6079c27283b903661c242ba8581115e45d45ba85350f4a13c4370817f08aa44dc2a344f18aea05ac457917526c606441818125220e0f1c0f085710ac20dd457e44e583ce138c4579175160d138e38781e707ee1cd4344807727361ca20f3c1e7024905ae8d7816a87b703fc09e416b9ee615cc202916b232e0f6c092816b06ea0e04522416b880a465c8d38405232e13940b581f113fd05ae29485730b26458c09286c72742138c91f816b22da28fc0c880cd1cc21ba472e44ed8bfa19b2226c81708990eb621683ac883b)) (q (ReplayFast.packedGroup 6 0x424c44584331d3e00ec965819d1d89127e66386ad0da2127c431888304b6095c81080430bce4d04239932f014e028c44d80691a6e066c78c48838da2218c3f488819a36347402185e708e6029c051889b00d221e60cd8efa90c713e43ca8033009e29b434b864b12aa1e0a24fc6ad0da2127c431825b04ae4084437d34b0d1e0f3c167931490c7127c3688feb0b5f010c12f8fff101e037a24fc6d114da1a5c34d93f30b5e4d2c22982a5059e218c12b8fc52046407431d85d71e32195c104819d10d63b24849849e90c71a6c9a582cf054a114c8008ffb1f6a175c31d865710d6424c219803b104a3b12428c033009e37147fe8e45023627a2368c85104b21b42428cdc504ba3faa356c6ad1f2e3d141318f9e8d5b212c3568f5e909709441278fea84a713b41298f5e8057016401548418be21c8241ec25d204520e67158e5504ba35e241bc46b281920be35e82b890573e4c7e2825d1b75207e6028cd1180119ee33d8436903b27b44f7873b13d5204686e8a3d1135203e239940c8c4f14dc05342438c4e14ec121480d93762d2c03d8a289017202c819845d1bb5202e22b84591bbd20268888801014d0e5651e892a85730ae41ca47fb802a1e723f5c67d0d0619dc3f547f184063bea3f5c077086d094e1298dc48a5314a472247e99ffe097c7f547bb86923fa23d8c1151d3d1ebe98d8a888f4f229409a82848f4323a439f88da80671c843ca82ff00651e7601080de833706840cd85128f332af43cc87410e7e2b6a3cccad70e7a2b623cac213042e08923c9c68300ee19dc3008783a6761c823bfca9315222a523b8c77101bd1de600b800f01491cbe2fa872e8ee300fc14047178e2e093c12d8f7a8e2f3d141338fa88863084c21847079e5e3b848278e8a8e0740cc754904f1f491b26732810f1d51194e3778c028beb047c08c8e668b5f18042f386348afb15f46ee81171b0515763648e8a87530ea42fa44418086354a1b5c18906d500ce6638032841b47e4100417d8042071406f403382fa00cc1068feb084e2a34567838306f2284c55181fb22f64ce456643e7a6661f52106c4410d26179c34b80332002400c31c8213049a1884319827f04f6428c6e28f971ff608342fe84290bae05f4213841f078e157427c828d159e237c1f38acd0aea49c21f3c73b15a2194c1f3905f22be219c5518aaf14fa16bc38387c48abb04dc06b417d80663fac5678ab706ea1cf455191ef15a1035e0248daf01c6037c7da82a5015624f206ac9591302255c39e89788007035400180d6806700cc349402b8056020a080c065013e066c213403388821c0c9a0932f04fe010c2f382130d2e00cc0808139084d0406239831b01fa028c053842700d201940d081fb098e121c254855d02fa45143f3403388820404381827f0d2e010c9a085e7006604e42628cc7088209fc34b84730bce226c86e87e9157900ce239831b265e028c0348065198e11cc05386350e2e14d43f38ba718be165c0ce80328e2f131c25485530ac61c92381c70300021c5a3aac03318bd1c5e22087030d2e130c851810b02021c5c72a88691ba64094811901d0056035c2eb877110e208423a9c9bf13821cec4de474b9f5e3e9426b8ebc88d31e34234914e8e8f1c7c1718077023238ac72a825908320b9c34283948e7310644dc473584ae10645a0472f9af204741e24703820213e4381841f13420b9c38fc6e31af2043c6c1470382021c0c38bc419156d1c1608c8e648e0739546e98119134113e616e84f88dfb50fc6bc46e3822604646fa410182021a4a335d0f9228a1bf427d860e820304043358101088209fc4b284730d2d1b8605180a70a7605f2080c693020211046d784410d2e04ac370934b05f21a5c26184410bce181ca0e86348dc309ec17c4101888201249bc81010db7037c05982f88db309cc12c8fa88da3095c6e946cf84de3e7a361c4fb0de90e7625c8077277d0a466dd8de31b660c243ed87d70f86428497241cf9bc6374c6d987f11b9d040622080490522038c06f942f002e007401080b30d82093422082130c0e179c993810111de0f8c0e787e9073a08120e7c99d14f21b0c34b8d831b2a25840e746c982263652361c26f252d1b063608ddf04de4082360c27304e2374a148c44100924de407180df002e02cc360869305f64c9c1f182910d651b0611384408d7736ec6f089151b051ace6e98ea320460e5c7e244799faa377c81f83971d5911062208479114a12c44528547088311e47af84411b8a09a47f54689857e40fa335c1350d2d11e622088a50cd61a2423c8f450d5b095c7b6447984c611e2344c6930d0f108c34b467f8cfe36941398f7a8cff099c1328dde8cd7110433586799b4a09bc7b6466b888209941318dd289db203c132824f1b6512c60998efa88831a5c45284ed0882371401f8225016e12c2220c4410d2d151e01f85468c830b9c816444189da089445280b70882378c01f84b1826a037a220c4ed114a110409b81351b2911062768225114a02dc32082a501be00a401f804b1b4a378425886390bb21102320c1910ea200fc31ecda5057e3782311c5f70bfa3ea22ffcfa504161ed43ec830908323e7a24cc42d093117ee1718faa87ef116c1fb44ed8d26229427686968b0b40ec7be811f005e020c22984591e4e40d22bec11f02263aaa2b9c1291dc1) (ReplayFast.packedGroup 6 0x3ff47fd90811026128a148c69702560be206dc4b1005214bc25884ad054a00a445a810b0066013c1268f2701b6049c095838506221f6c84590930ec60a4402c858507963de42518f7681b712c42568029044a036c06c82a50f2a19c41a381350d2e192c3108782868f22d4793810b0066013c12683470d1e0e1418887db21161d8c14880590b0a0f2c74a84251ef10a461488da4870b3d7c6e28ffd1ff611642d643478d2e0e141f28de1068e36921c2cf5f070a3712256c4b1095a1a6c09a8510895b12b46d784ad0092039401486210f2a008405982f90cee1e0a256c4b1005212b4297c7a70d3512b62588225095a02dc3ca80290c4218ac411853f24fa064412682ff07ca14ba29fc0b70ac2192c15185cb05d21c844e792368a5f162c34b4221844211e2288c2890051143e1418028896312c4014822701c512c601d84b089c71ec47fe44b1850200a21a3c5d90d1e11846f18ddb068e082a1b9c55d1df50bfe31e8dc48523082c6ed406580ca41820d0d0bb029500a666380290d261c843ca82fe8077151c45240298f2a1e4c014869708e62044014869708e600ec15c80010e4228f440780a70c6a226c30281a10522010c9a0833706364cbc21382f903360b3c3aa4291800249ac45241a19a3a346c43c4029805206843ca87ea845340046e28fff1ff6075e2e6845b006208a20d0c1a100521c8435b8430834300cc3ca803b00521c840eb81a0844342ec43b41d7906a08920d0c04f120e471c15c40298d26331c01d80291b663e5c0d0868f1f4e047c3ca8a3d06e626ea0d0ccc7034200040148fad0d2e3eac7cb8db3007600cc027872103ae0cdc7cf8ebd031e08843a9898721ba2044288906c844318e408981191d2e38ac484934b1f4a0a942eb90c283af3eac2818b971e89068601d81a08053331c0eb802881af437415c402981ae00a42f387950397072c39040d78522035c01485e700761e54019804f096213e4110841f05ce1b8c1f587528443241c15c89b9102208843a344b180524d2c16780490db50a4606b8029007600cc0278de11ba60a4434783c5096213e437e872f1372109420f82e71b0512c6019804f00924d2c15282cf06121f5c850928f0d750a466f185fd052213e437e941925fe360c1a582e71bb10a469a582a5059e0a4206bc1d701ad127e45684f886e7000415c87210d6e106a0ebc03b03ad035e6e280290076035c1b9841f0d1e3ff46e282f31d3e0454340875286e718043ca8033009e241c15c87210ce64cea06bc0592002400c31c83731ff2035c27c8e4505ce3a7c08687530e56143a1f2c8a50a7e1a5a1c2d0010bb2400c34b812b01ca3a7c15283e526090dce31c872d0a1d00a601d802903af00040d040298076075c0148de106e6107c452822501c6127c9464373914a089405b8033009e26e408f80df01c640ec3478384805300ec0eb81a1083e00ec0d08225114a0004946802906e6038c24fc2e9070b2294025852e86e7369431e85d9208e1ef4438865a83af08944528dc51fd6068420f84270e4240047af85d90066013c0eb928d026e03d20ebc02f0022011c762818f04461ecc3dc83730fea3fa41c286a3073e1e8a0d0c03301a7013c5a040ad82663cc2034c1d704b609646ef403b807601a40d080ad0d3604e477040ad834200ec034849f26820a940218f97021600cc02784b11c56138c6638e2b1f5629b427c9341054a179c43193f30c6a245c7d284531d2e00dc23e80ad01a5138e085812f22da3a5c7d280ad061a00dc96b44b182663b8224fc8a51e8a04cca0441a180d2054e7cb86cf1b6501a6368803b0066013c425806904b6095c8108f6d20464d040d0800102a50686152810b059e049c7e28ea302b74cc448a415390c604e478c406980d2107c2138133027213e407ac2e90d2d034e84a80d280d312c443181391df500ee35681a1093e36cc0218ced19d63e5c7d587951f3e09c47d485e726820a9401d86e70c5e029c05186e101ea006c379914525823ebc31b85d50caa21ac43f90d30d5e1a7c3a583311f3900ee39086ad0342127c6d98f9f1f2e09c47d4803b0086040419b8ebd06664d041528f971f561e5401989cf0d8e054c0f092c102b63e942eb806909f238ac48b8e970cb602b4087854280d30a9402182cf0f3a3e4c82c8867214224545d48e96807700ec4128ebc80774d0415285e71f5601a4167886f1f2629b431d93f30c6a3e94229803a80d3179c0218ced19d6218c23980a70146226c77080690335127e0d086cf1f2d0686356849f03421b44271825b04ae010c2138d371a72408431780a70dc203d40ce86f303c24b042d7cec9204e135c80e44e39a3634743688043084e3fac12f8fff0c5e029c37080f5033a1bcc0f092c1225d068624f86ad0da2138c2d7825b04ae408427c80430202179c9a082a5265e00cc027841f084e39548118d37122e3a8c08783e9061a08043ed81a121261f9c229846d08fa40722d7ce450fd240042f3934111020a9453693f30c6a3fec22985d721a211f2271c49f0da21ab42d7825b04ae408402181012696179c15282cf265e107c21390231a6e3f1431d83e9040206840ce8b7f0fce3b249f98453203a00ee2eb803b09c6195a2d7c7e920024d2c1678fb50c760a942f38043084e3fac2d78a6d27e618d47fd84530bae195c433886b2142))) (q (q (ReplayFast.packedGroup 6 0x47f417f94388797013c3d7439786220b5c01483958cca038a1c2c61d25da454a1b9c7171f2e4aa47ff425384a613b47cb431180520be43328191220a02cc188812722ed0c46129823f1e890bfe4858741121d08462eb82c5021e0844855830c8347079423981a284db0824092c1251df508963608fff1fd609d46e240338cfe3d7c6e2826d1ffd00a6014822500660bbc20f42258066000411242b385da107a112c02900664cf401982250d2600a413d84f90092493c1cb42258052089499e8032846b371474f8feb1ff63ffc37782b2839745149714033805200cc1728225108200a40198215039505f62be84e31b8900ce01486930d2e05f427c88a50bce0c4401984c30052229413d86070bce0dca0d1c27b0c0e179c31a93210272240487d8337019d00ce01484f9114a0b8c019804f03ca073c0d141e584f611cc02191988347331c40e417d82fa1a5c11a812b026e071401486930846118430383850e42273c6d780b7042a0b840f287ad049a06443f182ff0346145c3f8438580521a4c34b8a3d0c0e08d42618373998e18d211ac23502fa00a43498a3d06230b8c07e821505c21a1211ac17d016e00a43498697084612ac3038033042a08d4318863301aa1c8457780df0d52154c2bb84c7008e0b8c25491f904120dcc1c242358d2628f40be80290066013c349869705c603f405b84230c0e0854071867501be0a7499380471006172c268823506e60824102817f0b0e118c8768634846b27ac4f787210d620c420bec0290d261a5c3038215044a09ec2f3817d038a130c11a863482fb1a4c014822504f601242f3839502fa181c10a871126da19d49934395844a012494786930052089413d85e700921a5c21186070066013c10a80fd05f60e541b9820507f60e5ea259326872b27ac4f7823506231cec4f6423984063cc211acaef034a259c21b41d784d6408a06dc91f20ad00ee22991da8053331c06d8fab1f2e00cc0278029049a00ec11a84f91c560b140eb8fa90b9a3e7c48b86ef1d2e438c3ed87d9211e2154968861483af3eac7cb8e2b058a2294019804f049a09fc6d9811903ad08d601d80db1f5600cc0278029049a08d411c869b0d2604d414193c5083e0bcc7cb8f93055a3a5c3ff89148473036c7cb8029049a09fc7a28503083e08e423085fe846b036c6d9803b1f563e5c014824d0502109c20f8235026e04a434b8e97072e0ba47c942358052012406d8fab1f2e09349e28f93072e4a3c74b403b81b600cc0278029046a00ec452827f1f52194c7cf403b81b63eac7cb8033009e00a4126803b1f5217342878daf1f260ab431d90c2807708d401f80db1f563e5c019804f0052093413f862b0c663d1428185d90076042c87b843d007a3e9201dc029046a09fc01d423581b636cc7d58f970066013c014824d046a38ac08c82c503af0c443ec885503ad08d601480db1b660a040248235016615cc06f423581b63eac7cb8029049a3a5c1cb8daf1f25075e32c859f0cb5036e0eb800101b508861f4820081eb0ba434940db81ea1a4c06d84f9106a075a0e7c71f0a5103d606d84f901ea245c0eb40f5805218cc0eb80db114a107c13f84f90066013c12690a304421c7c11a83110fb61f0c06d8029114a075c20f84f90066013c07a868f04fe073a11ac71f061e1f6c3e182e9072908868008dc51c8a3a7c02c810d04421a3c263823520050ef6099926a86af43149cf423981ea0892114c18f1d9508868008ffd1ff6021c1de41d7806600a412680db09f22294110810b116a08e437386310f361a4c85181d7027204bc77d83cb045240fc757892d206908a6162870683af042c11482eb03ad0d1e2e886148473088408580db114a00cc0278029049a08e413f869b027204bc1ab83cb0e0e013c43482c50ca640fa11cc02904720a220ebc1d7009e0d1c3818311006e1f6c3ec87630ed60f94015845b27be3ab21f2cddf0912360a1a3c6fd058a40fc49b903483af39a47358d7903ae3992148d0c5068d08e601480db0442229424f868f038a0a440858033009e093418787db0f860e540e7c24d0e420ccc0e78059273e08e48214395868e1bf4162939f20850d1e6bc939f1cd90a464528033009e1e547f5881f0e420e549b683330f762f02110c0db005208841488346870b013c4f5898913f205646904291914a09341c291e10be21a4c27c864b0066013c3ca829112aa4512148d11105210e1634984f90d360bac1c243cb9cd239ac6fa929f0b9a1e5a1c2c8a50066013c96e835713d21b241c0810f1d5a194c75143819cd237d494f892c86af3fac3298ffe868f0884288429189f21a4c325869b0066013c3ca84c712aa19ea110c0db00522294113802901b6229413f8633006609340c882210d1e06ac2638e6b1af239b411ac48d0c72159a110c8a504fe00cc02788510e5e27a206dc033009e00a412684b1021622d425682a501b60b3c85182350d360e0409a822908f208848278d82846b00a425888b5095a036c85182cf054a042c019804f049a09fc11a81291df60c443ed87d90f8621541488f3100b208e697b8238852337846dd8ddb0c760d5a11ac4b1095a036c167802905221a3c13f88b521460a940858033009e09343908333068e1acc18887db0fae1f0c85086bb00b208e411a859d0b4a0d248619016868f40046e28e9f1f6a) (ReplayFast.packedGroup 6 0xa4003868b00d20a1417f403b807600a400386430d1a086433e81b7842611e487c87c8807700a4003868b050600ea0c0c181036d0a461538fd0843310b4217839880bf017c6fa403b8052001c3458218800f00a400381250075076e10b82e72525066e74f81111ff9049610b83e5232610bc173849880bf391408b8e668077017c8da803b000211e201dc05f0076076c092800700520b442f68649042e107ca0b80210336001c01482d1051209349e2869925ba107c173826d0322126c0148649083e505c0108289084e0b9c10b809d277a46bc26381e10a92419c225933b208216ba092c1db049a001c014803b00be085c9e2847901960054021805116fa08240928e0d1b2a3cbc77083bf1e5509b671583811cc9076e003802900760b442f68231001e4d0c91c805f0076001c01482d10bda08c40218069002a076a0e5c01724c900ee02f8283007507060e087f08077017c1b980290cca198c0038649042e09b4000803b0522124c01081cb280d0a4601480010cca0b5c4dd403b84da000402f83730d3200a4332819105ee31441a88291247200a40038649054620dc3a9819100be00a40038649186a0a8c84382e7001e501ca06810108ca14e4289835b0efe033401d429180be0dcc3a9802905ae001a136c05f04330dcc17f41db8052001c02f82b9042e0e5498c86630c92451441786f50a7609b20cdc66b0ded022e16885e10c92085c318861d228a08c42e590f9001e13649a1405f800e00a4045940b0d22205c02f80011b5e04f40a180fb042e080ca0f847880bf00a4045800705a2502c0cd805f086d066e014800701160b443488817278a066c202940b068e06440ed824d05220d9c99241db80be1d4a0cdd40b0d220d1c0cd863108c5066e16885e10c92085c118800f268611e430e854d0b95022e01486650115048608e810f1d55022e0148691102e0d5409080070c92085c04586210c66245c20f9417002e003c00e844d08a200040148649083e505c00780170322313462882170bc2172c11d8427014206741a0819a811706440148691102e0d5409080070c92085c000848918a20d440ed88010052064432485e1000212241a88c5121aa085c1d7846708ea4efc04a808b0d6a040428986a104320c440f0877f0ea603340308d291c190c46352848d0a92078437584d70622067476443af800218d444d940d0c0a066c3a141db80021a4440b8649042e501c0538743282e4d0c2338475277e080417e870f250e076c87483ae87b30e9417e435588f2048400383550052192410b85e10d22205c8a2861d0b9618bc318838521f206941ec8557095a00a43328649042e20045c48311025a080c0f4839f0ef20a8a256c0290c92085c404448d9c8a38ac1278e1a891302dc8bb4351998a346c15e8c5e824300a433280070242094c014869106aa192421b8351027a02f42494437886e00a216bc2d7083d10de348863101c610ce1a389ba86ab18c417f4121850204821a3c34706aa3ff42fa8ddc86ab046c08e8dc486a3425c626862d02520bf2090c02904a61a4409080010cca1d4c0c882f70efe03341a3ce450bea35e217bc00107290b5e3248c4d282e02f40e7412184a60a0415c403b9c8a39b47158e55068e394c1a8885a800f00ec8da802905ae00ec00382f70bda084c13f93410cc2109c090812d05f104863488817228a46748dc8626800f0bdc000803b236a00a416b82f7007632dc47e8691093e205c20282130cba20c433280cb25da1e344fc8191009a44bc0308007055604821a6c6310c5e028a065c5ed0cca4814118406980d2032c7cb42f7807646d401d91fd00520b5c31886652682017c17f41c58eaa346a0a9c28911f9032e03480ca82433e4c12b8fc481971b646d9403b838a10dc0e28001007501866fe8e6509ae39ba003c30f0fb61f0c00382ab0e6d017e36881528077071417b82d70912010c03a83550d3212ac12684ad080a00a433292dd0322123417c80e90962216c42e8861108e42fc40a87f5108a1f7c187805f0556032c7e88fd51f8a17445d78433031a00ea02fcc611cda38ac62e81211cd2395497e80610eb21e0494f8baf00be0d343a2852109e912c61a382ab1fb23f447ea8fc50c46174487943479cda39947348623253e0d1a246ce451ffe3fac377854889130d5414482f686ab0bdc12684ad038a101401482d704fe18cc348849f0cca428c0c88355061e1f6c3e19325000e0d9e55085490e7607c21aacdc51ffa271c7fd42f786ce00a416b82f9095a07142f68665032208c4006800f008612243a9877f05ee0fa406681091c8a12341aa448980d2214c2448f9286ab39b47158e331af218fc1aa449f8e5e3714722811b1ff90d9e014869105ae12b433281912682127c3a9877f0e5e0d9a24fc49f032112b601482d709470b5407141c580520b5c1098479094607141f244a380520b5c23c82f90426199486e8191146a01dc0838205092d0a4672282911c55127e368882b107212261558f9688f31e64027881e88c720740278798884b04d434c42d7884a098416b82f9024e0a0221bc3eb05ed109616b826105f202cc3b843978d86183a16bc39704c20b5c2a582f887cb28d486e43cb8cca00a21cbc029072a0982188d4091dad0bfe1e58b4085af00a417c831105ae0e5c0e2812b0d32178432e8b410796)) (q (ReplayFast.packedGroup 6 0x2540d44157a29e078203cc079060a01f45084079831a01e418241538886148c2bf81770d9a1514416407380e6248a038caf900e101ce3758072826344dc981836a824b146c0ac8192824305c40ab802682032774027899a81af26b40278992819f279c027899e819705bc48d40999e121bb47814085831a22141bb8bc280e301c45888bc480e3231c038407382e606c42b881592266462a038cb0515f501be190836880bf045c08e8d6c8077046c6f94033910a10e2014c45d25b6107200cc4530c69001e0198007003200a4171803b04c200fc0598127147100ee02f8029036e00ce003801905e200cc9d78247005201c410a803b01aa01ca01dc007006600a402f803b11fa006417180710cca0644071812901f606b413640338052017c01d88fd000e006417682e300e20bc4036821527324c9c2d885bf0c1600cc34280d7106219942ad819100de0484042403b800e006417182f104c200ec12393af005201c404c80150196035204cc007042a00a4039c45504ed00ee0148019000e0b8c13085ed042a0bb402f93990b7e1a14036932700e2017c0148665007501a6405806880bf0064003802905c6017c039827904c200fc68a40738032001c17882ed00e201cc8c9847880e701cc318828a80e708640034071800e0acc00c405f800e0064159920501fe01dc1788290803300a4003821500be00640678478803302640148395000e00640398099005201c403385ed0882010c99b9199020214e4213932f249e34a40e2935e803300a400c809907290066039805f003202640e78625044a1d4a039c00700be026410a802900e609e40678125083e11e2092c66505c2038c1304073800e017c00c8099042a00a43328073019e118c07181ce819f1a0407e83e480e701cc251828a80e7197433281cf03220904126828b0262107c07e869905c20ff4475815280df04947aa845b0469017e8da80198132001c10a80290c0e178413e868b0d2203f400c806f0c6a0bfc02f817d11fa1274990847508ce0bec1b083630cca09dc0c884d118ca144a037c0290d1603f413e85e1000e181c04c82150c5e01bc03380a726420d340678043007e098432482e10b961a8c3e6406f80521a440be80290d1603f40038607042a09dc22a8007042a00a434580fd0bc219741c285570cca064413e82a100320264993800d00de0d0440080cb05c208240f481c080e34cf41304019800e1fbc014827d000e026433280e30d1603f492785e10c0e197410a827709a2090c31a86b5034a19943488071264e003400b801900de08c447182610a724d0c3a180730401090e10a924f070a01c4993854f00de090c24d427d8132001c10a802904fa0bcc34586910c6203f40be82ff87ca118a179c00704fa09ec04c8029083e0b841f582610d2218c4319817d0cca0c4c0c88235037227f4092845913ea1cec4f941258506371204cc2f30ce200a4092809911fa001c10a82ff06221a6409a803307ca0ae2188c029024a001c303867101320854332827708aa0c4217fc2f30ce200a4003821507ca0bcc0148125013223f41958699026a00cc17f809905e61fdc34c432b85e619c401481250132001c150c5e10c0e0854332865d21f209dc0d291450d4e0954993832b06b20a8215cc00105710c4612a932681330c4407e8007042a00a41f28001013246d423c403b800e085401485ed0462010c11282b907da197401d409987960644000831101fa049400382150052181c348813d027e4d04990826106a231442f086491006172c1aa8635013211d42338b7704050d562f086491006200488892ed0ef20cac9a1416582ca2c921a0c261032208c4848800d00864c9c11281528623049400380290d1a04f417281b704c104961798007024a0c4413e8424862300a433882f3024a0c441458699009204dc21380cb05210c4617986710c620004148c007042a00a41f28478850736ec1538da4846b3ddc1488ffa824b0f2c1798671000e000411a827904fa00a40c88125220908d601482f3079600040c88671049a042c09e869109860a2c8518153024b04940148649000e0854120828282a708d40a9831106821bbc20c87750ba2186430a845b0bee378a188c3111cc90d068128e5519863f12188d03719863f42179c6810052001c10a86090ce20bbc20f86430d160a0e01d847884db080c427421984f646d201dd0f90ded001e01d8681000d06de2f680430cca08c202fc05f08e6073a0cdc55516d1048629b93ec80d340e46ee845b206100ee01486650075017e02f8121033500ee01d8007083e0bcc01d8007083e0ba401480070d1a086414180690086032c01d8001036e17b411881910d16190c33e841f07d2109c126802904260ff499d878d0402078413693bd225e0aac2a482d7a0823f12141c029000e06440db91050d160dcc034803b0506000401486630d1a0bac10c821703221a2c32182d7228a4b8c053867d21f2439a16bc7530efe033402f42d18556399a0a9cfd5055639a2034c2d10052001c346868b0076054c24f8069051200048da875285a3001c014868b050a01a401d868d000210cc0dbc03b0002038a042cb3f16a21cfc5a7403b80521994003868300ee19f401d82eb0052190c0db82d1042617b40218231010a11e2168c4cd04c106de003868300ee19f40148643036e) (ReplayFast.packedGroup 6 0xaa47e5401ba022006c7fa41ef83de3dec3448ffe83df07bc15d82c9202107be7c682c31ec907b61548d9e83bf40447ff82cd1c9507661bc8aa683930474661417185c604ea07ecfbb052e38e2075c21704264c8c11b40d581d616d49574077802a085c9314021802a1c8435f85750a66471200ac0d5002a01dc2c185c7099e17242db857701fa0084384841b123a077c5c58b7481fb01dc34180fd000200548d78427083e0774100401b8dda405200ac0d50036189411a8015009e255200ac01511ce1d0446d401b81aa005401083770036239c39d88e48037035401081552472008c00d819081ab01dc25d83ca8043035400ac42d00ee224400a80210e6608d2010c021002a01dc9f1895b009e23a2010c0150e7e255200ac0230042064400a80770b861a0c0b88817097608043a18496804b0b7c0e44015804a00542134025802a4404215853b00ee160c1ee8235004a07b402788f5126607bc4ad921920fe21340ec826c83df4f8c03b41ed802a440411a807711b61cfc9f188e8804b00548808235082a009200ac015082a07bc0f68235004b090c3d04015888a0f540fd802303220054472801b84fa253a00ac42b258a078429d80770b060f7400a80250042006c0aa88a911aa234446c88d702ee06d40e984b303b225721eac73304090f2e3418816879346bc0aa43bf853e0f2216bc2c3055a0b5a1d7c04f15910e7656f804f14e50dc697987fc81c7038c8e64367855237e426b8e34867f0b0415a8ebf09ae3eda16fc89d05521fca16ec2dd05760b2478242dd9da20b0c76d422d9c0e383415d8e00844f3be41398d92835f47343a886e4804700040114103803a4ab447840f781fe03da011d41d0046040c6848427083e48fc0fa83c70d521b1c50a4103a47e0b7c35b839d225a107c3328a31044e1a4c34b8371045903a64d281551401008e92781031192157c91f86c703c219942ba92751a12008c21381f512320e7435b86a9225a107c0d7932f1462089c34986970c6a18442c884bb16fe05bc07481d1151a2b8c8878a2883a326a44ca83f9130d03a60f083c7075e03a40e8896914390746530875714d207441bc8a4481d303a45558aa306f2284c1b3833f05ba29ea1d7c19712d2262a081c625073a48fc35b86c7225a107c33281af05be493c1ff8a310d261a5c1b883af044e18d43a9877f0c0a05540818ae516762cd45a7942b16b5089e33282df247e1adc8968a310d26089c96a862120d61fec3e543afa25a48fc35b82df0cca28c4349869706e20e7420f824d045b18d430284c702070b7c91f86b7225a28c408184a905ce08b21cec5530ac6499a116c66520d613e411680de86e328c4332861f09720e7403b870d053a259c1b843ad95ee1ba44e443999fd61bbc7ff439595061e3c53f437791d205544c043758abe15645bf81a486e3069494441a98d521b1c0d44197930a264c4d38999133e29d41bb807f0a4a065c3c883df20fe47ac4cd436984be3b7219fc51909921bc44439171159107464978a4503a21bc453341d1910e41fc90c8a1c81d3269c55a8adb14322a0c56381d10c260cfc074937515a50d9e5068ab5133629dc55685270d9605cc30987b717090d3655a87bf15650b7e00f801301be4c8a16ed1eb02e649ea0a9c0eb02a507de9ef81f7063106ce1628ffc82ab18941a6815503c2090c2c4924f2472107c1e382df036609f40c8866514924bc416e873b182e2f4c341892485bb4bc428a84c9184615bc60a8bd10d0624fc16e869685bf2f9c39d8be885bb12ac95f422f85be0b7411787ca869b48e41a642458cce08bc1168a310b960bcc14e85dd05ba09148b94155a47218940aa834d00020dc20aac1e10a2a15bc2c48367000244b41b4917b220e0f1c13e8191247e199435486b713aa445c0bb87a90ada186c25584db0d2e0554586841a86d344b40008367069a078428a856f0b1209f40c8923f0cca107c35486b7078e493c1b4911702ee1ea42b6861b0956136c34b8155161a28c21b3c34d048600044d8873b0c4a26ca1aac6a914550d361a6832f90321af44e18cc72372507490281630da60cbc1aa434d84861624265424384862e2c1ca424386ea0d9c027834d0b12090a1cac04f06ce0e54602434d869a11141ba8367072a013c2248be0872b0e541b3804f0e76300c222834c872b1cac1ba8367069a162402789471292507c5ef43858d7a368a0efc07711f2077c07e43818a76100c8c1437da756001a1bad1a706ce16241ba86e708f10dd61b38589000e4eac0278367283a300a1b9c80705bd0dc63c289e286d3276439d89da86cf0fa41a681ed08410d5695985ed10410d361ff834d234e1624a0e8478869b469c1ff858908f216241a683ff02e20fd40f1939b09fe468a1a6c04f07fe2e0c2c4800707762f6a1a0c04f178247b4601432b8e12459a0d0c25b034102161be8084862309cc1fb430788d2428a17fc279088105c62e483ac820b05c4082411b8236271a179c0fd11dd0ace5278a5282fb013c0be42a18e32487a148d1052686473213ec3bb000d025629c809484db27a41838bf68487469c5ef423591ca013c4ab406f8dba01ba10cc17f02c60c7c9f241e98c121a620e0cec72016135c80a41b787aa1f120d6c27104ae3b8a0d4c90303c1064e84382e7095105f6282837106ea2a4a04ac17f02ce)))) (q (q (q (ReplayFast.packedGroup 6 0x4952004d0a10fc20c5418b80090b520a52276c0591ba24e7a1d9c3eb0765138e3108ea089c3017c3b683c489b730a4615856889b3348c692856880bf1db402f43bf8c020efa26bc9eb04862672267c2eb027d029622980a4899b4b8483c4111822e04446ba4115822a133201dcdf7023e00ea228cf011c1e043c74643c38cba11421e0c3c3009e0f02266c76d1bee043472443298652009a14dc29b17ba2aea265c1bb07ea4972264c5e70d290a963109360832f0a940cb437d854a15aa071c2a501c50a461528290835f0a940d74373854a0df20c8c3730321091612281908047008c0c84193854a064a261c2a522ed0486090819089730a942bc44b3854a4cda258c2a5269112b615291d883ab0a940ea44a3854a379a24ec2a51045126e1528a2e84ab0a9412a4497854a1402246c2a50999039e15280e689130a949a140dd854a0372243c2a5147d11fe152899688870a94a0b4431854a19321f6d25f03210f86464819087374d9c0c84287854a0a1a1cac2a50ea10bce179819086f30fb40c84371854a4d021a6c2a526950bd6621819085ab0a948f142d3854a1f8a167c2a521210b2e152908684db09b40c842b985aa0642157c2cf03210a8e1698190853b0a740c8429b854a4152146c29b032108c6152823084d7197c0c840e5854a0392117c2a50545036606c8190844b1b1c23f41f1845e06420ecc3ef2569074e22186fa836f05740db82a9054e33120dbcd1b055e32f20b6c2c31cf5031e06381d3004606440db82c70582004431281f1057205b448c81d9101a36820f8c0c703a6008c0c886251a1205b63bf80cd0911031e06380eb0022008c0c891cd220a192435f8443237200440118191018e473435f80eb07364414324841f282e0074007816d0d7a0d0a0e9d24f0022074c1f0802303220044063933d2209074e01181910022031c882933d004606440db82c700220b040639105239a192407581d303e20004348862f082a3d8c35a8023032206dc16382c10022031c88291cd0c92189420f8f5d282e02f47498111092507c60118191036e0b1c00882c11e82008c0c881b7058e0b0400880c7239a44143248001083e3d74a0b825d281a36820e9c023032206dc163801105823d046848b9f1232029c6d0825d1eb906de01181910022031c0e981b7249e3fac7af826904d609446e292b926423e5a0dbd24f036e2e7c00341b7a472008c0c88011018e441414880bd239a0d441469347000e34242ba9427280e039c0e78701136a26a40db89b683a7008c0c882bd0022001c6848b9f03e2074c33c41f1804606440038b9f03e203344dd41f18aea34240118191057a00444ca81191b4a45ac05341d9973e34240e9c919014d074670382c31c2506d60da8e41055238ba0dac2c1056a3ec202dc05b02df0de416082a91ae5016e02d82c1056a076202dc05b055238c40c78df8802318940b7923900460b2c2f88231001e15d40088197a6861542008c57522d6109c0fd92390c4a0ffc000841f00460b2c36381e10be208c4008800f001a4d2499b86b7066e1aa4109819109f209dc9278431031606d417681090976074c24f81d1032e20e46b089ab0ef5074e0e982c1055238c46fc8d73031e09bc51441d386f2074c15a877b03b33ecc0c78ebe83a7123445f8e42836b109c0fd85810046064417c86070d3208942c8860d02ba0aa415a8c5682df008c16585f1266e0cdc1ff8001084e08048fc80072472107c1e386c703c208c400793490d7a1adc0c8833f05ea4d0c15182e7143e21a434b924f090e12ac24c84c7060241b40f8816f072a0d340da81d303b2120a17ac00100460b2c2f89349266e1b1c35e83330d6e0cdc10984f90cba0bd413b433f8046064419f8a250efd0bd6011819105ea181c1b8837908be09d49da445f9c960ad47dd437185820aa471882711c710bd6011819108be10541b884990602008c0c881f105ea0de624b8d7483e3008c0c88155077607c45f88bbb06f2390a24cc023032203a499283bb0f11089611281cf03a1125e15a8db8892703a49928155137a0de44eb448d80b628a2165c0232122064439085ed11fa08c4410800f009a0b2c20f81e100c20e7c9a1448397e20eec56b4367a0461bb481f433f84020f243bf41c18906070416082c31cea39fc26b8dfe80c3258c19f912f00c20aac76084d71fa107060e082cd12710cfe19f836712710ae65cf82b88037006c8c382b7277614347f5448985721d4a241d12f00c20b14765903509ae4112234d03b1ef20afc7fe4463a5b6088a16ec2dd1e623b5c15f8efa877f192c11b4015802a0efa1bac01506e908be00a822e848b00541224131802a04c2090c0150241022e00a808a83b700540ed4451802a120a1f2c01507c90dae00a836a88170054205444d802a13c21e8c01507a1041600a8104889300544004443802a4512220c01509c110de00a880284ef005413b4433802a49f21e6c015079910be00a933a885b005438a442b802a5092212c015283d108600a8728873700541cd441b802a4f5220ac015277d0ff600a88f287ef005492843ed802a48a20c4c015031102ee00a80ba87d700543a64185802a06120d2c01503490f7600a919087ab005487c43cb802a46121bbc01522dd0b7e00a8710852f0054839426d802a199a11bc0150b95009e00a8026846b) (ReplayFast.packedGroup 6 0x16c321803b05ee008410992f503c21e34030867d085d016e01182f7004201ec213803b02d20ea41268405083e066c0e081dd0d220e640c985f700b605bc96e813903fa174430a88610fea0e2c0c6822080b7008c1d4840500ea08040da828112c60cdc02d838b0ff2211c30c845308b6428c0fe42818b9e361434f886510b9080601184050666258c6c288610fea0cc402d838a83bb00ec0b482130d3218840ee86b504ed035606a8e2683bb008c17b8021083e066c01d842702d249e485181fd0d3218841b8863103820ea412680e98046084c32e800104ee1a7414089630bb61bac20280e902220774100818d0d56168c1c54281842610ba0e0c03b02d2084c0e086990c4219742ba823b885e10e20e0c0f50b12066c17b8021004601ec0b4824d0076101434884bf0326428c2fb81c103fb14f41548e34838317440e0407b80f638f20e0c1c10c29066e17b80210046109c0b4824d0076101473680070b1207f407a819b0d2212fc0c990a31cca174484281c190c221143a2419b81ea008c34c863106e2127c4fe41939c7207047344169802200ea06ace29055238aa03dce4f055239b201dc2f704c200861ff803b01ea109c0fe802300f615242998649004101ee01d864900f614cc010c21700422a741ea407b807603d4213803b03f607f43248217004615d403d91410e4605a4244870b0bda004400b800f046e246405084e280f7109c01d81fb03fa246407f8acf0d5201ec4d88193131d01ee58b81b114ce302c60a807b095e03520c9c3f90d8e07820b4c575004645042449437084e07ec0cd409da64a05544fd403b800e00ec32480230022109c0008201235e107c1cb80bd042e112431282f705d20f7c170849904760dc404e8699098e064c225842f02d2152416083ac82d300440118217089205a424183c9159d08ee1448691022105a610b8371013a1a640ab84c7085e112c0c9403b8c4a0a0437382f7004605d462880010c92085c20f81690dde0f8c1cb92b9002e003c05e80c301821a4438d871d100a15a4268823b082a188405180c7092600ec26d428185ee008c6288427000208043248217083e001c1cb80c3018205a4224871b0e3a15242b4819f98ae0aec6274169883e0e5c06180bd07c6008c17b800702ea109c0008201068606740cf833b02d20e7c170835b05021be4063849306520cfa0bac3c502ea0b1c1608f5c878b390c72a82bb1c310cf67fe82c71ec50c1e15d8e1c85a33f4c1688ffc83db031415d81ed1b410be613a883e83eb10c42b4404d8bda0134118419ba55a0d0a07ac0f5084d055e0ab8e7d0dd639720abc6e91481046e3098dca81eb07f4011849503ea07ec20f80f524720f8c19e826107320dc4348830702ae066c354833702360be41e28a5100b632aa1e2c2610776127c4d5898a85f312541d4826106e20be44cc8a0b00b6127a17cc37b1425046e24a826106e21dec83e805b1356127c08d899906f63faa0cdc49507321a448a78261060e1a2c2f6806125564ab4026823104f60be408483c503350ea67188e430552395219ec41f07c603d40fe8023092a07ec07f864f072e0cf434883a90bda17a44e843a9883e03d41cb81fb03fa008c1f180ff0c9e0cf425f81cb05c21a44144858f001e48e424a85810462031c95c89d10dde1c6c62d80e6867b030400e914f255a0f3438d83a906790f362ba8af30f49046e1558fc51fa23f4c6dd826f02350e661cc83cd05820ad422f86ef1f650e661cc84e505564a747ea43cd879a390c1548e30879b140c37781c18552392a07ac41f03fa008c24a84f901ea07f4011849509f2229420f80eb03f60c1c2f3848503c20ba434b858f0a0a0f3400792ad04620704310842e8a0b03ac22145038dde38e2222d04120421ba481343978c920f32086c2c71d2604346d041eb83d610e430e867d03ce0e5a0f5c6b10d720d9451881ea888716ec22144398e4610e439044438b820d920ecc75b03b10e5e36b839683a7368c0e94015842e00520a9c4af02a50f766d183dc865f111419743bf842e0efa1e6c44300450ee619183cc852b096c1dc410587de0412083c4bb020e0a52280c73d09e2042c0278acf09eb1af444c8021092a03aa278c04f09e214cc27a88a70aea008435886b9153a0d9227acec309e10a56341829489e31cf4270c04f159d10e6385827686cb09dc15bc1a50e4905f613681f0818b03146d0408582ba021415482b71a4d021668d82ad1aad01e60858123009e01e2019c43902fa00cc0428a5e86530c04413422d845a371a0f4cbfb009e2b120ecc3ef06ca076419483aa83cf181c0f441238246079a264c06300ed114622884c91be2047474244c9822e2882237c46f1e023a340898d98878b13ec3d2411180760f1427081111b01017e01d834f0222017c6c040ff89761a0c07f8294822b1324807403b822a00ea253c4f109ea129c6d044f5857e0b0c6d244f19b9a36b415d8de089930b247b144a785923712250c2bb1f0908b615d8da682d70aec7c140ff894e03fc250810705ce05ac116841f03fd08b624a81bf899208b416081be82d723b40fd816a899308b477d82c71da1129e34184bb0f3e1a5a250c0bd0d0612ec2508697094b122414744a189761a0c17387a50e1e15d439184fb0666128218bce790586392218ac5ed09910a5625384a509f6)) (q (ReplayFast.packedGroup 6 0x25e7d5802d1bc2042c04b8f7d20020b64452824f09721bfc10540979f5600b46f08029200200f61b880230e6a408a016c83d0052042c016803d08a6025c81a8153207e117404d4153830200ac854409788b2026a016c059006200bc01690351efa3b2c16783312046405c8008349217100f6085805901061d9c41981812076001c2c484b48057453c0034029821609340158f7d114a00a481f862b0c6606048f4903b206a177c01e80971bc2116479881291d5e015c23140978056059a014c02b114a02b430880971d5e00ac45282d9016e40046f0828500520b948218311206a034602580e48053025c757805700563df4126810b0052026e0c0903a812f00ac0d588a4805700ac068903e8057026c6f0809709f239ac800824d021618cc13d90a31f5640d40c0903b027a1164175802b208636dc3af40d18136025c27c861105120b8c0c0813c8137025c27c8e6b2002042c04d827904fe428c7d5903f206a03441938eaf05d604bc34a40d1809e3cc409681391d5e034481d412b9d5e04b47984097a00204ac0a98096825704ac0c0c4c5000d04ae095869a82a71064811412ba002408c20c86331e4e40d4811827b1f560dc46f09001049a042c1ab90430d1e40ec003849d08b22e7c51b848514ae4e4c1144097941240040fe824d02163df416c88a5016e06dc81f85d3025643dc01e802f007240d46f08ecb026a025c04d8433024e0ef421d81810b2a054a095c1b7207e0b6445280b7200212e4072812b1bc20a140258eaf05ca40d41889042836f0b644528f7d20020934085862b0c6647a481a85df007a43dc25c8de102563abc02b81b683770c3c9738bb2836f00f42ef810b000e131481d845908c504ae45282d90256224a0d5c1291e61059e05688a482a7041411c414f84ae0d2c5264123808606ac13c85b1046104160118007173e03d424a8e6b01fa1522080c593026e165a07fc101009e268c1f980fe820310140808007076e226402789a301ff1d044d2406ba0d2048c15d82c11c3d011e19b804704c219242f4802118a21c7403d871b01ce0a7c035800d0082053c07f864709d215a41d381bb02a61664084840f008203ac19b86b702ce13d41208105006605d20a9c33704c203ac262944103d61e9409e84fb09fa13fc171836f0d6e11340ba81f50065053e0358041066e011c130802118a21c7403d871b01ce0a7c0a786470ad206ec0df81670405053e19b814f02a612f41ed414f866a132a035c337008e0984324802100f6314438e871b01ce03ac217806b029e112c448801502a5053e0358337008e09843248c510e3a01ec075871b01ce0084217867d053e191c2748569029e0fac0dd824905fa03e40a9c205037d01ae19b804704c219242f48c510e3a01ec075871b01ce10b4010842f0cfa0a7c48c80ff0c8e13a42b483a7029e0fac0dd8249089e0bf407c806b00c61664470840f0c1e4d940e686d7073a070459f8b43178205540a98b46808f1c6c38e8047066e0adc10381b7092d0d6e048880486ab18840d2415d807e02cc0ae40db81b637ba014c02f00510d4627e920e867f012c1ca42b7816e03920d7c1af24fe2292152c57505010a5e2ba82b68517130421e424185120904145822b052e0ee20fac2a50c42079c30740f3a03e3fc41548fc681e30e940fa400581e20014079433d8aca0b2a19dc33b04ca1f4219dcff504d23d9a197c2c11af90b5e16182cd1ae908d62d984b080370b6427c84b1069a17c400d832f05ae08d41b3432fa7760b0c1548fe683273ee415a8e4880b7016c0c9432b86560cbc16082b51dc90cbe2858efa865713bc70341d183a23cc478282c11c25074619582cd03a10cae77d82c51c190ca626786948487283c1218a5c8007175c32b9099000505ee0bd93a2860b13c44d342f789c2300a00ac1bb07ea0c8c00a83b083fb084c10b82d8835709e499a411588d2045416182bb1f15048e19e8e488193055426b882913da45d44598421171601ce0b489dd133a22cc4f584d7135a1cec4f7812313f201cc1dd81ab06f6274c22a80c8835705641aa8b26824727ac39d832b13dd00ee01d81fc819f06ac55b407980f2048c0b480cf009e01fc18242df80920b52140c72504fb1c3c21842218a022b42100cfab1d5e1df481f41dd85be1c4c1bb87308383013c2808a94836b154c28e41a98a76102a0cfc00f046105560aa89ee80f701ec1a882c1058e32f20cdc04f02aa269a0b4c16902aa18944c841699312013c4c2415d80c6009a0aac15d07e205520aec4f102ab27a404ec021013903f61c2842a813b02740118cc70e421aa436389f901fa05542ba91f101ea263c4c189e282ab1b1c0aa89f900462634500827d0352278441d92570eba47b44eb40fd934a2afc07a89a4813b46bc684832f0e560272044c089004d03a685383c081ab035462f8c690586315a06ac0d506da346a06ac2c1059a349a063c15d018e317c1548c56818f0ad41558d1a80f7067c1a8405b81fa0ad41558ffe807714f415582c11fa1008601d80c7049a0bdc01082610bda03ac21380230cba0004902841f0a9203d41cc80070d220dc4310863305820ad411b90a30a7a3ecc35a80e88077008417b80230076016c345841f03260ea403d83370662258c2e781690d3e434c43d90bf0fc2120417780d482d306d4729407b8046) (ReplayFast.packedGroup 6 0xb3418b403da01e0b0473c4039846a0df201ac0350022008c010800101c500d620f80210e42008c000912d084e1adc24a80e309f20cdc1658a1f05ce1a4c34b827f0c66131c25483e9041900c611b82d3147500be01780350532268402780c900621a34460402f81ea00ba01ac155009e0c12018c03101ea055445983e5053100c60178155105227b2017c62501fa0274502402da40e0222014c6810d2d00160168005208600a4082802f0d020552016c007200200148218029005a378408981191d5e39ac05980df00920bac16c402d806200fc0169001000a410c014868f097e40fc24a92c712ca064475782791f56408c20c81a08063400400290431cd613e408782eb1d5d00b6800903b023a39ac08b8eaf023e4b1c6f04005800a0ed200dc40d029d001600d8de1200200b408c8e6b02263abc0598005009200a406f402d820a4004016802920461ce400d8de1200200b40028669005e1a4c13d83571f5500be81184192001006e082800500622824002802f09f2006c014804305a900c60188fab0036018c800802f1fae18fc27c8005008600a418d83cf08a611ac81f90350ba20b7c14a4031800a084c01784f9003605740318043200200b40148d571ab209e417f91990a7205e4232902326be144c176835f205a0eac7e1840d1671006e0178fd7000a010c01680291d5e02c40188fab04f20bfc8cc81e5031a114c235903f204640d42e8930910b6218485087f52616048c00d8345071100c675790011fae18fc0168005046617f498090eb0f821f1c1b8909f108e40fc811821b208a0cdc1998ecb202e0d240a383190b421bbc100402f805e00d40188faa806b00141578e6b00864004016802904f246640f2845308d640fc81a85d12612211c3ef82db05c63aba018c005005e0abc7359001005a17f40188eaf021e4b4a018c02f006242fc3eb9001204600b4173902d081a0c22018d0010bfa408c0169311260a40b41738eae805f00141b884e6805b408c002802f00924004016824d0cd200a46ab8d5904e209bc12b903f1bc23eac01b82ff2642466417d853902fe119c1b18512805f40040028213005213e40178de1204609c412b903f1f560dc417f93210c0e0b840bf806f03e100b60168de1005f02b4800402d849a001401480630086028c8008031207e11cc126802d200200c481f80050052010c9658063014614e423393f6805b0014126900109f20b8c7d5825b007a40fa002cf7d000a00b401780351bc2018c452824d079e075c81f403584ca4002017c02d000a3df480082d9114a01047d585fd05ce40b40178de101ba242481a820b0f6642fc9889022805f01047d58005114a40047be8029005e4e7c01c87c1006a1ed402c4041800a0b8c16c4039914a40040168f7d273e21b4036403580960b52016cf7d204600b41319000805b00b46f090231efa00a401a8ecb00720b6402080452806015411190450bbe40d496084df09ba06ba022c00505c63eac7be87b3217e015a020c2d91efa00d47658039000a00b46f08063207600a481f85d30bee4ff43dc87bd06861e2c423861708a6115c81a80450bde10fc8ee807709aa06340a2815e806b408c04087b305b200b46f08041000a018c17180771f5605140a8901706921d643e08035213e338a040c00520463df485f82d905c63eac02bd0af0c8100d67be821f044600d42468e6a80ab08747be402da00219a434a800505b217ec4528f7d04ca40ec08f802f09da114c22c90350bca012c015843e800b3df475788a520020b6402a8de1005e0994041903b092200141a987db0fae422c4218a8725bd00168008eaf016e025c81d84910226015c01680811f561d7c3b2877310861f74002866f061e0f4c170902c81073abc80080551bc2044c7be8265005e015c45282d90052020c0c680810ec21ed4036833f00b1020e757900100aa37840898f7d114a0b6405b802902d2020c04bd0230052063c2568eca81074004132850900db1074105903f08c240d202ad001114a3df41da806d00aa019c7d5824f25fa1f043da8083041640d42308d1f207d020e01f82d9016e00a4070406d876a229401f82d9016e3abc80081fd0cd2009c34983cf084609347d59023093a1064a0c4059a06a177c1114037869a0aba018c271204500b612c8059086900a680080371bc2026c81a818100da00c4214802d042a00a408580831d5e04f402b80970d2e0bbc172902d1fae0b64208820f01620d3418683790fb605143a740979bc2015c81a903b08b200c481f847b0d2a09cc5d982ef05ca1a043af902d1fae2d443b980b103760f4c0764083830200dc01681ab012d01b60c0802d00da015401b8de1013640d4018810b20761164800813d04aa020c056c26f2045020e04187650fba0c2a04dc09b0d3616e4056409b830202b402585e5013502b601b802d0302025a04dc02b218d025e27c82e3027900de01b81391e6100de04b802d042a042c34a860721aa4c8481a8345015a39ac45284f9006e010c18a837105c20b8c14e823705e60c7c757869d028a07dc80b4097805a0b9405684f8805b3eac0168de1015a3eac0168de1012e40d486a903f2002096c2fc80290216229416792d30255025e7d58097207e00b46f0900101363abc093812d025e0ca427c409b84b617442fc814b0f8e211c30b84570135))) (q (q (ReplayFast.packedGroup 6 0x1c04b81b30e8202241dd80f48113025c003808703661d040824087835e022410982170171006e3cf8a090c42006c21740698a720042028c4a5033e0a3a018c1e720e1008e32e82d880370b6414e88a505b2006c25380b700a2130a00dc8a5004601d400088a505b202dc072804b0062006c1698a3b022a1164008847b0c520efc34b401b914a0b6405b801b093a0b4c478401b85b2229405b80e5092a01d49b7805700d2025c01a85bb0b66000419d82c305923d741bf838305f209740f78f410c6a0b8c48c8095171a06cc0c7801a80d302dc35e82d30685014609982dc806347ec16191fb05763e1a016c093005900ae803845b2019002e25f8010800b0694251400180020014005855b00560004002800b00a20c4a005c0a9000a000400384c5093601a4005804911fa039431080b50fda1e942c084f70b1a191406a82768017000400380a9098a0014034849b01f6004400580310c42181c06b40318bc2192484b80b70061002e04380c50372002c22c82a71eed02a624a800080a312fc00340058002001424a401b836e038a002c1810d2e000400d82d9000a0b94129805123ce015a028c0b701a1006e00281810002006c45a82ce803701a48f3834c800b060400280010022006c02490a3010e0ab415b800b1b75006e0088001094e045400d845d1e4e07ba00dc4a7000a03fc043400b9fa211647e94001800e000426280cc800302ec008800b000200140aa8021010e11641628e648017000445280cd00a217cc005828b000d002e0058001114a0b3c066813d0c660382005c00121462292000c01b04c2000485180010022006c005805b01da02fc22d80b28003000406684c1000d002e34880018002006c13085ed01d602a400580c7034a187c00840c785a2021c05f8459016735e41558dba80170004345801b05a202a405d8011010e002c12680b308b202fe73282ab1fa1002e05480bb0022021c000801b04c203340758007146e33a489587a500ae002c199811d10fa20e205dc0cd02be15d400340a98036033409e826101d60144851878d02ca03da000c0cd027a006c13085ed018e215c075806900a2428c3c683510a56217c05481a5164a02ec1e580bf000105de04880e68037006c066818102e304f41758698803703342f0801b1b8a35e415e8da50d221a2c045813d03b6378c1738dd90e5a064200dc01b01f600420afd18d000d03ee48c80068037033400d86910279006e00d80cd0d22050c07d800708a607e40c58d9c8037033434882e705d60b8c0858087003611647d2903720520964208835680373e9c81e902b0036407a066c029039e033427c80bd054a001a066c029039e0d1c066826105c6103c06e40cd8052057c06683470d22016c00384bf0022428c076845b0e09057e0148347019a073c1718691000e12fc144806c819b37146bc8303019a03d2076cdc501da3ffa0aacdc5058a35e2067c029019a0884067413b827e1144014411f8276047a093c17105c6047e1588028823b14cc9798032804b009446940ff822a0afc22c8f7681db116c7fd40d784a6015a034c47b00d20042039c621046d016622d8010805f00cc78c4029805e00a40cd8154805303fc5c580ed0052047c0398059012d00a60df815f0702025c0df811d0a3e03b40af91a701ae47bc0938177005106fe02788a713460e043a08096837714c400841079426013c083406d805e01b400840e181c21a52000c00106b505ee000817a836f00041214079800201e2067c001019d0556000815480e700040394033800200ca0d9c001053501c6000807081af000406b41af800211e20d5c00103c506860008944832300044a5418f80020f5a0c5c001232d05a6000901882cf00048d6415f800222ca0aec0010411054e00081fe82a30004461414f800230120a5c00117f9051e0008b0e825700044a941278002274a08fc00113b9047600089ea820f000452c410580022f6a07ac001156d03b6000899c81c7000450d40e185d613e2005c27b0015031606281ed0505037e2ba80010976164c27d81071122166206ec1cd050a015a06ac2130e1615d4217872281a70e6404b40c9831201ba059c16f1af237146dd81c91bc502b60fe835481230004048409d8c5e14dc35e8cc7225a2bb41e1409b84ba09bc7cc409780020bda044c79f0d0243741fb924908021b7c2a98a3d046e0a740ee408392320042005d2270016181c2f382368103000455b834114b101b603e80568047121c16e4011804600440368023009e2374210406d80da008c0278ac680db008c2808011004500a6340910707ca0f1c01484ab0ad9016600083731131008e0008bf6802300443a0873f000e0164000804f11ba2b1c0f48aad076e008a02cc00100221d0439f804f11ba2b1c0f484030daa44b41fe4011800200445fc40578002034c54640418a6213043d2403d8002080c0df4035914a0df416c40238f3e100c3904021808200f40024011809e2b0a000c001004200440718022802300d4008402591fa009201ac41f00ae008427c82e90d26107c02b802109f20f7c01180350456109c9278059003a0a9202cc3df006a008427c802305d207ec1f480590b221a5a02cc0d50b02084c02c801703162dfc14b4059854a13e202bc4950045015616082c50009011616b8dcc808301040d98e668083) (ReplayFast.packedGroup 6 0x41f040058002069413687268003001424a800d000e00140008015005a1924117800f002e00ac48c80a0805702240028015005a160401d802b01fa025c018803500821c2438d80cf02ad0106324822f01820b2c07384d90582319a018c089000a000400a802d0c9208bc018859701fa025c0ce8581007600ac222871b038a039a01ac02d002a00ec04486ef00820b0468b803507590106015802d002a00ec044815718b600d638d8176806314c429a81ca805b00b4015803b01121c8c1cc8046805b00ac13085ed0002010c118803b01d61c34385871b0882034a00ac02b01d60004044870f0092010c00a8017053e0ecc1999140802b001c000802b01d601242f68043046200b4002870f006200540a98649006a01242f68001008608c413c803b005603ac044868d2282458c02e842e806300ec01580050062506c0694035808200ac00280350095010638780410182030c0454041808201242f68001008608c4387802b01d6001401691db002a001401481a108a1010632e8001009217b402182310e1e00ac0758089011a0114020829f0742122a025c2d103260b041548e36809300ac01d92b9000e03f402a40478d7a025a01dc691005600041b8800500d600d60038919012a0042018c15d06550006044800103fa00c439287210e1a1c3c38580350be201cc20d40318002003627c88a503fa022439287210e1609f42f88365001e08c4310841a8003001c00284951232198c112937700220034000800500520224130804d00621c8c13e80bd00be1a44710845b00b204346ba403181d60224010827701be0034130864f00f62464331822526ee00440488005008e1c6c029856901ce025406081bd00d6092434880dc8057001424a400d800a1254015800d042602240108ea104ed00ae0158919000d00ae3318231001e00340028029002200ac35e8057012e0c0403e811a801b084c32e8663000a00a40448691006223f41188111001a003c0108277082a0044015833300760b9c02884cb067a4b0c084403b800205bc036800680570004002802901121c8c13e805700fa05ba010c5bd0d6e10e2002c0890042001401580eb00620014010868b0d2200ac0548089000e16040f981f91232059c8e180df27a213dc303803b025a0dc43bc826102920a4201dc021000e246405481f9000a1a4400880570cba00ac09e8049017a00ec1174049800205bc03f81068077000400280210d22022400391c312324f4430380a903f207cc0c593770022059c01591430092098401d816f0666116408e80f28093008400380df01120014348802b027a02a40fc81f302ce1c3c83b86472286011c00091c312324f4430384ff09ee062c9bb85e11136004402b858101d613a48e880f9008a0dbc029803300960b046e1804908b23fba025ce5b1cb211646bb404988fe026c7f84045853e02d401340418c9202f403b82e7064608ba015c08900420014015821311fa00c632e8621047500ae0488021000a02a409b812900561a2c0228313002204cc04480410c0e18840038057020213dc018870f2092191c1ec81b9018a0acc11f845904b23d82018d0970061010624d80210112197411d402b81be001a002c0210152010409b813300560c4c02585eb0af6071c283844709360224002402b815201040998001026e008423d801100560aa402d8085042e0122042cdbf08ae11746de405b800200ac154847b00220a1c0248fe31fc211646e04049811202dc324827d00b61c8c47e8ea1085d00ae23d8011009202140158dc8810b115c22e8dc6809311ec024801080b711ec008800100b602cc04284591b960aec6d540858942402202dc47b0022000402d808508ba05ac0154085845a000202dc45708b60d3a020c041000d016600082bb058235c2026c059009a0c1c72340599cca3ddc15e8ffa8083010495c84c519d2015604b86ef02e9010600380410022001c02c8001098a05c4851805500b5016600380210bda03ac0548139096633a404b83990c9217b434c928b01aa28c202ac05908ae00ea024d00d1b96116480440458112021a010c089010e012445287210be213e405480890022428c02a8021012602140228231001e065a042c08923e101160448725114a17c4056402188ae116c0108139008a0002024c089013a02a409b808905b20214024809109461c3438581fd0d3601ce2f38073069902d604884d3037a03c419140b39f120aec80640a99112001a053c0fd000d027605b828080b3000404e8059056a36fa04ed0391cee0ad47f14095805212bc06f83af0295022e1e68006810f46340034055810e022c02a8ffa8127077c02a816d1cd1011602282d7065d022e0438055059a402a044c575000d021e7238e750586399202cce711af639dc23d805880f312dc00840618a02001a00ec6dd00860074196836a809b0b041638f60807b3b446c481131d01001e00386bd007a0f74003403d810e001c29686630f3e14ec90286bd0112001c35e80870f3e14ec0268061007a022c37b4061800e1af43289205010e198c32e879f0a7614b427f807902c206ac11780510205013600386bd240a021c29b852d26ee1e7c130804d00c20782044c1d509620d0a043ccc7000d01e60038899092a001c44c920501d6109404e80a70052015c0ae807909d5001e0d78b8b010e)) (q (ReplayFast.packedGroup 6 0x85414b80068013000c00585e7049a00240118e85023e004447e84b1006e11847828ee51dfe18ec05885d72181008e0018607049a0b8c17693990046023418e803080133bec00580030c0e0934990837107da00c4011803728160b840158efd06420022011cefb1dca49dc1c883591df9002e0018607042a09340058ca519463b4477c82691b1e4c840338035004a0b6413080230bc200fc11b84370072009c02d804b008a021a013c02703b20cb493b8030807300fc0bf8189010a016a01ac00b00063b4477c82691b1e00e41718035027500e6211840e8017000c303800b05b2178410a824d007200f40088023046e4c8402c83210139016677482631d9d00f6001800b05b217841268607042a0bb49cc808d00460d7403782368073000c005869105b1002e00182e30016103c09d400b85c600d4008800b012900d600082e505461a1c001401188de01ca005c03d04ca098c6c9400980620e3c01c4003849a3b6400880031df63c0c77c82751b1e002c033803511fa17b470384b3051e3b940578009187a3c1c31f82930fa61dbc9f08eb30662023404982ed013d002677280af00863bec1a2805906660cdc77b92771d6600243b493e080b33be404c84cd012d000e12680031db20164138826f1b36026c47e8e1105820a3c7788011001601a475b8331011a01dc176809f006101a605782c127c21d243b48f3521420bbc9858f3a80b3093476c800311fa026c0088f211c16089c160800b051e016420b830c80b33ba4057824d05821f5c3ec90a10ed621d49f0807706623ad2008c011035a3c8412d8ede80233c0c1b48ef880173b64126806700860214025806900b201ac00880030572002c02c806900e20bb404683330a81002e228800b000d01c6135821300e2025c19983370702023488d82ed013e05ea008ced9008609340338085009601a4035805904263bec77c8ee50022023477e83330722026401883eb054201c478280e910e501c62f681d3012d0046126804300ce02140258ee51e06016417682ef1d0a3c1c05880db1bde3c043e7801121263bfc2e88071057211dc70340719df644e4782406b849a3b6402c828f00063c0c170806a80b312cc2f6805880d7010c0338efb1dfa01ac0bf817905c60482035c1a70eb600c4198807080b3010c03381fd0246074401282e1016e0864013403580063c0c77c82751b1e097c76e824d006a074401282e500be1a5201ac0031e063be413a8d8f049a097c76e80671db2010c3498efb187a0bbc172808d1dfa13e40568ee480073b64126809b014200d4161827104b6089c76f80a300060bc417782e51d12101c02c8ee880071a54792806b00be18e47448e0b25ba3c74001804f0421028e76c824d006a09c4113804304b63b7c0338ca7195202842e6809b058602140258069015216c42de86090c1a3c940bf81790c72455417a80ab01463ba2054c24d006a09c476c822704b63b7c0338043010a012c034824b02fe069c19b90790a82025a01ac09b01420b0c76c81fd1e42104c13782571b363b8c0338043006a092c0548085009605fc03481a707da0cc40b180311e26009c1c9828d1de102a60218f2108260b0c05482ef05ca3cd404684f91de202b61c8835f06ba016c0ec803081531a540548f3a806b010c30486951e7600d4054c06b00be3a3c70892dd04223cda01ac6091e7618e434a85bd0b62019c6578cb1010a012c00880351e6e18342eb817f02f2455417a80ab1de2028e1f3930a81433c8c1388f38813f085415c811f00ce010c38783b2813b023403b803107de0bb49908025013e09bc744809d1e31027e6bf8d95013b03a44934077811a0bb41778025071a49dc049824701160e4c78c8e8b01363ccc13780b10c7e37bc42c87cf0fa61f543f287771092027427c80771c19027679984231e5a124408b866d01de169c44a409b9e3209c47974093812600c493b809d10b209bc04d409d80624c8404e93ad1e5d0276018827101373ba41c98f18812b01b40034093811a0bb4045408d870e0eac018408b85c23b9c743802505de3c5c6f790a10fae3bdc7868f0b08261e1c78980571e1a3bdc2098ee71d0e09bc1318d911da6022c70484f900ef043c34880768117108c47e8f111e2a045c02c403985c63bdc01c808b1e2500e60468ef71e1a0b941708f171e1e102401c408d811a015a01cce871dee00e4704810f00ee068c20740399dee00e484b84231da60b7478a8f110bb218e408b830d145a1f62046cef71b22047c13280391da501c61c78ef700e208f4045c05704e23c2a038c38f1dee0f1c1c382e3071a0854045805704e6099c6c88ed300864cd40c2860b239201c2045c001011609e4157812681173bdc0008ed30ba6022c3da87d908121e1c785408b849a087a044c533000d021e02385128097042c02540858216027a03fc10b19a901ee08581528053050c0144077827e00a2039c141005101b6262802880d704bc014405f826a00a202ec1f30051016e06c80288037000400d4059855a056a012c025065501562e28442807300e41574053800202e2028c721009b00043cf404b88a6028a008c46b002101263178010808f119c008404588ea0042020c46d002100ee2398010806b11c40084031820a013c557402d829e013c568402b83fa07c200ac159020d003e8ba8006801b) (q (ReplayFast.packedGroup 5 0x5e06f814a802b0014027814680270044002818d00f644040034011809a07f400385750e421c9436281a500da29b2007c0070e42006c005400180020e6a002c005012a0014003805d2365001600780a7000a1b1c0284005800e0024002800b8aea0134010912d0835002600f8013260e03aa002c0510c2213cc0f08097000a013c35485e307a205a400d8033002a023a002c3fb000e061c2ba8051225a013402a81fd033210ba001c003000a002412c826f1dbd0026001800500163b72001c005003a00440048053049a000c021801711fa04ec03180070b36504c0528044802f000c2f3824d14da001c2cd91a900320112008c24d00120094001869105b213e42d58011079e017c00b93068023001400e4009800a0024008801d9b1e362c12b8d92802300241268003000a123c01b80111dba380c08c80950051004612c800b84ba3be2004c0050012002c76f8009001636d476a400b800a002c76e82631d99002e12b82511da10026002800b001232746518257194d002e12680032816179c0228089003218041268003008a1a5c003806d0a6a01fa004c24d000600dc02185e70122002c0088009099204ec00e80190c060194003804b00d900761268003006e010c2f3800b00220dc410b829d03510046126807f014a018c04a813a8017000c048824d006e0dc4021940b042e0014020803b0276018c2648009010a002c0a68b7f0022008c00e803280473be47918f1d1c163c7c2eb833908fa013c40d83a28017000c021824d006e00ec09d84c9001201041b8940b042e008c0c180490015008e001800900760104048824d06e200145bf80110016007600e802a8023000c02385130de61c82005c033005e3be47918f1d1d6a382c78f85d703860ce2004c16302f2069a002c003000a4c8422a824d0006002c002802700460024303932100220d6404e8ee908260bbc77a82ed1d06022c1b08363068a0dc402185e7042a08dc31b803108463bbc08b8491061a016c3ed87d702621f94421814527d219b2018c0030c0e002c10a800506e205f2008c0110119009e1b8860700864c8410a803728160b8414680c90055008e1268003001600140088009013a3baa008c3710c0e4c8410a8321063e0d641224005849a000c0058023023e00dc0048005013a3ba41378d8c800b0934001800b0046047c01b88fd002200c42f38607042a0c941998237004e0bbc0da8004804f000c303824d0016008c08f801100620ccc1928037042a179c94280048047004401880030c0e093417182ed22524e62008c00900220b8c176923504de36546c683911b2d0046001811f001609342f388fd0c0e) (ReplayFast.packedGroup 3 0x2001c030804d053200b2000c0f50002020c0034001800a013c0a38001014e000c04b80570c26004403e80070a6a014402780070256025c29180110d8a002c006801701960dd2001c011001201340074001800e15d40088001000a013c03d81510006015c0268051004244b4518801b0d2500060088005031a01ec003804f002a06ec000814b00f2166a000c011000a063403d804f000e051c0b981b1002648743d59147000246fc0f04001800a013c0a38173012e00445c28057031a020409280750001005e003804f002d005600980970022001c0278015032a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31439 : (runProg 6 (evenMask 217) (s31439,get4 s31439 0) p31439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h38 h64 h78 h87 h88 h90 h92 h94 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3599,(R (R Z7656 u88 88) u94 94),(R u1 Z3 1)⟩,⟨(R Z825 u78 78),Z4895,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u87 Z1618 87),(R (R Z5763 u38 38) u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2602 113),(R Z6917 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z162,Z3847,Z162,Z162⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5070 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1889,Z6178,Z1889,Z1889⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7053 u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u87 Z340 87),Z4252,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1213,Z5255,Z1213,Z1213⟩,⟨(R u107 Z2232 107),(R Z6410 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,(R (R Z7337 u16 16) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u107 Z551 107),Z4708,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1432,Z5464,Z1432,Z1432⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6736 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3395,(R Z7459 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3653,(R (R Z7736 u92 92) u94 94),(R u65 Z30 65)⟩,⟨Z906,Z4936,Z906,Z906⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5831 u38 38) u102 102),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u120 Z2661 120),Z6941,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z189,Z3890,Z189,Z189⟩,⟨(R u87 Z1083 87),(R Z5101 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2043,(R Z6244 u16 16),Z2043,Z2043⟩,⟨(R u113 Z2921 113),(R Z7112 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4340 u38 38) u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1284 90),Z5304,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2249 43),(R Z6472 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R Z7357 u16 16) u92 92),(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z609,(R (R (R Z4760 u38 38) u78 78) u102 102),Z609,Z609⟩,⟨Z1504,(R (R Z5487 u38 38) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2492 49),(R Z6781 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3454,(R Z7526 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3721,(R Z7789 u94 94),(R u65 Z63 65)⟩,⟨(R u87 Z969 87),Z4965,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1782 u102 102),(R Z5990 u92 92),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u49 Z2700 49),(R Z6971 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4076,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1109,Z1109⟩,⟨Z2093,(R Z6310 u92 92),Z2093,Z2093⟩,⟨(R u90 Z2988 90),(R Z7218 u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z404 u88 88),Z4504,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5374 u38 38) u102 102),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 Z2299 45),(R Z6550 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3283 64),(R Z7399 u88 88),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4798,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1541 u26 26) u62 62),(R (R Z5664 u38 38) u102 102),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u113 Z2515 113),Z6813,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R Z7576 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z5023,Z999,Z999⟩,⟨Z1862,(R Z6067 u94 94),Z1862,Z1862⟩,⟨(R u126 Z2769 126),(R Z6999 u92 92),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4166 u78 78),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u87 Z1185 87),Z5199,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2201,(R Z6354 u88 88),Z2201,Z2201⟩,⟨(R u107 Z3044 107),(R (R Z7311 u16 16) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z485 u26 26),Z4620,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1403,Z5411,Z1403,Z1403⟩,⟨(R u109 Z2324 109),Z6616,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R Z7427 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z772,Z4854,Z772,Z772⟩,⟨Z1602,Z5716,Z1602,Z1602⟩,⟨(R u113 Z2549 113),(R Z6852 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3553,Z7613,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7668 u88 88),(R u1 Z12 1)⟩,⟨(R Z829 u78 78),(R Z4906 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1627,(R (R Z5791 u38 38) u102 102),Z1627,Z1627⟩,⟨(R u113 Z2614 113),(R Z6921 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z175,Z3859,Z175,Z175⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5078 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1931 109),(R Z6194 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u87 Z2833 87),(R (R Z7058 u16 16) u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z348,Z4280,Z348,Z348⟩,⟨(R (R Z1223 u23 23) u56 56),Z5263,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2236 107),Z6420,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7341 u16 16) u88 88),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4741,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1437 u26 26),Z5468,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨Z2435,(R Z6764 u16 16),Z2435,Z2435⟩,⟨Z3415,Z7474,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3680,(R Z7769 u94 94),Z35⟩,⟨(R u90 Z923 90),(R (R Z4944 u38 38) u102 102),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5954,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u120 Z2666 120),(R Z6947 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z193,(R Z3980 u78 78),Z193,Z193⟩,⟨Z1097,(R Z5135 u78 78),Z1097,Z1097⟩,⟨Z2048,(R (R Z6256 u16 16) u92 92),Z2048,Z2048⟩,⟨Z2946,(R Z7138 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z381,Z4352,Z381,Z381⟩,⟨Z1292,(R (R Z5319 u38 38) u102 102),Z1292,Z1292⟩,⟨(R u107 Z2269 107),(R Z6480 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7362 u16 16) u94 94),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z615 u92 92),Z4768,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1510,Z5494,Z1510,Z1510⟩,⟨(R u49 Z2499 49),Z6787,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3462,(R Z7534 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z981 87),Z4999,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1819 107),Z6010,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2714 113),(R Z6976 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z255,Z4100,Z255,Z255⟩,⟨Z1113,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1113,Z1113⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6318,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,(R (R Z7248 u92 92) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u1 Z423 1),Z4516,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1362,Z5381,Z1362,Z1362⟩,⟨(R u45 Z2309 45),(R Z6562 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3318,(R Z7411 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4805 u38 38) u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1573,Z5679,Z1573,Z1573⟩,⟨(R u113 Z2520 113),(R Z6823 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3510,(R Z7592 u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,(R (R Z5035 u38 38) u102 102),Z1003,Z1003⟩,⟨Z1875,Z6086,Z1875,Z1875⟩,⟨Z2787,(R Z7004 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z300,(R Z4188 u78 78),Z300,Z300⟩,⟨(R u87 Z1189 87),Z5207,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2205,(R Z6364 u92 92),Z2205,Z2205⟩,⟨(R u64 Z3063 64),(R (R Z7322 u16 16) u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4632 u38 38) u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1409 u92 92),Z5445,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2328 109),Z6662,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3372,(R Z7431 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z776,(R (R Z4860 u38 38) u102 102),Z776,Z776⟩,⟨(R u87 Z1606 87),(R (R Z5731 u38 38) u102 102),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2553 113),Z6869,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3560,(R (R Z7634 u88 88) u94 94),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7678 u88 88),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4912 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1634 64),Z5810,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2628,(R Z6927 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z179,Z3866,Z179,Z179⟩,⟨(R Z1064 u23 23),(R Z5083 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2006,Z6210,Z2006,Z2006⟩,⟨(R u120 Z2878 120),Z7069,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z357,Z4310,Z357,Z357⟩,⟨(R Z1227 u56 56),Z5276,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2240 107),Z6438,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3143 109),(R Z7347 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z586 u16 16),Z4750,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1468,Z5474,Z1468,Z1468⟩,⟨Z2479,(R Z6768 u16 16),Z2479,Z2479⟩,⟨Z3432,(R Z7489 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R Z7776 u94 94),(R u1 Z39 1)⟩,⟨Z932,Z4954,Z932,Z932⟩,⟨Z1731,(R Z5966 u16 16),Z1731,Z1731⟩,⟨(R u120 Z2672 120),(R Z6961 u92 92),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u1 Z206 1),Z4004,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,(R Z5143 u78 78),Z1101,Z1101⟩,⟨Z2058,(R Z6276 u16 16),Z2058,Z2058⟩,⟨(R u126 Z2973 126),(R Z7142 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z388,Z4368,Z388,Z388⟩,⟨(R u90 Z1341 90),(R (R Z5355 u38 38) u102 102),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2273 107),Z6510,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3258 u128 128),(R (R Z7366 u16 16) u94 94),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),Z4781,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1516 u94 94),Z5502,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u113 Z2506 113),(R Z6796 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z7567 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z991,(R (R Z5004 u38 38) u102 102),Z991,Z991⟩,⟨Z1833,Z6044,Z1833,Z1833⟩,⟨Z2731,(R Z6980 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z269 u38 38),(R Z4124 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1128,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6328,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),(R (R Z7295 u16 16) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u65 Z440 65),Z4550,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,Z5389,Z1383,Z1383⟩,⟨(R u109 Z2314 109),(R Z6578 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3322,Z7416,Z3322,Z3322⟩⟩,⟨⟨(R Z746 u16 16),Z4812,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1579,(R (R Z5684 u38 38) u102 102),Z1579,Z1579⟩,⟨(R u49 Z2525 49),Z6833,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3522,(R Z7598 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3817,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1007,Z5050,Z1007,Z1007⟩,⟨Z1881,Z6114,Z1881,Z1881⟩,⟨(R (R Z2812 u23 23) u56 56),Z7016,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z324 u23 23),Z4208,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1193 87),(R (R Z5214 u38 38) u102 102),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2216 43),Z6374,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3076,(R Z7327 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u43 Z516 43),Z4674,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1418,Z5449,Z1418,Z1418⟩,⟨(R u45 Z2336 45),Z6716,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3380,(R Z7449 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z811,(R (R Z4868 u38 38) u102 102),Z811,Z811⟩,⟨Z1610,Z5744,Z1610,Z1610⟩,⟨(R u113 Z2557 113),(R Z6885 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3581,(R (R Z7646 u88 88) u92 92),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7708,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4920 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1643 64),(R (R Z5823 u38 38) u102 102),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2653 u56 56),(R Z6936 u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z185,Z3881,Z185,Z185⟩,⟨(R u87 Z1070 87),(R Z5091 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2020,Z6226,Z2020,Z2020⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z7087,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z365,Z4332,Z365,Z365⟩,⟨(R Z1278 u26 26),(R (R Z5291 u38 38) u102 102),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2245 43),(R (R Z6456 u88 88) u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3151 109),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4756 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1489,(R (R Z5481 u38 38) u102 102),Z1489,Z1489⟩,⟨(R Z2485 u128 128),(R Z6773 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3437,(R Z7506 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3710,(R Z7782 u94 94),(R u1 Z43 1)⟩,⟨(R Z959 u23 23),Z4959,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1778 u102 102),Z5978,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u49 Z2682 49),Z6966,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4030,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,(R Z5150 u78 78),Z1105,Z1105⟩,⟨(R u120 Z2081 120),Z6298,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u126 Z2983 126),Z7189,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z397,Z4492,Z397,Z397⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5363,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2277 107),(R (R Z6536 u92 92) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3263,(R Z7388 u16 16),Z3263,Z3263⟩⟩,⟨⟨(R u109 Z659 109),Z4789,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1522,(R (R Z5655 u38 38) u102 102),Z1522,Z1522⟩,⟨(R u113 Z2510 113),(R Z6806 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3493,(R Z7572 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z995,(R (R Z5013 u38 38) u102 102),Z995,Z995⟩,⟨Z1850,(R Z6056 u88 88),Z1850,Z1850⟩,⟨(R (R (R Z2758 u38 38) u56 56) u62 62),(R Z6994 u92 92),(R (R (R Z2758 u38 38) u56 56) u62 62),(R (R (R Z2758 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z276,(R Z4148 u78 78),Z276,Z276⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5186 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2177,Z6336,Z2177,Z2177⟩,⟨(R u107 Z3035 107),(R Z7302 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z472,Z4580,Z472,Z472⟩,⟨Z1397,(R (R Z5396 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u109 Z2320 109),(R Z6588 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3326,Z7420,Z3326,Z3326⟩⟩,⟨⟨Z750,Z4846,Z750,Z750⟩,⟨Z1588,Z5701,Z1588,Z1588⟩,⟨(R u49 Z2529 49),(R Z6848 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3546,(R Z7602 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨Z1018,(R Z5063 u78 78),Z1018,Z1018⟩,⟨Z1885,(R Z6134 u94 94),Z1885,Z1885⟩,⟨(R u120 Z2818 120),Z7023,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u87 Z332 87),Z4232,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5247,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2227 107),Z6394,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7333 u16 16) u88 88) u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4700,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1422,(R (R Z5456 u38 38) u102 102),Z1422,Z1422⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6722 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3390,(R Z7455 u94 94),Z3390,Z3390⟩⟩,⟨⟨Z821,(R (R Z4877 u38 38) u102 102),Z821,Z821⟩,⟨Z1614,Z5756,Z1614,Z1614⟩,⟨(R u49 Z2579 49),Z6904,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3587,(R (R Z7652 u88 88) u94 94),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3601,(R (R Z7657 u88 88) u94 94),(R u1 Z4 1)⟩,⟨(R Z826 u78 78),Z4897,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1621,(R (R Z5765 u38 38) u102 102),Z1621,Z1621⟩,⟨(R u113 Z2603 113),(R Z6918 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z164,Z3849,Z164,Z164⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5072 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1890,Z6182,Z1890,Z1890⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7055 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u87 Z342 87),Z4268,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1215,Z5257,Z1215,Z1215⟩,⟨(R u107 Z2233 107),(R Z6414 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3119 45),(R (R Z7338 u16 16) u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u107 Z554 107),Z4728,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1433,(R (R Z5465 u38 38) u102 102),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6739 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3403,Z7468,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,(R (R Z7737 u92 92) u94 94),(R u65 Z31 65)⟩,⟨(R Z907 u26 26),Z4940,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R Z5836 u38 38) u102 102),(R (R (R Z1675 u88 88) u94 94) u128 128),(R (R (R Z1675 u88 88) u94 94) u128 128)⟩,⟨Z2662,Z6942,Z2662,Z2662⟩⟩,⟨⟨Z190,Z3892,Z190,Z190⟩,⟨Z1093,(R (R (R Z5130 u38 38) u78 78) u102 102),Z1093,Z1093⟩,⟨Z2044,(R (R Z6246 u16 16) u88 88),Z2044,Z2044⟩,⟨(R u113 Z2928 113),(R (R Z7128 u92 92) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4346,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1286 90),Z5306,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2250 43),(R Z6474 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R Z7358 u16 16) u92 92),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4763 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1506,Z5489,Z1506,Z1506⟩,⟨(R u49 Z2494 49),(R Z6783 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3455,(R Z7531 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R Z7791 u94 94),(R u65 Z64 65)⟩,⟨Z971,Z4992,Z971,Z971⟩,⟨(R u43 Z1789 43),(R Z5992 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2708 113),(R (R Z6972 u88 88) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4082,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,(R Z5160 u78 78),Z1110,Z1110⟩,⟨(R u120 Z2094 120),(R Z6312 u92 92),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u126 Z2989 126),(R (R Z7228 u88 88) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z405 u88 88),Z4510,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5375,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u45 Z2301 45),(R Z6552 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7401 u92 92),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨Z688,Z4801,Z688,Z688⟩,⟨(R (R Z1544 u26 26) u62 62),Z5669,(R (R Z1544 u26 26) u62 62),(R (R Z1544 u26 26) u62 62)⟩,⟨(R u113 Z2516 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1000,(R (R Z5030 u38 38) u102 102),Z1000,Z1000⟩,⟨Z1869,(R Z6068 u94 94),Z1869,Z1869⟩,⟨(R u126 (R u120 Z2771 120) 126),(R Z7001 u94 94),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4168 u78 78),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),(R (R Z5200 u38 38) u102 102),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2202,(R Z6356 u88 88),Z2202,Z2202⟩,⟨(R u107 Z3045 107),(R Z7315 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4624 u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1404,Z5416,Z1404,Z1404⟩,⟨(R u109 Z2325 109),Z6618,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,(R Z7428 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z773,Z4856,Z773,Z773⟩,⟨(R u87 Z1603 87),(R (R Z5726 u38 38) u102 102),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2550 113),(R Z6853 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3555,Z7618,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7669 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4909 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1629 64),(R (R Z5793 u38 38) u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2616 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z176,Z3860,Z176,Z176⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z5079 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z1939 u102 102),(R Z6198 u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u120 Z2867 120),(R (R Z7059 u16 16) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z353,Z4294,Z353,Z353⟩,⟨(R (R Z1224 u23 23) u56 56),Z5265,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u107 Z2237 107),Z6422,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7343 u16 16) u92 92),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z559,(R (R Z4743 u38 38) u102 102),Z559,Z559⟩,⟨(R Z1439 u26 26),Z5470,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R Z2457 u16 16),(R Z6765 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3417,Z7475,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,(R Z7770 u94 94),(R u1 Z36 1)⟩,⟨(R u90 Z924 90),Z4946,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5956,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u120 Z2667 120),(R Z6950 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z194,Z3984,Z194,Z194⟩,⟨Z1098,(R Z5137 u78 78),Z1098,Z1098⟩,⟨Z2049,(R (R Z6260 u16 16) u94 94),Z2049,Z2049⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z7139 u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z383,Z4358,Z383,Z383⟩,⟨Z1293,Z5352,Z1293,Z1293⟩,⟨(R u107 Z2270 107),(R Z6494 u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3211,(R (R Z7363 u16 16) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R Z616 u92 92),Z4769,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1513 u94 94),Z5496,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2502 49),Z6788,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3463,(R Z7535 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z986,Z5001,Z986,Z986⟩,⟨(R u107 Z1827 107),Z6018,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2720 113),(R Z6977 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z259,Z4102,Z259,Z259⟩,⟨Z1114,(R (R (R Z5166 u38 38) u78 78) u102 102),Z1114,Z1114⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6320,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3005 43),(R Z7261 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z429,(R (R Z4524 u38 38) u102 102),Z429,Z429⟩,⟨Z1365,(R (R Z5382 u38 38) u102 102),Z1365,Z1365⟩,⟨(R u45 Z2310 45),(R Z6570 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3319,(R Z7413 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z695 u16 16),Z4806,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1575,(R (R Z5680 u38 38) u102 102),Z1575,Z1575⟩,⟨(R u113 Z2521 113),(R Z6824 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3517,(R Z7593 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3813,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,Z5042,Z1004,Z1004⟩,⟨Z1876,Z6102,Z1876,Z1876⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7005 u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z309,Z4194,Z309,Z309⟩,⟨(R u87 Z1190 87),Z5210,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2206,(R Z6366 u94 94),Z2206,Z2206⟩,⟨(R u64 Z3065 64),(R (R Z7323 u16 16) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4638 u38 38) u102 102),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1410 u92 92),(R (R Z5446 u38 38) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2329,Z6666,Z2329,Z2329⟩,⟨Z3373,(R Z7432 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z808,Z4863,Z808,Z808⟩,⟨(R u87 Z1607 87),Z5738,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2554 113),Z6870,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,(R (R (R Z7643 u88 88) u92 92) u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7680 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4913 u38 38) u78 78) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1636,(R (R Z5817 u38 38) u102 102),Z1636,Z1636⟩,⟨Z2648,(R Z6928 u16 16),Z2648,Z2648⟩⟩,⟨⟨Z181,Z3868,Z181,Z181⟩,⟨(R Z1065 u23 23),(R Z5085 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2008,Z6214,Z2008,Z2008⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7070 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z359,Z4322,Z359,Z359⟩,⟨Z1254,(R (R Z5286 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u107 Z2241 107),Z6442,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3145 109),(R Z7348 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4751 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1471,Z5476,Z1471,Z1471⟩,⟨(R Z2482 u128 128),(R (R Z6769 u16 16) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3433,(R Z7492 u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R Z7777 u94 94),(R u1 Z40 1)⟩,⟨Z936,Z4956,Z936,Z936⟩,⟨(R Z1754 u38 38),Z5970,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u120 Z2673 120),(R Z6962 u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4010,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,(R Z5145 u78 78),Z1102,Z1102⟩,⟨Z2067,(R Z6282 u16 16),Z2067,Z2067⟩,⟨(R u90 Z2976 90),(R (R Z7176 u16 16) u88 88),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z390,Z4476,Z390,Z390⟩,⟨(R u90 Z1342 90),Z5357,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2274 107),Z6514,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3260 u128 128),(R (R Z7367 u16 16) u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4783,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1517 u94 94),Z5507,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u113 Z2507 113),(R Z6797 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3488,(R (R Z7568 u88 88) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z87,Z3763,Z87,Z87⟩,⟨Z992,Z5009,Z992,Z992⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,⟨(R (R (R Z2755 u38 38) u56 56) u62 62),(R Z6983 u94 94),(R (R (R Z2755 u38 38) u56 56) u62 62),(R (R (R Z2755 u38 38) u56 56) u62 62)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4132 u78 78),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1131,(R Z5177 u78 78),Z1131,Z1131⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6330,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3028 107),(R Z7296 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z455,(R (R Z4558 u38 38) u102 102),Z455,Z455⟩,⟨Z1384,(R (R Z5391 u38 38) u102 102),Z1384,Z1384⟩,⟨(R u109 Z2315 109),(R Z6580 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,Z7417,Z3323,Z3323⟩⟩,⟨⟨(R Z747 u16 16),Z4839,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,(R (R Z5686 u38 38) u102 102),Z1582,Z1582⟩,⟨(R u49 Z2526 49),(R (R Z6839 u92 92) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3524,(R Z7599 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z139,Z3818,Z139,Z139⟩,⟨Z1008,(R Z5057 u78 78),Z1008,Z1008⟩,⟨Z1882,Z6118,Z1882,Z1882⟩,⟨(R u120 Z2815 120),Z7017,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z325 u23 23),Z4212,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1194 87),Z5217,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2223 43),Z6382,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3080,(R Z7328 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u43 Z519 43),Z4676,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1419,Z5451,Z1419,Z1419⟩,⟨(R u109 Z2356 109),Z6718,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3382,(R Z7451 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z812,Z4871,Z812,Z812⟩,⟨Z1611,Z5746,Z1611,Z1611⟩,⟨(R u113 Z2558 113),(R Z6889 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3582,(R (R Z7647 u88 88) u92 92),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R (R Z7733 u92 92) u94 94),(R u65 Z27 65)⟩,⟨Z883,Z4927,Z883,Z883⟩,⟨(R Z1646 u16 16),(R (R Z5825 u38 38) u102 102),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2654 u56 56),(R Z6937 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z186,Z3885,Z186,Z186⟩,⟨(R u87 Z1071 87),(R (R (R Z5094 u38 38) u78 78) u102 102),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2021,(R Z6236 u16 16),Z2021,Z2021⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7095 u88 88),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z366,Z4334,Z366,Z366⟩,⟨(R Z1279 u26 26),Z5298,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u43 Z2246 43),(R (R Z6458 u88 88) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3189 126),(R (R Z7354 u16 16) u92 92),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z596,(R Z4757 u78 78),Z596,Z596⟩,⟨Z1490,(R (R Z5482 u38 38) u102 102),Z1490,Z1490⟩,⟨(R Z2486 u128 128),(R Z6774 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3439,(R Z7507 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,(R Z7783 u94 94),(R u1 Z44 1)⟩,⟨Z960,Z4960,Z960,Z960⟩,⟨(R Z1779 u102 102),(R Z5982 u88 88),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u49 Z2688 49),Z6967,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1106,(R Z5152 u78 78),Z1106,Z1106⟩,⟨(R u120 Z2083 120),Z6300,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u126 Z2984 126),(R Z7193 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z400 u88 88),Z4494,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5368,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2278 107),(R Z6538 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3270 64),(R Z7389 u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4791 u38 38) u102 102),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1527,Z5658,Z1527,Z1527⟩,⟨(R u113 Z2511 113),(R Z6809 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,(R Z7573 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z996,Z5015,Z996,Z996⟩,⟨Z1853,(R Z6062 u92 92),Z1853,Z1853⟩,⟨(R (R (R Z2760 u38 38) u56 56) u62 62),(R Z6995 u92 92),(R (R (R Z2760 u38 38) u56 56) u62 62),(R (R (R Z2760 u38 38) u56 56) u62 62)⟩⟩,⟨⟨Z285,(R Z4152 u78 78),Z285,Z285⟩,⟨(R Z1144 u88 88),(R Z5191 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2178,Z6338,Z2178,Z2178⟩,⟨(R u107 Z3037 107),(R Z7303 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z477,Z4588,Z477,Z477⟩,⟨Z1399,Z5398,Z1399,Z1399⟩,⟨(R u109 Z2321 109),(R Z6590 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z7423 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z755,Z4848,Z755,Z755⟩,⟨Z1591,(R (R Z5709 u38 38) u102 102),Z1591,Z1591⟩,⟨(R u49 Z2530 49),(R Z6849 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3547,(R Z7603 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z159,Z3842,Z159,Z159⟩,⟨Z1019,(R Z5064 u78 78),Z1019,Z1019⟩,⟨Z1886,Z6138,Z1886,Z1886⟩,⟨(R u120 Z2819 120),Z7027,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u87 Z334 87),Z4234,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5248,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2228 107),(R Z6402 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3102 u92 92),(R (R (R Z7334 u16 16) u88 88) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u107 Z545 107),Z4705,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1423,Z5459,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6725,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3392,(R Z7456 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z822,(R (R Z4878 u38 38) u102 102),Z822,Z822⟩,⟨(R u87 Z1615 87),Z5758,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2587 49),(R Z6905 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,(R (R Z7653 u88 88) u94 94),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,(R (R Z7658 u88 88) u94 94),(R u1 Z8 1)⟩,⟨(R Z827 u78 78),Z4902,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1625,(R (R Z5767 u38 38) u102 102),Z1625,Z1625⟩,⟨(R u113 Z2604 113),(R Z6919 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z172,Z3854,Z172,Z172⟩,⟨(R Z1038 u88 88),(R Z5076 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1905 45),(R Z6186 u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u87 Z2828 87),(R (R Z7056 u16 16) u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z343 87),Z4274,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1218,Z5258,Z1218,Z1218⟩,⟨(R u107 Z2234 107),(R Z6416 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3121 45),(R (R Z7339 u16 16) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4733 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1434 u26 26),Z5466,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6742,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3412,Z7469,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3656,(R (R Z7738 u92 92) u94 94),(R u65 Z32 65)⟩,⟨(R Z908 u26 26),Z4941,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5854,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2663,Z6944,Z2663,Z2663⟩⟩,⟨⟨Z191,Z3976,Z191,Z191⟩,⟨Z1095,(R Z5132 u78 78),Z1095,Z1095⟩,⟨Z2046,(R (R Z6248 u16 16) u88 88),Z2046,Z2046⟩,⟨(R u113 Z2934 113),(R Z7129 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4348,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1287 90),Z5316,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2251 43),(R Z6476 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R Z7359 u16 16) u92 92),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z613,(R Z4765 u78 78),Z613,Z613⟩,⟨Z1507,Z5491,Z1507,Z1507⟩,⟨(R u49 Z2495 49),(R Z6784 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3458,(R Z7532 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R Z7792 u94 94),(R u65 Z65 65)⟩,⟨(R u87 Z979 87),(R (R Z4994 u38 38) u102 102),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u107 Z1815 107),(R Z5994 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2712 113),(R (R Z6973 u88 88) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z244,(R (R Z4090 u38 38) u102 102),Z244,Z244⟩,⟨Z1111,(R Z5162 u78 78),Z1111,Z1111⟩,⟨(R u120 Z2095 120),(R Z6314 u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7229 u88 88) u94 94),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z406,Z4512,Z406,Z406⟩,⟨Z1360,Z5377,Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R Z6554 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7402 u94 94),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4802,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),Z5671,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u113 Z2517 113),(R (R Z6820 u88 88) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3503,(R (R Z7588 u92 92) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,(R (R Z5031 u38 38) u102 102),Z1001,Z1001⟩,⟨Z1870,Z6072,Z1870,Z1870⟩,⟨(R u126 (R u120 Z2775 120) 126),(R Z7002 u94 94),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4172 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1187 87),Z5203,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2203,Z6358,Z2203,Z2203⟩,⟨Z3047,(R (R Z7320 u16 16) u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4626 u38 38) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1407 u92 92),Z5443,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2326 109),Z6622,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R Z7429 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z774,Z4858,Z774,Z774⟩,⟨Z1604,(R (R Z5727 u38 38) u102 102),Z1604,Z1604⟩,⟨(R u113 Z2551 113),Z6857,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3557,Z7623,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7673 u88 88),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4910 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,(R (R Z5795 u38 38) u102 102),Z1630,Z1630⟩,⟨(R u113 Z2617 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z177,Z3861,Z177,Z177⟩,⟨Z1042,(R (R (R Z5080 u38 38) u78 78) u102 102),Z1042,Z1042⟩,⟨Z1996,Z6202,Z1996,Z1996⟩,⟨(R u120 Z2869 120),(R Z7062 u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z354,Z4296,Z354,Z354⟩,⟨(R (R Z1225 u23 23) u56 56),Z5267,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u107 Z2238 107),Z6430,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7344 u16 16) u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z565,Z4746,Z565,Z565⟩,⟨Z1466,Z5472,Z1466,Z1466⟩,⟨Z2474,(R Z6766 u16 16),Z2474,Z2474⟩,⟨Z3418,Z7479,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,(R Z7772 u94 94),(R u1 Z37 1)⟩,⟨(R u90 Z926 90),Z4947,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5958,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2669,(R Z6959 u88 88),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z195 1),Z3990,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1099,(R Z5139 u78 78),Z1099,Z1099⟩,⟨Z2054,(R Z6261 u16 16),Z2054,Z2054⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7140 u94 94),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z384,Z4360,Z384,Z384⟩,⟨Z1296,Z5353,Z1296,Z1296⟩,⟨(R u107 Z2271 107),(R Z6498 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3220 64),(R (R Z7364 u16 16) u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z617 u92 92),Z4774,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1514 u94 94),Z5498,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2503 49),Z6789,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3464,(R Z7536 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5002,Z989,Z989⟩,⟨(R u107 Z1828 107),(R Z6040 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2725 113),(R Z6978 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z261,Z4104,Z261,Z261⟩,⟨Z1115,(R (R (R Z5167 u38 38) u78 78) u102 102),Z1115,Z1115⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6322,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3009 43),(R Z7293 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u65 Z434 65),Z4534,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5384,Z1369,Z1369⟩,⟨(R u45 Z2312 45),(R Z6572 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3320,(R Z7414 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z697 u16 16),Z4808,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1576,(R (R Z5681 u38 38) u102 102),Z1576,Z1576⟩,⟨(R u49 Z2523 49),(R Z6825 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3519,(R Z7595 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,Z5044,Z1005,Z1005⟩,⟨Z1879,(R Z6108 u16 16),Z1879,Z1879⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7006 u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z321 u23 23),Z4196,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1191 87),Z5212,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2212 43),(R Z6368 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3067,(R Z7324 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4640 u38 38) u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1411 u92 92),Z5447,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2330 45),Z6713,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3375,(R (R Z7444 u92 92) u94 94),Z3375,Z3375⟩⟩,⟨⟨Z809,Z4865,Z809,Z809⟩,⟨Z1608,Z5740,Z1608,Z1608⟩,⟨(R u113 Z2555 113),Z6871,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3575,(R (R Z7644 u88 88) u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7683 u88 88),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4915 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u64 Z1638 64),(R (R Z5820 u38 38) u102 102),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2650 u56 56),Z6933,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1067,(R Z5087 u78 78),Z1067,Z1067⟩,⟨Z2017,Z6218,Z2017,Z2017⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7073 u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z360,Z4324,Z360,Z360⟩,⟨(R Z1275 u26 26),(R (R Z5287 u38 38) u102 102),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2243 43),(R Z6450 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3147 109),(R Z7349 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4752 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1477,Z5478,Z1477,Z1477⟩,⟨Z2483,(R (R Z6770 u16 16) u94 94),Z2483,Z2483⟩,⟨Z3434,(R (R Z7502 u88 88) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3707,(R Z7778 u94 94),(R u1 Z41 1)⟩,⟨(R Z957 u23 23),Z4957,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1755,Z5972,Z1755,Z1755⟩,⟨Z2678,Z6964,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z225 65),Z4012,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1103,(R Z5147 u78 78),Z1103,Z1103⟩,⟨(R (R Z2075 u38 38) u56 56),Z6294,(R (R Z2075 u38 38) u56 56),(R (R Z2075 u38 38) u56 56)⟩,⟨(R u126 Z2978 126),(R (R Z7178 u16 16) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z392,Z4480,Z392,Z392⟩,⟨(R u90 Z1343 90),Z5358,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2275 107),Z6522,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3261 u128 128),(R Z7372 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4787,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1518,Z5653,Z1518,Z1518⟩,⟨(R u113 Z2508 113),Z6800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3489,(R (R Z7569 u88 88) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z88,Z88⟩,⟨Z993,Z5011,Z993,Z993⟩,⟨Z1838,Z6052,Z1838,Z1838⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R Z6992 u92 92) u94 94),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4142 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1140,(R Z5178 u78 78),Z1140,Z1140⟩,⟨Z2155,Z6332,Z2155,Z2155⟩,⟨(R u107 Z3031 107),(R (R Z7297 u16 16) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z459,(R (R Z4560 u38 38) u102 102),Z459,Z459⟩,⟨Z1385,(R (R Z5392 u38 38) u102 102),Z1385,Z1385⟩,⟨(R u109 Z2316 109),(R Z6582 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3324,Z7418,Z3324,Z3324⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4841 u38 38) u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1584,Z5693,Z1584,Z1584⟩,⟨(R u49 Z2527 49),(R Z6842 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3525,(R Z7600 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1009,(R Z5061 u78 78),Z1009,Z1009⟩,⟨Z1883,Z6126,Z1883,Z1883⟩,⟨(R u120 Z2816 120),Z7018,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z328,Z4216,Z328,Z328⟩,⟨(R (R u87 Z1195 87) u88 88),Z5219,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2225 43),Z6386,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3099 u128 128),(R Z7329 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u43 Z522 43),Z4692,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1420,Z5453,Z1420,Z1420⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6719 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3385,(R Z7453 u94 94),Z3385,Z3385⟩⟩,⟨⟨Z813,Z4875,Z813,Z813⟩,⟨(R u87 Z1612 87),Z5751,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2575,(R Z6892 u94 94),Z2575,Z2575⟩,⟨Z3585,(R (R Z7648 u88 88) u92 92),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R (R Z7734 u92 92) u94 94),(R u65 Z28 65)⟩,⟨(R Z904 u26 26),(R (R Z4929 u38 38) u102 102),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5827 u38 38) u102 102),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u120 Z2659 120),Z6939,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z187,Z3886,Z187,Z187⟩,⟨(R u87 Z1072 87),(R Z5097 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2026,(R Z6238 u16 16),Z2026,Z2026⟩,⟨Z2893,(R Z7098 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z369,Z4336,Z369,Z369⟩,⟨(R u90 Z1281 90),Z5300,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u43 Z2247 43),(R (R Z6460 u88 88) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3201 126),(R (R Z7355 u16 16) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z602,(R Z4758 u78 78),Z602,Z602⟩,⟨Z1492,(R (R Z5483 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u49 Z2490 49),Z6779,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,(R Z7513 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7784 u94 94),(R u1 Z45 1)⟩,⟨(R u87 Z967 87),Z4961,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R Z1780 u102 102),(R Z5984 u88 88),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u49 Z2693 49),Z6968,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4048,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R Z5154 u78 78),Z1107,Z1107⟩,⟨(R u120 Z2085 120),(R Z6302 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u126 (R u90 Z2985 90) 126),(R Z7206 u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R Z402 u88 88),Z4496,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5372,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z2294,(R Z6542 u92 92),Z2294,Z2294⟩,⟨(R u64 Z3271 64),(R Z7390 u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4794,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1533,Z5660,Z1533,Z1533⟩,⟨(R u113 Z2512 113),Z6811,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3496,(R Z7574 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z997,Z5016,Z997,Z997⟩,⟨Z1856,(R Z6065 u94 94),Z1856,Z1856⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6996 u92 92),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4154 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5196,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2195,Z6342,Z2195,Z2195⟩,⟨(R u107 Z3041 107),(R (R Z7308 u16 16) u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4592 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1400,Z5403,Z1400,Z1400⟩,⟨(R u109 Z2322 109),(R Z6594 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R (R Z7424 u88 88) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z758,Z4849,Z758,Z758⟩,⟨Z1599,Z5712,Z1599,Z1599⟩,⟨(R u49 Z2531 49),(R Z6850 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3550,Z7608,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z160,Z3843,Z160,Z160⟩,⟨Z1025,(R (R (R Z5065 u38 38) u78 78) u102 102),Z1025,Z1025⟩,⟨Z1887,Z6158,Z1887,Z1887⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7029,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z335,Z4236,Z335,Z335⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5250 u38 38) u102 102),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 Z2229 107),(R Z6404 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7335 u16 16) u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z547 107),Z4706,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1430,Z5461,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6727,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3393,(R Z7457 u94 94),Z3393,Z3393⟩⟩,⟨⟨Z823,(R (R Z4880 u38 38) u102 102),Z823,Z823⟩,⟨(R u87 Z1616 87),(R (R Z5761 u38 38) u102 102),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2588 49),(R Z6908 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,(R (R Z7654 u88 88) u94 94),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z7667 u88 88),(R u1 Z9 1)⟩,⟨Z828,(R Z4905 u78 78),Z828,Z828⟩,⟨Z1626,(R (R Z5790 u38 38) u102 102),Z1626,Z1626⟩,⟨(R u113 Z2605 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z173,Z3858,Z173,Z173⟩,⟨(R Z1039 u92 92),(R Z5077 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1930 109),Z6190,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u87 Z2831 87),(R Z7057 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u87 Z346 87),Z4276,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1222 u23 23),(R (R Z5260 u38 38) u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2235 107),Z6418,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3124 45),(R (R Z7340 u16 16) u88 88),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u107 Z557 107),Z4735,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1435 u26 26),Z5467,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6758,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3413,Z7470,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3660,(R (R Z7739 u92 92) u94 94),(R u65 Z34 65)⟩,⟨(R u90 Z920 90),Z4942,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),Z5856,(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1677 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u120 Z2665 120),Z6946,(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z192,(R Z3978 u78 78),Z192,Z192⟩,⟨Z1096,(R Z5133 u78 78),Z1096,Z1096⟩,⟨Z2047,(R (R Z6254 u16 16) u92 92),Z2047,Z2047⟩,⟨Z2942,(R Z7137 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z380,Z4350,Z380,Z380⟩,⟨(R u90 Z1290 90),Z5317,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2252 43),(R Z6478 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R Z3209 u94 94) 126),(R (R Z7360 u16 16) u92 92),(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4767 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1509,Z5493,Z1509,Z1509⟩,⟨(R u49 Z2496 49),Z6786,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3460,(R Z7533 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z980 87),Z4997,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u107 Z1818 107),Z5998,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2713 113),(R Z6975 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,(R (R Z4092 u38 38) u102 102),Z247,Z247⟩,⟨Z1112,(R Z5164 u78 78),Z1112,Z1112⟩,⟨(R Z2097 u102 102),(R Z6316 u94 94),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z7234 u88 88),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4514,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1361,Z5379,Z1361,Z1361⟩,⟨(R u45 Z2308 45),(R Z6558 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3317,Z7406,Z3317,Z3317⟩⟩,⟨⟨(R Z693 u16 16),Z4804,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1572,(R (R Z5672 u38 38) u102 102),Z1572,Z1572⟩,⟨(R u113 Z2518 113),(R Z6822 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R Z7591 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,(R (R Z5033 u38 38) u102 102),Z1002,Z1002⟩,⟨Z1873,Z6082,Z1873,Z1873⟩,⟨(R u126 Z2778 126),(R Z7003 u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4180 u78 78),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1188 87),Z5205,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2204,(R Z6362 u92 92),Z2204,Z2204⟩,⟨Z3052,(R Z7321 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4628 u38 38) u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1408 u92 92),Z5444,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2327 109),Z6654,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3359,(R Z7430 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z775,Z4859,Z775,Z775⟩,⟨Z1605,(R (R Z5729 u38 38) u102 102),Z1605,Z1605⟩,⟨(R u113 Z2552 113),Z6863,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3559,Z7628,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R Z7674 u88 88),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4911 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u64 Z1632 64),Z5802,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2626,(R Z6926 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z178,Z3863,Z178,Z178⟩,⟨(R Z1063 u23 23),(R Z5082 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2003,Z6206,Z2003,Z2003⟩,⟨(R u120 Z2872 120),(R Z7063 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z356,Z4302,Z356,Z356⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R Z5269 u38 38) u102 102),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u107 Z2239 107),Z6434,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7345 u16 16),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z579,Z4748,Z579,Z579⟩,⟨Z1467,(R (R Z5473 u38 38) u102 102),Z1467,Z1467⟩,⟨Z2476,(R (R Z6767 u16 16) u88 88),Z2476,Z2476⟩,⟨Z3420,Z7481,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R Z7773 u94 94),(R u1 Z38 1)⟩,⟨(R u90 Z927 90),Z4949,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5962,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2671 120),Z6960,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u1 Z200 1),Z3992,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1100,(R (R (R Z5140 u38 38) u78 78) u102 102),Z1100,Z1100⟩,⟨Z2056,(R Z6274 u16 16),Z2056,Z2056⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7141 u94 94),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z386,Z4366,Z386,Z386⟩,⟨Z1306,Z5354,Z1306,Z1306⟩,⟨(R u107 Z2272 107),Z6502,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3237,(R (R Z7365 u16 16) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z618,(R (R Z4776 u38 38) u102 102),Z618,Z618⟩,⟨(R Z1515 u94 94),Z5500,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2505 49),(R Z6794 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7537 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z990,Z5003,Z990,Z990⟩,⟨(R u107 Z1830 107),Z6042,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2726 113),(R Z6979 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z268,Z4120,Z268,Z268⟩,⟨Z1127,(R (R (R Z5169 u38 38) u78 78) u102 102),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6326,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3016 43),(R Z7294 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u65 Z437 65),Z4536,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,Z5385,Z1371,Z1371⟩,⟨(R u109 Z2313 109),(R Z6574 u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,Z7415,Z3321,Z3321⟩⟩,⟨⟨Z724,Z4810,Z724,Z724⟩,⟨Z1578,(R (R Z5682 u38 38) u102 102),Z1578,Z1578⟩,⟨(R u49 Z2524 49),(R Z6830 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3521,(R Z7597 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1006,Z5048,Z1006,Z1006⟩,⟨Z1880,Z6110,Z1880,Z1880⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z7007 u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z323 u23 23),Z4206,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),Z5213,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2214 43),Z6370,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3070 64),(R Z7326 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z512,(R (R Z4648 u38 38) u102 102),Z512,Z512⟩,⟨Z1412,Z5448,Z1412,Z1412⟩,⟨(R u45 Z2333 45),(R Z6715 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3378,(R Z7448 u92 92),Z3378,Z3378⟩⟩,⟨⟨Z810,Z4867,Z810,Z810⟩,⟨(R u87 Z1609 87),Z5742,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2556 113),Z6872,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3578,(R (R Z7645 u88 88) u92 92),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R Z7701 u94 94),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4916 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1640 64),(R (R Z5822 u38 38) u102 102),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R Z2651 u56 56),(R Z6934 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z184,Z3880,Z184,Z184⟩,⟨(R Z1068 u23 23),(R Z5090 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2018,Z6222,Z2018,Z2018⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R Z7086 u94 94),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z363,Z4330,Z363,Z363⟩,⟨(R Z1276 u26 26),(R (R Z5289 u38 38) u102 102),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2244 43),(R (R Z6454 u88 88) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3150 109),(R Z7350 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4753 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1483,Z5480,Z1483,Z1483⟩,⟨(R Z2484 u128 128),(R Z6771 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3436,(R (R Z7503 u88 88) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3708,(R Z7779 u94 94),(R u1 Z42 1)⟩,⟨(R Z958 u23 23),(R (R Z4958 u38 38) u102 102),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1756 u38 38),Z5974,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2681,Z6965,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4020 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1104,(R (R (R Z5149 u38 38) u78 78) u102 102),Z1104,Z1104⟩,⟨Z2080,Z6296,Z2080,Z2080⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z7183 u16 16),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z394,(R (R Z4484 u38 38) u102 102),Z394,Z394⟩,⟨(R u90 Z1353 90),Z5360,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2276 107),(R (R Z6534 u92 92) u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3262 u128 128),(R Z7378 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4788,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1521,Z5654,Z1521,Z1521⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R Z7571 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z994,Z5012,Z994,Z994⟩,⟨Z1849,(R Z6054 u88 88),Z1849,Z1849⟩,⟨(R (R Z2757 u38 38) u56 56),(R Z6993 u92 92),(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R Z273 u38 38),(R Z4144 u78 78),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5184 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2175,Z6334,Z2175,Z2175⟩,⟨(R u107 Z3033 107),(R (R Z7298 u16 16) u94 94),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z466,Z4572,Z466,Z466⟩,⟨Z1386,(R (R Z5394 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u109 Z2317 109),(R Z6586 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,Z7419,Z3325,Z3325⟩⟩,⟨⟨(R Z749 u16 16),Z4844,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1585,Z5699,Z1585,Z1585⟩,⟨(R u49 Z2528 49),(R Z6843 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3545,(R Z7601 u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z146,Z3825,Z146,Z146⟩,⟨Z1015,(R Z5062 u78 78),Z1015,Z1015⟩,⟨Z1884,(R Z6130 u92 92),Z1884,Z1884⟩,⟨(R u120 (R u87 Z2817 87) 120),Z7022,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4224 u38 38) u102 102),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5221,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2226 107),Z6390,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7332 u16 16) u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4698,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1421,Z5455,Z1421,Z1421⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6721 u92 92),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3388,(R Z7454 u94 94),Z3388,Z3388⟩⟩,⟨⟨Z820,(R (R Z4876 u38 38) u102 102),Z820,Z820⟩,⟨(R u87 Z1613 87),(R (R Z5753 u38 38) u102 102),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2576 49),Z6895,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3586,(R (R Z7650 u88 88) u92 92),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3652,(R (R Z7735 u92 92) u94 94),(R u65 Z29 65)⟩,⟨(R Z905 u26 26),Z4934,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R Z5829 u38 38) u102 102),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1673 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R u120 Z2660 120),Z6940,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z188,Z3888,Z188,Z188⟩,⟨(R u87 Z1082 87),(R Z5099 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2032,(R Z6242 u16 16),Z2032,Z2032⟩,⟨(R u49 Z2902 49),(R (R Z7109 u88 88) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z372,(R (R Z4338 u38 38) u102 102),Z372,Z372⟩,⟨(R u90 Z1283 90),Z5302,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2248 43),(R Z6464 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R Z7356 u16 16) u92 92),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z604,(R Z4759 u78 78),Z604,Z604⟩,⟨Z1503,(R (R Z5485 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u49 Z2491 49),Z6780,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3452,(R (R Z7522 u92 92) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R Z7787 u94 94),(R u65 Z62 65)⟩,⟨(R u87 Z968 87),Z4963,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1781,Z5986,Z1781,Z1781⟩,⟨(R u49 Z2694 49),Z6969,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4056,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R Z5156 u78 78),Z1108,Z1108⟩,⟨(R u120 Z2092 120),(R Z6304 u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u90 Z2987 90),(R Z7215 u88 88),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z403 u88 88),Z4502,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5373,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u45 Z2298 45),(R Z6546 u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 Z3274 64),Z7398,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4796,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1540 u26 26),Z5662,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u113 Z2513 113),Z6812,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3498,(R Z7575 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z998,Z5018,Z998,Z998⟩,⟨Z1859,(R Z6066 u94 94),Z1859,Z1859⟩,⟨(R u120 Z2764 120),(R Z6997 u92 92),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z4160 u38 38) u78 78) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5198,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R u107 Z3042 107),(R (R Z7310 u16 16) u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z483 u26 26),Z4604,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1401,Z5409,Z1401,Z1401⟩,⟨(R u109 Z2323 109),Z6610,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R Z7425 u88 88) u94 94),Z3351,Z3351⟩⟩,⟨⟨Z764,(R (R Z4851 u38 38) u102 102),Z764,Z764⟩,⟨(R u87 Z1600 87),Z5714,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2532 49),(R Z6851 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3551,Z7612,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z161,Z3845,Z161,Z161⟩,⟨Z1031,(R Z5068 u78 78),Z1031,Z1031⟩,⟨Z1888,Z6174,Z1888,Z1888⟩,⟨(R u120 Z2821 120),Z7032,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u87 Z336 87),Z4250,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1212,Z5253,Z1212,Z1212⟩,⟨(R u107 Z2230 107),Z6406,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7336 u16 16) u88 88),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u107 Z548 107),Z4707,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1431,Z5463,Z1431,Z1431⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3394,(R Z7458 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R Z824 u78 78),(R (R Z4882 u38 38) u102 102),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1617,(R (R Z5762 u38 38) u102 102),Z1617,Z1617⟩,⟨(R u49 Z2591 49),Z6913,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3598,(R (R Z7655 u88 88) u94 94),Z3598,Z3598⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31439 ok31439)
