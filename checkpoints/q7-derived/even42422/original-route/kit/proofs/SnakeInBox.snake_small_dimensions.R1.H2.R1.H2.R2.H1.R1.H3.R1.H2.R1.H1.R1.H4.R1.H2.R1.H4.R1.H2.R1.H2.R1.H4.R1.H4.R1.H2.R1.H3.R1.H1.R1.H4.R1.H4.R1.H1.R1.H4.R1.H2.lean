import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s34426 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 213313) (lf 8317828309491754) (lf 3589)) (node (lf 15690632610948) (lf 34134097020) (lf 15690632610948) (lf 15690632610948)) (node (lf 104011) (lf 16517134606390) (lf 104011) (lf 104011)) (node (lf 6489413298765219880) (lf 6203738284902412) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 27017941639) (lf 201065) (lf 27017941639) (lf 27017941639)) (node (lf 11291149) (lf 17482165320780) (lf 11291149) (lf 11291149)) (node (lf 11829658509417548) (lf 17070111649870) (lf 11829658509417548) (lf 11829658509417548)) (node (lf 66970351) (lf 6203875992292366) (lf 66970351) (lf 66970351))) (node (node (lf 28089589385) (lf 33328799864) (lf 28089589385) (lf 28089589385)) (node (lf 8470160935) (lf 8739900922829848) (lf 8470160935) (lf 8470160935)) (node (lf 23368217) (lf 15972892200996) (lf 23368217) (lf 23368217)) (node (lf 66973427) (lf 12254925841450) (lf 66973427) (lf 66973427))) (node (node (lf 7610840062175368) (lf 13770115551286) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 21998972989488) (lf 17063669198878) (lf 21998972989488) (lf 21998972989488)) (node (lf 54887) (lf 6203737748031496) (lf 54887) (lf 54887)) (node (lf 34560667872) (lf 8385310030842916) (lf 34560667872) (lf 34560667872)))) (node (node (node (lf 99987) (lf 216393) (lf 8386960908909616) (lf 99987)) (node (lf 7661178405) (lf 21244182558) (lf 7661178405) (lf 7661178405)) (node (lf 14649952781) (lf 27412961344) (lf 14649952781) (lf 14649952781)) (node (lf 8742248285587656) (lf 6696731814679564) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 7048439728771716) (lf 219505) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 62743183) (lf 6414433812757528) (lf 62743183) (lf 62743183)) (node (lf 32405562057) (lf 34418266120) (lf 32405562057) (lf 32405562057)) (node (lf 12955629021863984) (lf 11428946791444) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 75283) (lf 15415080173592) (lf 75283) (lf 75283)) (node (lf 8668436843023510) (lf 7189178004557854) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 114397) (lf 34415140912) (lf 114397) (lf 114397)) (node (lf 33485083321) (lf 16378899782704) (lf 33485083321) (lf 33485083321))) (node (node (lf 82587) (lf 27700010048) (lf 82587) (lf 82587)) (node (lf 5840188786643076100) (lf 22581116968) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120483) (lf 8174887233413128) (lf 120483) (lf 120483)) (node (lf 200969) (lf 8597103459721252) (lf 200969) (lf 200969)))) (node (node (node (lf 51712645) (lf 201041) (lf 8316593237949496) (lf 51712645)) (node (lf 14107828777) (lf 17065016619048) (lf 14107828777) (lf 14107828777)) (node (lf 8318657665534092) (lf 34124396608) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62772939) (lf 17616113525772) (lf 62772939) (lf 62772939))) (node (node (lf 18427023725572) (lf 215421) (lf 18427023725572) (lf 18427023725572)) (node (lf 17064489) (lf 8737289582694424) (lf 17064489) (lf 17064489)) (node (lf 48729) (lf 15346492262414) (lf 48729) (lf 48729)) (node (lf 32408707761) (lf 7330463907602452) (lf 32408707761) (lf 32408707761))) (node (node (lf 76421) (lf 13422887981086) (lf 76421) (lf 76421)) (node (lf 24878338713) (lf 14039999610910) (lf 24878338713) (lf 24878338713)) (node (lf 32817757) (lf 34423815796) (lf 32817757) (lf 32817757)) (node (lf 66975467) (lf 16792290388024) (lf 66975467) (lf 66975467))) (node (node (lf 25677346447) (lf 17069324955720) (lf 25677346447) (lf 25677346447)) (node (lf 8106588688450694) (lf 8953345766645800) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61196965) (lf 8599298724896776) (lf 61196965) (lf 61196965)) (node (lf 213273) (lf 6204154091426854) (lf 213273) (lf 213273)))) (node (node (node (lf 43848327) (lf 212315) (lf 8317831799152708) (lf 43848327)) (node (lf 31317117577) (lf 32250060864) (lf 31317117577) (lf 31317117577)) (node (lf 7825252091006094) (lf 17481623730248) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16524545476812) (lf 17623898183692) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 21378702983) (lf 24465402915) (lf 21378702983) (lf 21378702983)) (node (lf 64320179) (lf 17062862815256) (lf 64320179) (lf 64320179)) (node (lf 114375) (lf 29976772656) (lf 114375) (lf 114375)) (node (lf 32830069) (lf 16239850215460) (lf 32830069) (lf 32830069))) (node (node (lf 6414433838244998) (lf 21918971934) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17071647) (lf 8458289310373918) (lf 17071647) (lf 17071647)) (node (lf 12391577405141072) (lf 7328538151626760) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 34560931519) (lf 16248977021032) (lf 34560931519) (lf 34560931519))) (node (node (lf 15414813339792) (lf 16522781974624) (lf 15414813339792) (lf 15414813339792)) (node (lf 28104298121) (lf 8950598866604086) (lf 28104298121) (lf 28104298121)) (node (lf 64869095) (lf 7328538688497676) (lf 64869095) (lf 64869095)) (node (lf 202023) (lf 8390120662685734) (lf 202023) (lf 202023))))) (node (node (node (node (lf 4650039322884967428) (lf 220481) (lf 17624979793962) (lf 4650039322884967428)) (node (lf 10351220159693830) (lf 12527383637016) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 54368971) (lf 17479207811126) (lf 54368971) (lf 54368971)) (node (lf 6489413298764681256) (lf 8174063136557068) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 22722974341) (lf 209257) (lf 22722974341) (lf 22722974341)) (node (lf 28598821) (lf 17482433756238) (lf 28598821) (lf 28598821)) (node (lf 28105874065) (lf 8953353282838624) (lf 28105874065) (lf 28105874065)) (node (lf 66969295) (lf 8174475721856014) (lf 66969295) (lf 66969295))) (node (node (lf 28089588361) (lf 34142494846) (lf 28089588361) (lf 28089588361)) (node (lf 25684176551) (lf 8741137873420312) (lf 25684176551) (lf 25684176551)) (node (lf 59093657) (lf 15349988228134) (lf 59093657) (lf 59093657)) (node (lf 8953906156129462) (lf 15965777612842) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 7612490269927560) (lf 15419383005238) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 42966741040) (lf 7190141419416616) (lf 42966741040) (lf 42966741040)) (node (lf 6381115388755739682) (lf 17614233421832) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 197891) (lf 6696735035905060) (lf 197891) (lf 197891)))) (node (node (node (lf 5509637) (lf 211277) (lf 8387373225773104) (lf 5509637)) (node (lf 6587436553) (lf 15414406987806) (lf 6587436553) (lf 6587436553)) (node (lf 5984586549879670796) (lf 17070110579776) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 8742248285573288) (lf 8385581687526412) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 19668491) (lf 211321) (lf 19668491) (lf 19668491)) (node (lf 62740111) (lf 7258858749180952) (lf 62740111) (lf 62740111)) (node (lf 8459670569720008) (lf 15347297047564) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 34557255405) (lf 12665897381908) (lf 34557255405) (lf 34557255405))) (node (node (lf 47001235) (lf 16513104905752) (lf 47001235) (lf 47001235)) (node (lf 16257413687) (lf 8737290388000798) (lf 16257413687) (lf 16257413687)) (node (lf 114379) (lf 15349992946744) (lf 114379) (lf 114379)) (node (lf 33481405113) (lf 13492950173746) (lf 33481405113) (lf 33481405113))) (node (node (lf 82581) (lf 32241647651) (lf 82581) (lf 82581)) (node (lf 14045668541572) (lf 7895065817026600) (lf 14045668541572) (lf 14045668541572)) (node (lf 117349) (lf 7330599735944200) (lf 117349) (lf 117349)) (node (lf 208137) (lf 17616925126692) (lf 208137) (lf 208137)))) (node (node (node (lf 51718789) (lf 212309) (lf 8317830188539960) (lf 51718789)) (node (lf 24874667685) (lf 13768360759350) (lf 24874667685) (lf 24874667685)) (node (lf 14919441935) (lf 8950876160432200) (lf 14919441935) (lf 14919441935)) (node (lf 8812479994762410) (lf 8316175015505932) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 38083205) (lf 210303) (lf 38083205) (lf 38083205)) (node (lf 46486161) (lf 7190139271932952) (lf 46486161) (lf 46486161)) (node (lf 48663) (lf 16247764342798) (lf 48663) (lf 48663)) (node (lf 34557239985) (lf 8317825356701716) (lf 34557239985) (lf 34557239985))) (node (node (lf 8138259) (lf 26213908510) (lf 8138259) (lf 8138259)) (node (lf 65368745) (lf 17063668121630) (lf 65368745) (lf 65368745)) (node (lf 59095757) (lf 5850244757067784) (lf 59095757) (lf 59095757)) (node (lf 26130210416732) (lf 16380778830910) (lf 26130210416732) (lf 26130210416732))) (node (node (lf 7824008820894862) (lf 15420594372684) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 14112034313) (lf 13768341880886) (lf 14112034313) (lf 14112034313)) (node (lf 64342725) (lf 5217064030575628) (lf 64342725) (lf 64342725)) (node (lf 210207) (lf 8174891259944998) (lf 210207) (lf 210207)))) (node (node (node (lf 52252295) (lf 211297) (lf 8390124689217604) (lf 52252295)) (node (lf 31321313929) (lf 14045654587464) (lf 31321313929) (lf 31321313929)) (node (lf 107089) (lf 15420575760460) (lf 107089) (lf 107089)) (node (lf 122479) (lf 11291506264078) (lf 122479) (lf 122479))) (node (node (lf 54338191) (lf 37781539) (lf 54338191) (lf 54338191)) (node (lf 94885) (lf 7261744967225368) (lf 94885) (lf 94885)) (node (lf 102039) (lf 29980442686) (lf 102039) (lf 102039)) (node (lf 65399525) (lf 11704633152550) (lf 65399525) (lf 65399525))) (node (node (lf 7656974857) (lf 22591340584) (lf 7656974857) (lf 7656974857)) (node (lf 17062723103) (lf 7895476791712798) (lf 17062723103) (lf 17062723103)) (node (lf 24202299617360) (lf 12116138418184) (lf 24202299617360) (lf 24202299617360)) (node (lf 34291445439) (lf 16386952846444) (lf 34291445439) (lf 34291445439))) (node (node (lf 26147) (lf 30107564128) (lf 26147) (lf 26147)) (node (lf 31329718981) (lf 14043233425462) (lf 31329718981) (lf 31329718981)) (node (lf 62770855) (lf 11428944694284) (lf 62770855) (lf 62770855)) (node (lf 199987) (lf 6908254392180778) (lf 199987) (lf 199987))))) (node (node (node (node (lf 99973) (lf 202053) (lf 7331017421516848) (lf 99973)) (node (lf 60641959) (lf 14176651090968) (lf 60641959) (lf 60641959)) (node (lf 8247326714725514) (lf 16519547359296) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33483510501) (lf 5992769489751052) (lf 33483510501) (lf 33483510501))) (node (node (lf 27017945737) (lf 203119) (lf 27017945737) (lf 27017945737)) (node (lf 50160299) (lf 17484849675360) (lf 50160299) (lf 50160299)) (node (lf 32405562063) (lf 17074675052656) (lf 32405562063) (lf 32405562063)) (node (lf 15195757137) (lf 8315625528123406) (lf 15195757137) (lf 15195757137))) (node (node (lf 28093784713) (lf 13424765463576) (lf 28093784713) (lf 28093784713)) (node (lf 25683650215) (lf 16513108074520) (lf 25683650215) (lf 25683650215)) (node (lf 48733) (lf 34418283562) (lf 48733) (lf 48733)) (node (lf 13237654830239800) (lf 34404384810) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 15899) (lf 24470419510) (lf 15899) (lf 15899)) (node (lf 38467) (lf 12529525877800) (lf 38467) (lf 38467)) (node (lf 117443) (lf 8314937528044552) (lf 117443) (lf 117443)) (node (lf 203659) (lf 8596691142857764) (lf 203659) (lf 203659)))) (node (node (node (lf 9705989) (lf 218445) (lf 8319478382252080) (lf 9705989)) (node (lf 14103629321) (lf 17475991305246) (lf 14103629321) (lf 14103629321)) (node (lf 28105345677) (lf 17072526508096) (lf 28105345677) (lf 28105345677)) (node (lf 28628555) (lf 6697144131543052) (lf 28628555) (lf 28628555))) (node (node (lf 44898955) (lf 217465) (lf 44898955) (lf 44898955)) (node (lf 62750351) (lf 10878110940184) (lf 62750351) (lf 62750351)) (node (lf 108227) (lf 14525347691532) (lf 108227) (lf 108227)) (node (lf 34557255377) (lf 15964432289812) (lf 34557255377) (lf 34557255377))) (node (node (lf 6564357) (lf 21917399064) (lf 6564357) (lf 6564357)) (node (lf 8739115545) (lf 7049402587835422) (lf 8739115545) (lf 8739115545)) (node (lf 108187) (lf 34418290744) (lf 108187) (lf 108187)) (node (lf 8777846451450040) (lf 16791485081650) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 113293) (lf 33337176128) (lf 113293) (lf 113293)) (node (lf 101959) (lf 8458290652551208) (lf 101959) (lf 101959)) (node (lf 30726757) (lf 7331424369671176) (lf 30726757) (lf 30726757)) (node (lf 200975) (lf 8177090014781476) (lf 200975) (lf 200975)))) (node (node (node (lf 3936775) (lf 221525) (lf 17623909718072) (lf 3936775)) (node (lf 23800925833) (lf 16517139849270) (lf 23800925833) (lf 23800925833)) (node (lf 6020121941324106766) (lf 8741144315871304) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32825965) (lf 17617724144652) (lf 32825965) (lf 32825965))) (node (node (lf 73231) (lf 217471) (lf 73231) (lf 73231)) (node (lf 32258740368) (lf 8738251655375896) (lf 32258740368) (lf 32258740368)) (node (lf 111315) (lf 15348104454164) (lf 111315) (lf 111315)) (node (lf 9023792653377712) (lf 11704364717092) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 41759383) (lf 14178131155998) (lf 41759383) (lf 41759383)) (node (lf 16541227) (lf 7261745772531742) (lf 16541227) (lf 16541227)) (node (lf 48719) (lf 7327988395808776) (lf 48719) (lf 48719)) (node (lf 130687) (lf 15969267273796) (lf 130687) (lf 130687))) (node (node (lf 59064991) (lf 27431598156) (lf 59064991) (lf 59064991)) (node (lf 14114132489) (lf 16517131436086) (lf 14114132489) (lf 14114132489)) (node (lf 29151847) (lf 6202226456402956) (lf 29151847) (lf 29151847)) (node (lf 218399) (lf 8316178505166886) (lf 218399) (lf 218399)))) (node (node (node (lf 9291426234108932) (lf 218465) (lf 8390126299830352) (lf 9291426234108932)) (node (lf 8175441434724488) (lf 17069311586376) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 13040393801) (lf 8953350598484044) (lf 13040393801) (lf 13040393801)) (node (lf 12885191691914318) (lf 16239308625934) (lf 12885191691914318) (lf 12885191691914318))) (node (node (lf 41754247) (lf 27423219788) (lf 41754247) (lf 41754247)) (node (lf 125605) (lf 8950594840072216) (lf 125605) (lf 125605)) (node (lf 49753) (lf 67223200) (lf 49753) (lf 49753)) (node (lf 33354359) (lf 13491339560998) (lf 33354359) (lf 33354359))) (node (node (lf 5047131659050690568) (lf 15415754145832) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17062194719) (lf 8951007962242078) (lf 17062194719) (lf 17062194719)) (node (lf 34553049761) (lf 13490527963144) (lf 34553049761) (lf 34553049761)) (node (lf 9024756338244798) (lf 34422210670) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 91811) (lf 17074685276272) (lf 91811) (lf 91811)) (node (lf 31327621769) (lf 8739904949361718) (lf 31327621769) (lf 31327621769)) (node (lf 119401) (lf 12665895284748) (lf 119401) (lf 119401)) (node (lf 219447) (lf 8597104265027626) (lf 219447) (lf 219447))))) (node (node (node (node (lf 99975) (lf 201031) (lf 8597654826151984) (lf 99975)) (node (lf 60640903) (lf 20438906904) (lf 60640903) (lf 60640903)) (node (lf 10354461197) (lf 14183613110336) (lf 10354461197) (lf 10354461197)) (node (lf 33483510473) (lf 8314938064915468) (lf 33483510473) (lf 33483510473))) (node (node (lf 7047339141565572) (lf 213361) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 46485135) (lf 33323808888) (lf 46485135) (lf 46485135)) (node (lf 28105347729) (lf 29972566024) (lf 28105347729) (lf 28105347729)) (node (lf 15195230801) (lf 8317824551395342) (lf 15195230801) (lf 15195230801))) (node (node (lf 7330463521249416) (lf 14040690628632) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8668436978558118) (lf 17475181279256) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 63051) (lf 15350796159024) (lf 63051) (lf 63051)) (node (lf 13237654558650424) (lf 13492681738288) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 79499) (lf 26894700608) (lf 79499) (lf 79499)) (node (lf 100933) (lf 14178781265960) (lf 100933) (lf 100933)) (node (lf 118467) (lf 8315212405953544) (lf 118467) (lf 118467)) (node (lf 209815) (lf 7330466055086116) (lf 209815) (lf 209815)))) (node (node (node (lf 18106885) (lf 215375) (lf 17617734106162) (lf 18106885)) (node (lf 7661177353) (lf 14041359620136) (lf 7661177353) (lf 7661177353)) (node (lf 8318658068976836) (lf 32244817984) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 65919723) (lf 8385994004389900) (lf 65919723) (lf 65919723))) (node (node (lf 44906123) (lf 201607) (lf 44906123) (lf 44906123)) (node (lf 16380783056014) (lf 7048439709847576) (lf 16380783056014) (lf 16380783056014)) (node (lf 23380215509060) (lf 16247763818508) (lf 23380215509060) (lf 23380215509060)) (node (lf 32408720081) (lf 8314939138657300) (lf 32408720081) (lf 32408720081))) (node (node (lf 76435) (lf 17476664491032) (lf 76435) (lf 76435)) (node (lf 10985778093510680) (lf 8738252460682270) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 8811378329097370) (lf 16247781644368) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33356411) (lf 14318389207096) (lf 33356411) (lf 33356411))) (node (node (lf 10069198377858070) (lf 14045667956808) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 5876288089845695494) (lf 15415743922216) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 26511909) (lf 8598474091169800) (lf 26511909) (lf 26511909)) (node (lf 198933) (lf 8390120394250276) (lf 198933) (lf 198933)))) (node (node (node (lf 18619911) (lf 217431) (lf 8390123883911230) (lf 18619911)) (node (lf 24876765861) (lf 26881331264) (lf 24876765861) (lf 24876765861)) (node (lf 28105873039) (lf 16519550525512) (lf 28105873039) (lf 28105873039)) (node (lf 32408721101) (lf 8317824282959884) (lf 32408721101) (lf 32408721101))) (node (node (lf 18564735573510) (lf 27700010019) (lf 18564735573510) (lf 18564735573510)) (node (lf 48064147) (lf 14039194304536) (lf 48064147) (lf 48064147)) (node (lf 111255) (lf 29974151206) (lf 111255) (lf 111255)) (node (lf 65922739) (lf 13078754262052) (lf 65922739) (lf 65922739))) (node (node (lf 48049811) (lf 16514593382430) (lf 48049811) (lf 48049811)) (node (lf 21594306532378) (lf 13765134290974) (lf 21594306532378) (lf 21594306532378)) (node (lf 114383) (lf 6202225919532040) (lf 114383) (lf 114383)) (node (lf 13449173378055230) (lf 15970877886544) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 42283665) (lf 16520374444110) (lf 42283665) (lf 42283665)) (node (lf 5912387943877872648) (lf 7895067696074806) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29150791) (lf 8383657542163468) (lf 29150791) (lf 29150791)) (node (lf 207141) (lf 8177090283216934) (lf 207141) (lf 207141)))) (node (node (node (lf 20573393543) (lf 202083) (lf 20573393543) (lf 20573393543)) (node (lf 31451858058) (lf 15420581003340) (lf 31451858058) (lf 31451858058)) (node (lf 15187876425) (lf 8741145121177678) (lf 15187876425) (lf 15187876425)) (node (lf 63299307) (lf 6203738553337870) (lf 63299307) (lf 63299307))) (node (node (lf 19499129481) (lf 30102569027) (lf 19499129481) (lf 19499129481)) (node (lf 8470687283) (lf 14039206893592) (lf 8470687283) (lf 8470687283)) (node (lf 25473609) (lf 15348108648484) (lf 25473609) (lf 25473609)) (node (lf 33353271) (lf 16377557605414) (lf 33353271) (lf 33353271))) (node (node (lf 24870464137) (lf 17480963652648) (lf 24870464137) (lf 24870464137)) (node (lf 66944671) (lf 8952244912832542) (lf 66944671) (lf 66944671)) (node (lf 9022690991124640) (lf 16376746007560) (lf 9022690991124640) (lf 9022690991124640)) (node (lf 34560930529) (lf 6485353923890212) (lf 34560930529) (lf 34560930529))) (node (node (lf 10280713976038404) (lf 17487002139760) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8177095005538440) (lf 8741141899952182) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16270021161) (lf 16789063919628) (lf 16270021161) (lf 16270021161)) (node (lf 212283) (lf 17616926699562) (lf 212283) (lf 212283)))))) (node (node (node (node (node (lf 9733) (lf 215361) (lf 8389846321647658) (lf 9733)) (node (lf 85543) (lf 34142485628) (lf 85543) (lf 85543)) (node (lf 20748875) (lf 8953347645694006) (lf 20748875) (lf 20748875)) (node (lf 6489131342348980264) (lf 6485213263710220) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 20573393541) (lf 202089) (lf 20573393541) (lf 20573393541)) (node (lf 28595749) (lf 15420849438798) (lf 28595749) (lf 28595749)) (node (lf 11829658509417544) (lf 8953900622737486) (lf 11829658509417544) (lf 11829658509417544)) (node (lf 63299279) (lf 8174200843947022) (lf 63299279) (lf 63299279))) (node (node (lf 23798817423) (lf 33337188472) (lf 23798817423) (lf 23798817423)) (node (lf 5588619561984091158) (lf 14176645848088) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 31765017) (lf 34418280484) (lf 31765017) (lf 31765017)) (node (lf 64874167) (lf 12667242704938) (lf 64874167) (lf 64874167))) (node (node (lf 7612490269928596) (lf 14044993460278) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 42966744120) (lf 8953894180286494) (lf 42966744120) (lf 42966744120)) (node (lf 58983) (lf 7329637663262728) (lf 58983) (lf 58983)) (node (lf 34560663776) (lf 17614509198372) (lf 34560663776) (lf 34560663776)))) (node (node (node (lf 6836920372497540) (lf 218441) (lf 17617733581872) (lf 6836920372497540)) (node (lf 5513169417) (lf 13765139533854) (lf 5513169417) (lf 5513169417)) (node (lf 5984586550283113540) (lf 17482160576576) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 8742248285587624) (lf 6907838048785420) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 71179) (lf 200053) (lf 71179) (lf 71179)) (node (lf 50157223) (lf 10878095211544) (lf 50157223) (lf 50157223)) (node (lf 30253879953) (lf 15343538936844) (lf 30253879953) (lf 30253879953)) (node (lf 12955629020815408) (lf 11703824700436) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 13380115) (lf 15413589083672) (lf 13380115) (lf 13380115)) (node (lf 94777) (lf 7259546749259806) (lf 94777) (lf 94777)) (node (lf 113355) (lf 34418286640) (lf 113355) (lf 113355)) (node (lf 34559355625) (lf 16791216646192) (lf 34559355625) (lf 34559355625))) (node (node (lf 79509) (lf 30089969699) (lf 79509) (lf 79509)) (node (lf 30789702341) (lf 17477328732200) (lf 30789702341) (lf 30789702341)) (node (lf 124611) (lf 8315624722817032) (lf 124611) (lf 124611)) (node (lf 201993) (lf 17615851380772) (lf 201993) (lf 201993)))) (node (node (node (lf 43326085) (lf 203089) (lf 17617735679032) (lf 43326085)) (node (lf 14105727497) (lf 22586390568) (lf 14105727497) (lf 14105727497)) (node (lf 8318658068973708) (lf 7262026287585352) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62772907) (lf 6697693887361036) (lf 62772907) (lf 62772907))) (node (node (lf 38083211) (lf 217469) (lf 38083211) (lf 38083211)) (node (lf 29647401) (lf 11565305712664) (lf 29647401) (lf 29647401)) (node (lf 45639) (lf 15347297571854) (lf 45639) (lf 45639)) (node (lf 34557252305) (lf 8315626333429780) (lf 34557252305) (lf 34557252305))) (node (node (lf 77335) (lf 12528863702046) (lf 77335) (lf 77335)) (node (lf 33468804777) (lf 14177439088670) (lf 33468804777) (lf 33468804777)) (node (lf 47693) (lf 5005819820644360) (lf 47693) (lf 47693)) (node (lf 34157225194) (lf 34408054840) (lf 34157225194) (lf 34157225194))) (node (node (lf 7821947101064334) (lf 26894727240) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 102985) (lf 17065011376168) (lf 102985) (lf 102985)) (node (lf 64346853) (lf 17620139024392) (lf 64346853) (lf 64346853)) (node (lf 214297) (lf 8315216432485414) (lf 214297) (lf 214297)))) (node (node (node (lf 52236935) (lf 215387) (lf 8599306777960516) (lf 52236935)) (node (lf 24876765833) (lf 33323806784) (lf 24876765833) (lf 24876765833)) (node (lf 8389164252632206) (lf 8458432923343948) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32274502860) (lf 17624971929612) (lf 32274502860) (lf 32274502860))) (node (node (lf 38084231) (lf 24470429750) (lf 38084231) (lf 38084231)) (node (lf 91813) (lf 20433633304) (lf 91813) (lf 91813)) (node (lf 126687) (lf 28366684210) (lf 126687) (lf 126687)) (node (lf 32828005) (lf 16377289169956) (lf 32828005) (lf 32828005))) (node (node (lf 78361) (lf 26213939230) (lf 78361) (lf 78361)) (node (lf 33325631) (lf 8739764289181726) (lf 33325631) (lf 33325631)) (node (lf 12391577405141072) (lf 11291504691208) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 34560929519) (lf 16386415975528) (lf 34560929519) (lf 34560929519))) (node (node (lf 18979) (lf 16522790363232) (lf 18979) (lf 18979)) (node (lf 31325523593) (lf 7895342573983798) (lf 31325523593) (lf 31325523593)) (node (lf 61198023) (lf 8313701114325004) (lf 61198023) (lf 61198023)) (node (lf 207143) (lf 6274935689863210) (lf 207143) (lf 207143))))) (node (node (node (node (lf 69253) (lf 222127) (lf 8315767530480688) (lf 69253)) (node (lf 5299825683971458054) (lf 20438876184) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 61709003) (lf 14045636759616) (lf 61709003) (lf 61709003)) (node (lf 33483510503) (lf 8314800625960972) (lf 33483510503) (lf 33483510503))) (node (node (lf 27017941637) (lf 200045) (lf 27017941637) (lf 27017941637)) (node (lf 28598797) (lf 16522776993888) (lf 28598797) (lf 28598797)) (node (lf 30253883081) (lf 17072527568992) (lf 30253883081) (lf 30253883081)) (node (lf 8953355324476622) (lf 6486038165872654) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 28093784717) (lf 11222520970264) (lf 28093784717) (lf 28093784717)) (node (lf 33201943223) (lf 15413596438552) (lf 33201943223) (lf 33201943223)) (node (lf 65385161) (lf 34418281510) (lf 65385161) (lf 65385161)) (node (lf 127609) (lf 16240655521834) (lf 127609) (lf 127609))) (node (node (lf 79387) (lf 16517144830006) (lf 79387) (lf 79387)) (node (lf 99907) (lf 7893828866436136) (lf 99907) (lf 99907)) (node (lf 118501) (lf 6203875186985992) (lf 118501) (lf 118501)) (node (lf 199939) (lf 7330053738222628) (lf 199939) (lf 199939)))) (node (node (node (lf 9703941) (lf 212301) (lf 17618538891312) (lf 9703941)) (node (lf 14105727527) (lf 16513918623774) (lf 14105727527) (lf 14105727527)) (node (lf 5984586550283110412) (lf 27681397824) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 8742248285049000) (lf 17615039779852) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 19682827) (lf 213369) (lf 19682827) (lf 19682827)) (node (lf 50155151) (lf 7892177451498520) (lf 50155151) (lf 50155151)) (node (lf 8458639374389392) (lf 14523468636172) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 34557255401) (lf 13078214245396) (lf 34557255401) (lf 34557255401))) (node (node (lf 7400970914441363) (lf 16518886776856) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664849433) (lf 11566111019038) (lf 7664849433) (lf 7664849433)) (node (lf 128735) (lf 15350798256184) (lf 128735) (lf 128735)) (node (lf 9024343486091480) (lf 14317583900722) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 82573) (lf 32255041600) (lf 82573) (lf 82573)) (node (lf 8036082504795268) (lf 8458015774642216) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28627557) (lf 6908799584595976) (lf 28627557) (lf 28627557)) (node (lf 199949) (lf 7331428127767588) (lf 199949) (lf 199949)))) (node (node (node (lf 51726981) (lf 214357) (lf 8319479455993912) (lf 51726981)) (node (lf 22726658697) (lf 14043238668342) (lf 22726658697) (lf 22726658697)) (node (lf 14918915599) (lf 8458432386473032) (lf 14918915599) (lf 14918915599)) (node (lf 121453) (lf 8386543760207884) (lf 121453) (lf 121453))) (node (node (lf 53813901) (lf 211867) (lf 53813901) (lf 53813901)) (node (lf 63267497) (lf 7260508016634904) (lf 63267497) (lf 63267497)) (node (lf 60999) (lf 34418269198) (lf 60999) (lf 60999)) (node (lf 9023792654438608) (lf 17623363407892) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 8138247) (lf 13765814292510) (lf 8138247) (lf 8138247)) (node (lf 65368729) (lf 21238939678) (lf 65368729) (lf 65368729)) (node (lf 115421) (lf 5990982246471688) (lf 115421) (lf 115421)) (node (lf 26130210412636) (lf 16793095694398) (lf 26130210412636) (lf 26130210412636))) (node (node (lf 7824008685366414) (lf 16520106008652) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14114132549) (lf 14043220836406) (lf 14114132549) (lf 14114132549)) (node (lf 64342693) (lf 5780013988191244) (lf 64342693) (lf 64342693)) (node (lf 213279) (lf 8315628749348902) (lf 213279) (lf 213279)))) (node (node (node (lf 6977933276680327) (lf 213345) (lf 17623912863812) (lf 6977933276680327)) (node (lf 6486041818646664) (lf 14183093541960) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 10892384841) (lf 8952251086848076) (lf 10892384841) (lf 10892384841)) (node (lf 17075330639) (lf 11428945218574) (lf 17075330639) (lf 17075330639))) (node (node (lf 41754251) (lf 42803264) (lf 41754251) (lf 41754251)) (node (lf 94869) (lf 8458013627158552) (lf 94869) (lf 94869)) (node (lf 126615) (lf 31730778220) (lf 126615) (lf 126615)) (node (lf 33350345956) (lf 12116950016038) (lf 33350345956) (lf 33350345956))) (node (node (lf 9855475836790792) (lf 26216529960) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16543263) (lf 8458426749328414) (lf 16543263) (lf 16543263)) (node (lf 34553051857) (lf 12253577372680) (lf 34553051857) (lf 34553051857)) (node (lf 34291441343) (lf 16799269709932) (lf 34291441343) (lf 34291441343))) (node (node (lf 84643) (lf 30115952736) (lf 84643) (lf 84643)) (node (lf 29178038921) (lf 8950873744513078) (lf 29178038921) (lf 29178038921)) (node (lf 64868007) (lf 11703822603276) (lf 64868007) (lf 64868007)) (node (lf 208179) (lf 7330466860392490) (lf 208179) (lf 208179))))) (node (node (node (node (lf 71303) (lf 204101) (lf 8175442357940272) (lf 71303)) (node (lf 24606232199) (lf 15413601681432) (lf 24606232199) (lf 24606232199)) (node (lf 105037) (lf 17069305270336) (lf 105037) (lf 105037)) (node (lf 32407669449) (lf 6203875723856908) (lf 32407669449) (lf 32407669449))) (node (node (lf 27022140041) (lf 205711) (lf 27022140041) (lf 27022140041)) (node (lf 46487183) (lf 17074680295536) (lf 46487183) (lf 46487183)) (node (lf 30253883025) (lf 8953905186140272) (lf 30253883025) (lf 30253883025)) (node (lf 15195757105) (lf 8175437794537486) (lf 15195757105) (lf 15195757105))) (node (node (lf 28097979017) (lf 21917368344) (lf 28097979017) (lf 28097979017)) (node (lf 24608853655) (lf 8953343619162136) (lf 24608853655) (lf 24608853655)) (node (lf 47691) (lf 15349185540144) (lf 47691) (lf 47691)) (node (lf 13237654830231608) (lf 12255731147824) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 13843) (lf 26220230710) (lf 13843) (lf 13843)) (node (lf 101059) (lf 8949360036965416) (lf 101059) (lf 101059)) (node (lf 117411) (lf 8385306272746504) (lf 117411) (lf 117411)) (node (lf 204035) (lf 17615046071332) (lf 204035) (lf 204035)))) (node (node (node (lf 18094597) (lf 221517) (lf 8390122004863024) (lf 18094597)) (node (lf 7663276581) (lf 12529531120680) (lf 7663276581) (lf 7663276581)) (node (lf 29717011085) (lf 30097326144) (lf 29717011085) (lf 29717011085)) (node (lf 28628523) (lf 6908250365648908) (lf 28628523) (lf 28628523))) (node (node (lf 53287563) (lf 219513) (lf 53287563) (lf 53287563)) (node (lf 13080367549582) (lf 8947708622027800) (lf 13080367549582) (lf 13080367549582)) (node (lf 124627) (lf 15349981412364) (lf 124627) (lf 124627)) (node (lf 34557255345) (lf 16239310198804) (lf 34557255345) (lf 34557255345))) (node (node (lf 18969802318852) (lf 20433634840) (lf 18969802318852) (lf 18969802318852)) (node (lf 16257413673) (lf 7190140077239326) (lf 16257413673) (lf 16257413673)) (node (lf 128715) (lf 16247776925758) (lf 128715) (lf 128715)) (node (lf 9024343482937528) (lf 34406481970) (lf 9024343482937528) (lf 9024343482937528))) (node (node (lf 15139800164492) (lf 42793024) (lf 15139800164492) (lf 15139800164492)) (node (lf 20746823) (lf 14041354377256) (lf 20746823) (lf 20746823)) (node (lf 28625477) (lf 7331836686534664) (lf 28625477) (lf 28625477)) (node (lf 203023) (lf 8317827504185380) (lf 203023) (lf 203023)))) (node (node (node (lf 10228231) (lf 210263) (lf 8317006360119358) (lf 10228231)) (node (lf 31319216807) (lf 17066895667254) (lf 31319216807) (lf 31319216807)) (node (lf 6020685853485732878) (lf 15420038889544) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29678157) (lf 8316999649232908) (lf 29678157) (lf 29678157))) (node (node (lf 10611334663) (lf 219519) (lf 10611334663) (lf 10611334663)) (node (lf 91699) (lf 12527378394136) (lf 91699) (lf 91699)) (node (lf 114393) (lf 34418272276) (lf 114393) (lf 114393)) (node (lf 30729779) (lf 12116681580580) (lf 30729779) (lf 30729779))) (node (node (lf 40185479) (lf 14182426123294) (lf 40185479) (lf 40185479)) (node (lf 21586250322970) (lf 7895064474849310) (lf 21586250322970) (lf 21586250322970)) (node (lf 65119) (lf 8313150821636104) (lf 65119) (lf 65119)) (node (lf 13449173917031518) (lf 16244145182788) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 21650813585) (lf 17482170301516) (lf 21650813585) (lf 21650813585)) (node (lf 5912387943877872708) (lf 17066889347126) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 27577927) (lf 6905913903422476) (lf 27577927) (lf 27577927)) (node (lf 220447) (lf 17616925650982) (lf 220447) (lf 220447)))) (node (node (node (lf 9293625257364484) (lf 220075) (lf 8390129521055848) (lf 9293625257364484)) (node (lf 8175442375036040) (lf 26881357896) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 15187877449) (lf 17069843214412) (lf 15187877449) (lf 15187877449)) (node (lf 12886153900119118) (lf 16789064443918) (lf 12886153900119118) (lf 12886153900119118))) (node (node (lf 27824823943) (lf 27431608396) (lf 27824823943) (lf 27824823943)) (node (lf 125589) (lf 7895338547451928) (lf 125589) (lf 125589)) (node (lf 45641) (lf 15346766466084) (lf 45641) (lf 45641)) (node (lf 31780407) (lf 14315973287974) (lf 31780407) (lf 31780407))) (node (node (lf 9857679021583368) (lf 15419379335208) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 50163359) (lf 8459663699918878) (lf 50163359) (lf 50163359)) (node (lf 34553045665) (lf 14315161690120) (lf 34553045665) (lf 34553045665)) (node (lf 9024755801373886) (lf 34423783540) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 84517) (lf 17074693664880) (lf 84517) (lf 84517)) (node (lf 31329718921) (lf 14180672379958) (lf 31329718921) (lf 31329718921)) (node (lf 16270021223) (lf 13490529011724) (lf 16270021223) (lf 16270021223)) (node (lf 198969) (lf 17615852953642) (lf 198969) (lf 198969))))) (node (node (node (node (lf 75403) (lf 211273) (lf 17616928272432) (lf 75403)) (node (lf 8104935117636742) (lf 17475185998872) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 14651005509) (lf 15420568410176) (lf 14651005509) (lf 14651005509)) (node (lf 33483510441) (lf 8385306809617420) (lf 33483510441) (lf 33483510441))) (node (node (lf 7048438653193348) (lf 215409) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 62743207) (lf 17488070900856) (lf 62743207) (lf 62743207)) (node (lf 32405562061) (lf 15349980363784) (lf 32405562061) (lf 32405562061)) (node (lf 15195230769) (lf 8319473818849294) (lf 15195230769) (lf 15195230769))) (node (node (lf 7330465535302796) (lf 14044985595928) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 8668436978558102) (lf 6415121812836382) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 38427) (lf 15972895346736) (lf 38427) (lf 38427)) (node (lf 33485089513) (lf 14317315465264) (lf 33485089513) (lf 33485089513))) (node (node (lf 41760403) (lf 27423184960) (lf 41760403) (lf 41760403)) (node (lf 20222533) (lf 15415736565800) (lf 20222533) (lf 20222533)) (node (lf 118435) (lf 17615038731272) (lf 118435) (lf 118435)) (node (lf 220075) (lf 8174890991509540) (lf 220075) (lf 220075)))) (node (node (node (lf 37032581) (lf 216399) (lf 8317829383233586) (lf 37032581)) (node (lf 14107824677) (lf 14178798574632) (lf 14107824677) (lf 14107824677)) (node (lf 7754883078391948) (lf 17486992433216) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62248651) (lf 8597100238495756) (lf 62248651) (lf 62248651))) (node (node (lf 53302923) (lf 211325) (lf 53302923) (lf 53302923)) (node (lf 16380783053966) (lf 7259545943953432) (lf 16380783053966) (lf 16380783053966)) (node (lf 23376993224724) (lf 16385202773004) (lf 23376993224724) (lf 23376993224724)) (node (lf 32408720049) (lf 6204151675507732) (lf 32408720049) (lf 32408720049))) (node (node (lf 40184453) (lf 17475181250072) (lf 40184453) (lf 40184453)) (node (lf 48590505) (lf 12528183700510) (lf 48590505) (lf 48590505)) (node (lf 113245) (lf 16799286225004) (lf 113245) (lf 113245)) (node (lf 64123) (lf 15967656661048) (lf 64123) (lf 64123))) (node (node (lf 10069198377858062) (lf 14183106911304) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 54366919) (lf 8952246255009832) (lf 54366919) (lf 54366919)) (node (lf 62247653) (lf 8177086256685064) (lf 62247653) (lf 62247653)) (node (lf 199957) (lf 8601226628356132) (lf 199957) (lf 199957)))) (node (node (node (lf 18632199) (lf 218455) (lf 17623911290942) (lf 18632199)) (node (lf 23800924809) (lf 27418204224) (lf 23800924809) (lf 23800924809)) (node (lf 32132931215) (lf 8953350061613128) (lf 32132931215) (lf 32132931215)) (node (lf 32408718029) (lf 8388193027661836) (lf 32408718029) (lf 32408718029))) (node (node (lf 21378702987) (lf 26212376600) (lf 21378702987) (lf 21378702987)) (node (lf 63794867) (lf 14176633782296) (lf 63794867) (lf 63794867)) (node (lf 108231) (lf 28364587050) (lf 108231) (lf 108231)) (node (lf 8813030826419378) (lf 13491071125540) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41758343) (lf 16518888349726) (lf 41758343) (lf 41758343)) (node (lf 21594303386650) (lf 8950595645378590) (lf 21594303386650) (lf 21594303386650)) (node (lf 130783) (lf 7328125834763272) (lf 130783) (lf 130783)) (node (lf 6885977045520137278) (lf 16245755795536) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 59064985) (lf 17070130262094) (lf 59064985) (lf 59064985)) (node (lf 5912387943877871624) (lf 8458017653690422) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29150759) (lf 11015017211916) (lf 29150759) (lf 29150759)) (node (lf 208165) (lf 8317827772620838) (lf 208165) (lf 208165)))) (node (node (node (lf 22720877191) (lf 207203) (lf 22720877191) (lf 22720877191)) (node (lf 12867109) (lf 16520092639308) (lf 12867109) (lf 12867109)) (node (lf 15192072781) (lf 8952251355283534) (lf 15192072781) (lf 15192072781)) (node (lf 34288819943) (lf 6696319766251534) (lf 34288819943) (lf 34288819943))) (node (node (lf 23794622093) (lf 30115962976) (lf 23794622093) (lf 23794622093)) (node (lf 7664854567) (lf 8950869717981208) (lf 7664854567) (lf 7664854567)) (node (lf 31769177) (lf 15349182394404) (lf 31769177) (lf 31769177)) (node (lf 66974455) (lf 16789874468902) (lf 66974455) (lf 66974455))) (node (node (lf 24872563337) (lf 24470388790) (lf 24872563337) (lf 24872563337)) (node (lf 34141465758) (lf 8742238190362654) (lf 34141465758) (lf 34141465758)) (node (lf 9022690991120544) (lf 16789062871048) (lf 9022690991120544) (lf 9022690991120544)) (node (lf 34560926433) (lf 7329778860313636) (lf 34560926433) (lf 34560926433))) (node (node (lf 44386949) (lf 17487010528368) (lf 44386949) (lf 44386949)) (node (lf 8177644761352328) (lf 15417622970422) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 15194165801) (lf 34401753100) (lf 15194165801) (lf 15194165801)) (node (lf 219451) (lf 8316591358901290) (lf 219451) (lf 219451)))))) (node (node (node (node (node (lf 34309) (lf 217409) (lf 8390121199556650) (lf 34309)) (node (lf 10347921624810502) (lf 10878116183064) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 28089931) (lf 17066890424374) (lf 28089931) (lf 28089931)) (node (lf 6489412817325690920) (lf 6696319497816076) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 22720877189) (lf 204137) (lf 22720877189) (lf 22720877189)) (node (lf 28595725) (lf 17070116892750) (lf 28595725) (lf 28595725)) (node (lf 28105874121) (lf 8742247048732768) (lf 28105874121) (lf 28105874121)) (node (lf 66969323) (lf 8314938333350926) (lf 66969323) (lf 66969323))) (node (node (lf 28097979023) (lf 42803324) (lf 28097979023) (lf 28097979023)) (node (lf 5588619561984085014) (lf 8951007156935704) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59093705) (lf 15348109172774) (lf 59093705) (lf 59093705)) (node (lf 66973415) (lf 13491876431914) (lf 66973415) (lf 66973415))) (node (node (lf 7612489329617032) (lf 14182432414774) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 42966744112) (lf 17475986585630) (lf 42966744112) (lf 42966744112)) (node (lf 52803) (lf 8174062599686152) (lf 52803) (lf 52803)) (node (lf 17695061958880) (lf 6204153822991396) (lf 17695061958880) (lf 17695061958880)))) (node (node (node (lf 68101) (lf 200011) (lf 7331842055243824) (lf 68101)) (node (lf 14103629349) (lf 14040017442846) (lf 14103629349) (lf 14103629349)) (node (lf 5984022775292528652) (lf 15420836846656) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8460291869348008) (lf 7330050516997132) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 3938827) (lf 205173) (lf 3938827) (lf 3938827)) (node (lf 44912271) (lf 7047752515075096) (lf 44912271) (lf 44912271)) (node (lf 32401363601) (lf 29972568076) (lf 32401363601) (lf 32401363601)) (node (lf 12955628752379952) (lf 12116141563924) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 7089683) (lf 15419375140888) (lf 7089683) (lf 7089683)) (node (lf 8739122729) (lf 7892865451577374) (lf 8739122729) (lf 8739122729)) (node (lf 128733) (lf 34418287666) (lf 128733) (lf 128733)) (node (lf 34559349465) (lf 34405957680) (lf 34559349465) (lf 34559349465))) (node (node (lf 79501) (lf 30107549760) (lf 79501) (lf 79501)) (node (lf 30789700229) (lf 7191378370007080) (lf 30789700229) (lf 30789700229)) (node (lf 124579) (lf 8385993467518984) (lf 124579) (lf 124579)) (node (lf 204041) (lf 8175440747327524) (lf 204041) (lf 204041)))) (node (node (node (lf 51714693) (lf 209233) (lf 8176268065409080) (lf 51714693)) (node (lf 14107824649) (lf 17477333482536) (lf 14107824649) (lf 14107824649)) (node (lf 106063) (lf 8458294947518536) (lf 106063) (lf 106063)) (node (lf 65918635) (lf 7331012589678604) (lf 65918635) (lf 65918635))) (node (node (lf 27552717451) (lf 219517) (lf 27552717451) (lf 27552717451)) (node (lf 29655601) (lf 8948395816800280) (lf 29655601) (lf 29655601)) (node (lf 61017) (lf 15348102881294) (lf 61017) (lf 61017)) (node (lf 34557252273) (lf 8316176089247764) (lf 34557252273) (lf 34557252273))) (node (node (lf 8139287) (lf 13424767036446) (lf 8139287) (lf 8139287)) (node (lf 33468804761) (lf 15414394388510) (lf 33468804761) (lf 33468804761)) (node (lf 64093) (lf 11013942417416) (lf 64093) (lf 64093)) (node (lf 13378667733375068) (lf 13494560786494) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 7824008820896918) (lf 17481641819208) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 14112034373) (lf 8953895522463784) (lf 14112034373) (lf 14112034373)) (node (lf 62245573) (lf 8389841758244872) (lf 62245573) (lf 62245573)) (node (lf 218393) (lf 6486041387098150) (lf 218393) (lf 218393)))) (node (node (node (lf 52240007) (lf 218459) (lf 8319481066606660) (lf 52240007)) (node (lf 31321318057) (lf 37812288) (lf 31321318057) (lf 31321318057)) (node (lf 8389164252630158) (lf 8459669873934412) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 31871060172) (lf 11015017736206) (lf 31871060172) (lf 31871060172))) (node (node (lf 41755279) (lf 24465409590) (lf 41755279) (lf 41755279)) (node (lf 91797) (lf 17475181248536) (lf 91797) (lf 91797)) (node (lf 114327) (lf 29977296946) (lf 114327) (lf 114327)) (node (lf 13097123769017444) (lf 16789606033444) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 3361483273) (lf 17476666063902) (lf 3361483273) (lf 3361483273)) (node (lf 8740695583) (lf 14040012199966) (lf 8740695583) (lf 8740695583)) (node (lf 24202299619416) (lf 11428943645704) (lf 24202299619416) (lf 24202299619416)) (node (lf 34560929471) (lf 16798732839016) (lf 34560929471) (lf 34560929471))) (node (node (lf 20003) (lf 17072537792608) (lf 20003) (lf 20003)) (node (lf 31327621829) (lf 8458292531599414) (lf 31327621829) (lf 31327621829)) (node (lf 61197991) (lf 8384069859026956) (lf 61197991) (lf 61197991)) (node (lf 208167) (lf 6486041923969066) (lf 208167) (lf 208167))))) (node (node (node (node (lf 71301) (lf 198981) (lf 6697698719199280) (lf 71301)) (node (lf 10351222038742022) (lf 13764334227480) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 53843595) (lf 14183076237376) (lf 53843595) (lf 53843595)) (node (lf 33481412297) (lf 8385169370662924) (lf 33481412297) (lf 33481412297))) (node (node (lf 27022135941) (lf 197999) (lf 27022135941) (lf 27022135941)) (node (lf 28592653) (lf 17072532811872) (lf 28592653) (lf 28592653)) (node (lf 32401366729) (lf 8953903038656608) (lf 32401366729) (lf 32401366729)) (node (lf 123505) (lf 6908250634084366) (lf 123505) (lf 123505))) (node (node (lf 28097979021) (lf 13421544225816) (lf 28097979021) (lf 28097979021)) (node (lf 24878337687) (lf 8952244107526168) (lf 24878337687) (lf 24878337687)) (node (lf 56988313) (lf 15348110221354) (lf 56988313) (lf 56988313)) (node (lf 16271069753) (lf 16378094476330) (lf 16271069753) (lf 16271069753))) (node (node (lf 8140307) (lf 16518894641206) (lf 8140307) (lf 8140307)) (node (lf 35395) (lf 8456778824051752) (lf 35395) (lf 35395)) (node (lf 120549) (lf 7329775102217224) (lf 120549) (lf 120549)) (node (lf 201607) (lf 8315216164049956) (lf 201607) (lf 201607)))) (node (node (node (lf 18092549) (lf 215373) (lf 8317829114798128) (lf 18092549)) (node (lf 7661178377) (lf 17063674441758) (lf 7661178377) (lf 7661178377)) (node (lf 28105348749) (lf 17482429013056) (lf 28105348749) (lf 28105348749)) (node (lf 120427) (lf 6274931663331340) (lf 120427) (lf 120427))) (node (node (lf 37558923) (lf 214393) (lf 37558923) (lf 37558923)) (node (lf 62750375) (lf 8455127409114136) (lf 62750375) (lf 62750375)) (node (lf 8459670569719952) (lf 15348102357004) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 32409244369) (lf 13490531108884) (lf 32409244369) (lf 32409244369))) (node (node (lf 76309) (lf 17062862816792) (lf 76309) (lf 76309)) (node (lf 16255315497) (lf 8948396622106654) (lf 16255315497) (lf 16255315497)) (node (lf 114331) (lf 15972897443896) (lf 114331) (lf 114331)) (node (lf 9024343486091448) (lf 15966851354674) (lf 9024343486091448) (lf 9024343486091448))) (node (node (lf 113313) (lf 32263430208) (lf 113313) (lf 113313)) (node (lf 15694935983236) (lf 13766476468264) (lf 15694935983236) (lf 15694935983236)) (node (lf 27576901) (lf 7331012052807688) (lf 27576901) (lf 27576901)) (node (lf 203021) (lf 8316590553594916) (lf 203021) (lf 203021)))) (node (node (node (lf 6907426824589445) (lf 217429) (lf 8389848200695864) (lf 6907426824589445)) (node (lf 31317118629) (lf 14180677622838) (lf 31317118629) (lf 31317118629)) (node (lf 14918913551) (lf 14183088299080) (lf 14918913551) (lf 14918913551)) (node (lf 32823915) (lf 17616918835212) (lf 32823915) (lf 32823915))) (node (node (lf 53811845) (lf 213375) (lf 53811845) (lf 53811845)) (node (lf 63267473) (lf 7893826718952472) (lf 63267473) (lf 63267473)) (node (lf 60951) (lf 28361959444) (lf 60951) (lf 60951)) (node (lf 8495820645179568) (lf 8390118246766612) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 14433815) (lf 13770109259806) (lf 14433815) (lf 14433815)) (node (lf 33468797593) (lf 17475986554910) (lf 33468797593) (lf 33468797593)) (node (lf 113357) (lf 6202088480577544) (lf 113357) (lf 113357)) (node (lf 13378667733375068) (lf 34409627710) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 42286745) (lf 17069861826636) (lf 42286745) (lf 42286745)) (node (lf 10890807817) (lf 14180660314166) (lf 10890807817) (lf 10890807817)) (node (lf 60132005) (lf 5850382732893196) (lf 60132005) (lf 60132005)) (node (lf 215327) (lf 17615851905062) (lf 215327) (lf 215327)))) (node (node (node (lf 70153) (lf 215393) (lf 8319482677219408) (lf 70153)) (node (lf 8175442375036068) (lf 15420044132424) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 13040393805) (lf 8742244364378188) (lf 13040393805) (lf 13040393805)) (node (lf 17074804303) (lf 11703823127566) (lf 17074804303) (lf 17074804303))) (node (node (lf 27824823947) (lf 51191872) (lf 27824823947) (lf 27824823947)) (node (lf 125625) (lf 8739488605966360) (lf 125625) (lf 125625)) (node (lf 8670640303869078) (lf 31733923948) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 126583) (lf 12254388970534) (lf 126583) (lf 126583))) (node (node (lf 9857674860046344) (lf 14044989790248) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33324599) (lf 8739901728136222) (lf 33324599) (lf 33324599)) (node (lf 34553049809) (lf 12665894236168) (lf 34553049809) (lf 34553049809)) (node (lf 9024756340350174) (lf 34421686380) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 85667) (lf 17484854656096) (lf 85667) (lf 85667)) (node (lf 31325522569) (lf 7895480012938294) (lf 31325522569) (lf 31325522569)) (node (lf 60657319) (lf 12116139466764) (lf 60657319) (lf 60657319)) (node (lf 210231) (lf 8174891796815914) (lf 210231) (lf 210231))))) (node (node (node (node (lf 75399) (lf 206149) (lf 8316179847344176) (lf 75399)) (node (lf 48057991) (lf 16513113317400) (lf 48057991) (lf 48057991)) (node (lf 10891859525) (lf 26876088384) (lf 10891859525) (lf 10891859525)) (node (lf 33481411273) (lf 6907563170876428) (lf 33481411273) (lf 33481411273))) (node (node (lf 27022144137) (lf 209263) (lf 27022144137) (lf 27022144137)) (node (lf 62743211) (lf 32250067056) (lf 62743211) (lf 62743211)) (node (lf 32401366673) (lf 17486992439408) (lf 32401366673) (lf 32401366673)) (node (lf 15195755089) (lf 8316175283941390) (lf 15195755089) (lf 15195755089))) (node (node (lf 6203464102779016) (lf 26212335640) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 33199842983) (lf 17062863892504) (lf 33199842983) (lf 33199842983)) (node (lf 63069) (lf 15349990849584) (lf 63069) (lf 63069)) (node (lf 6777679273082794040) (lf 12668048011312) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 81563) (lf 17480967322678) (lf 81563) (lf 81563)) (node (lf 102083) (lf 13766462832680) (lf 102083) (lf 102083)) (node (lf 120551) (lf 6204150064894984) (lf 120551) (lf 120551)) (node (lf 206083) (lf 6486041118662692) (lf 206083) (lf 206083)))) (node (node (node (lf 9710085) (lf 210255) (lf 8601228238968880) (lf 9710085)) (node (lf 6587435529) (lf 22586359848) (lf 6587435529) (lf 6587435529)) (node (lf 31864494733) (lf 17484844941376) (lf 31864494733) (lf 31864494733)) (node (lf 29152811) (lf 7330462833860620) (lf 29152811) (lf 29152811))) (node (node (lf 40705675) (lf 221561) (lf 40705675) (lf 40705675)) (node (lf 16380783056038) (lf 6415121007530008) (lf 16380783056038) (lf 16380783056038)) (node (lf 108179) (lf 15352397340684) (lf 108179) (lf 108179)) (node (lf 32409232049) (lf 16789066016788) (lf 32409232049) (lf 32409232049))) (node (node (lf 40184467) (lf 26212366360) (lf 40184467) (lf 40184467)) (node (lf 16257413657) (lf 7893827524258846) (lf 16257413657) (lf 16257413657)) (node (lf 104091) (lf 34418293822) (lf 104091) (lf 104091)) (node (lf 9024343214502072) (lf 13081438616632) (lf 9024343214502072) (lf 9024343214502072))) (node (node (lf 81439) (lf 51181632) (lf 81439) (lf 81439)) (node (lf 27038279) (lf 8459665042096168) (lf 27038279) (lf 27038279)) (node (lf 28625445) (lf 8176261622958088) (lf 28625445) (lf 28625445)) (node (lf 206095) (lf 8319476771639332) (lf 206095) (lf 206095)))) (node (node (node (lf 6036999) (lf 213335) (lf 8317830993846334) (lf 6036999)) (node (lf 31321313959) (lf 24465438774) (lf 31321313959) (lf 31321313959)) (node (lf 6020685853485730830) (lf 8952250549977160) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32823885) (lf 8387368393934860) (lf 32823885) (lf 32823885))) (node (node (lf 18564731638790) (lf 221567) (lf 18564731638790) (lf 18564731638790)) (node (lf 14444051) (lf 8949357889481752) (lf 14444051) (lf 14444051)) (node (lf 111303) (lf 28363014180) (lf 111303) (lf 111303)) (node (lf 65923827) (lf 12254120535076) (lf 65923827) (lf 65923827))) (node (node (lf 48050839) (lf 15415081746462) (lf 48050839) (lf 48050839)) (node (lf 21594306536490) (lf 8458014432464926) (lf 21594306536490) (lf 21594306536490)) (node (lf 48671) (lf 8383519566338056) (lf 48671) (lf 48671)) (node (lf 13449173917023294) (lf 16793901000772) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 30241275545) (lf 17482178690124) (lf 30241275545) (lf 30241275545)) (node (lf 5911824443228325896) (lf 24460165174) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577895) (lf 8172551308057612) (lf 27577895) (lf 27577895)) (node (lf 198949) (lf 7331428396203046) (lf 198949) (lf 198949)))) (node (node (node (lf 9293627404848132) (lf 221537) (lf 17624996046952) (lf 9293627404848132)) (node (lf 8175442375035016) (lf 17481628449864) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 15192072783) (lf 8953900354302028) (lf 15192072783) (lf 15192072783)) (node (lf 12886153900117070) (lf 5851894829828110) (lf 12886153900117070) (lf 12886153900117070))) (node (node (lf 54345359) (lf 27700043854) (lf 54345359) (lf 54345359)) (node (lf 16792295131284) (lf 8458288505067544) (lf 16792295131284) (lf 16792295131284)) (node (lf 62041) (lf 15347303339044) (lf 62041) (lf 62041)) (node (lf 33353331) (lf 15965240741926) (lf 33353331) (lf 33353331))) (node (node (lf 9857679021582344) (lf 22591371304) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 66944695) (lf 8741138678726686) (lf 66944695) (lf 66944695)) (node (lf 9022690991124688) (lf 15964429144072) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 8989227831901374) (lf 5992772710976548) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 10766853) (lf 32255047792) (lf 10766853) (lf 10766853)) (node (lf 8177645701663940) (lf 8951011183467574) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16270021221) (lf 15964430192652) (lf 16270021221) (lf 16270021221)) (node (lf 205113) (lf 8175441552633898) (lf 205113) (lf 205113))))) (node (node (node (node (lf 83595) (lf 213321) (lf 8175854674803760) (lf 83595)) (node (lf 86569) (lf 11566116261918) (lf 86569) (lf 86569)) (node (lf 10891856397) (lf 16520084232256) (lf 10891856397) (lf 10891856397)) (node (lf 32407655081) (lf 6204150601765900) (lf 32407655081) (lf 32407655081))) (node (node (lf 7048439726935172) (lf 216433) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 50160271) (lf 34129116284) (lf 50160271) (lf 50160271)) (node (lf 30253882001) (lf 14527762571272) (lf 30253882001) (lf 30253882001)) (node (lf 12955629021876304) (lf 8390117441460238) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 7330465535302792) (lf 14182424550424) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 8668024526163094) (lf 11566095290398) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 63003) (lf 16247773255728) (lf 63003) (lf 63003)) (node (lf 34559356649) (lf 15966582919216) (lf 34559356649) (lf 34559356649))) (node (node (lf 41760395) (lf 27431573568) (lf 41760395) (lf 41760395)) (node (lf 19171845) (lf 16515252387880) (lf 19171845) (lf 19171845)) (node (lf 124651) (lf 6697143594672136) (lf 124651) (lf 124651)) (node (lf 222127) (lf 8315628480913444) (lf 222127) (lf 222127)))) (node (node (node (lf 39129733) (lf 218447) (lf 8319478650687538) (lf 39129733)) (node (lf 14103628297) (lf 15415749165096) (lf 14103628297) (lf 14103628297)) (node (lf 8317833031813260) (lf 33318563904) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62248619) (lf 17615845089292) (lf 62248619) (lf 62248619))) (node (node (lf 7118946179815563) (lf 212349) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 16380781481102) (lf 7892864646271000) (lf 16380781481102) (lf 16380781481102)) (node (lf 23380215509012) (lf 34418268172) (lf 23380215509012) (lf 23380215509012)) (node (lf 34557254353) (lf 8315214016566292) (lf 34557254353) (lf 34557254353))) (node (node (lf 78485) (lf 17480959458328) (lf 78485) (lf 78485)) (node (lf 48590489) (lf 8949358694788126) (lf 48590489) (lf 48590489)) (node (lf 49757) (lf 34421718636) (lf 49757) (lf 49757)) (node (lf 65147) (lf 16242534570040) (lf 65147) (lf 65147))) (node (node (lf 10069198377856014) (lf 15420057501768) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 52792967) (lf 8742239532539944) (lf 52792967) (lf 52792967)) (node (lf 64344805) (lf 8317823746088968) (lf 64344805) (lf 64344805)) (node (lf 205077) (lf 17623904475172) (lf 205077) (lf 205077)))) (node (node (node (lf 37556871) (lf 221527) (lf 17624179727422) (lf 37556871)) (node (lf 31319216805) (lf 27686640704) (lf 31319216805) (lf 31319216805)) (node (lf 32132402831) (lf 17069306343496) (lf 32132402831) (lf 32132402831)) (node (lf 16524545476812) (lf 8389842295115788) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 38084235) (lf 26213949470) (lf 38084235) (lf 38084235)) (node (lf 16654588003474) (lf 15413589082136) (lf 16654588003474) (lf 16654588003474)) (node (lf 126675) (lf 29975199786) (lf 126675) (lf 126675)) (node (lf 125557) (lf 14315704852516) (lf 125557) (lf 125557))) (node (node (lf 48053911) (lf 17064349200414) (lf 48053911) (lf 48053911)) (node (lf 97855) (lf 7262020650440734) (lf 97855) (lf 97855)) (node (lf 114335) (lf 8313288260590600) (lf 114335) (lf 114335)) (node (lf 34560931575) (lf 16795511613520) (lf 34560931575) (lf 34560931575))) (node (node (lf 59064977) (lf 27700033614) (lf 59064977) (lf 59064977)) (node (lf 31325523653) (lf 8739492632498230) (lf 31325523653) (lf 31325523653)) (node (lf 27037223) (lf 5991532539160588) (lf 27037223) (lf 27037223)) (node (lf 197927) (lf 8319477040074790) (lf 197927) (lf 197927)))) (node (node (node (lf 27015844487) (lf 209251) (lf 27015844487) (lf 27015844487)) (node (lf 12867085) (lf 17069848457292) (lf 12867085) (lf 12867085)) (node (lf 15192072777) (lf 8742244632813646) (lf 15192072777) (lf 15192072777)) (node (lf 63299303) (lf 8174063404992526) (lf 63299303) (lf 63299303))) (node (node (lf 28089589389) (lf 32255058032) (lf 28089589389) (lf 28089589389)) (node (lf 15986880051) (lf 7895475986406424) (lf 15986880051) (lf 15986880051)) (node (lf 25473561) (lf 15349987703844) (lf 25473561) (lf 25473561)) (node (lf 65400551) (lf 34403336230) (lf 65400551) (lf 65400551))) (node (node (lf 29173822089) (lf 26220199990) (lf 29173822089) (lf 29173822089)) (node (lf 8740696625) (lf 16513913380894) (lf 8740696625) (lf 8740696625)) (node (lf 9022690990071968) (lf 34401751048) (lf 9022690990071968) (lf 9022690990071968)) (node (lf 34559353569) (lf 8174203796737060) (lf 34559353569) (lf 34559353569))) (node (node (lf 60117669) (lf 33337178232) (lf 60117669) (lf 60117669)) (node (lf 8177645701663880) (lf 8952248134058038) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16267907625) (lf 5851894561392652) (lf 16267907625) (lf 16267907625)) (node (lf 209815) (lf 8317003675764778) (lf 209815) (lf 209815)))))) (node (node (node (node (node (lf 9735) (lf 219457) (lf 8601227433662506) (lf 9735)) (node (lf 10351222039006754) (lf 11565310955544) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 5948486421909898250) (lf 8953897401511990) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 6489413298765205544) (lf 7329638200133644) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 27015844485) (lf 207209) (lf 27015844485) (lf 27015844485)) (node (lf 12864013) (lf 27686664270) (lf 12864013) (lf 12864013)) (node (lf 30253883085) (lf 16522771751008) (lf 30253883085) (lf 30253883085)) (node (lf 66969319) (lf 6204150870201358) (lf 66969319) (lf 66969319))) (node (node (lf 23794621065) (lf 51191932) (lf 23794621065) (lf 23794621065)) (node (lf 24878343847) (lf 8459662894612504) (lf 24878343847) (lf 24878343847)) (node (lf 65389273) (lf 15349182918694) (lf 65389273) (lf 65389273)) (node (lf 66973367) (lf 14316510158890) (lf 66973367) (lf 66973367))) (node (node (lf 7612490269928584) (lf 15417633194038) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 21998972989488) (lf 12529510149160) (lf 21998972989488) (lf 21998972989488)) (node (lf 52771) (lf 8385168833792008) (lf 52771) (lf 52771)) (node (lf 34559090912) (lf 6485628801799204) (lf 34559090912) (lf 34559090912)))) (node (node (node (lf 3412485) (lf 203083) (lf 8317004481071152) (lf 3412485)) (node (lf 7663276583) (lf 14177456397342) (lf 7663276583) (lf 7663276583)) (node (lf 5984585725245949964) (lf 16520352668736) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 8741766846058664) (lf 8315212942824460) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 11279883) (lf 203659) (lf 11279883) (lf 11279883)) (node (lf 50157199) (lf 7188490004479000) (lf 50157199) (lf 50157199)) (node (lf 32405562001) (lf 15346491738124) (lf 32405562001) (lf 32405562001)) (node (lf 32409246441) (lf 12253580518420) (lf 32409246441) (lf 32409246441))) (node (node (lf 47000211) (lf 16514591809560) (lf 47000211) (lf 47000211)) (node (lf 8739122713) (lf 8455815409192990) (lf 8739122713) (lf 8739122713)) (node (lf 113307) (lf 14525359225912) (lf 113307) (lf 113307)) (node (lf 34559349433) (lf 12668316446770) (lf 34559349433) (lf 34559349433))) (node (node (lf 42281613) (lf 30115938368) (lf 42281613) (lf 42281613)) (node (lf 15695473642178) (lf 7261747114709032) (lf 15695473642178) (lf 15695473642178)) (node (lf 8530729332999330) (lf 17615844040712) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 206089) (lf 8316178236731428) (lf 206089) (lf 206089)))) (node (node (node (lf 43330181) (lf 211285) (lf 8177092699136056) (lf 43330181)) (node (lf 23800925861) (lf 24465408054) (lf 23800925861) (lf 23800925861)) (node (lf 10892383759) (lf 8739769926326344) (lf 10892383759) (lf 10892383759)) (node (lf 61707947) (lf 8175437526102028) (lf 61707947) (lf 61707947))) (node (node (lf 53811851) (lf 221565) (lf 53811851) (lf 53811851)) (node (lf 15183667753) (lf 12527362665496) (lf 15183667753) (lf 15183667753)) (node (lf 45591) (lf 15349981936654) (lf 45591) (lf 45591)) (node (lf 32407659185) (lf 17617726241812) (lf 32407659185) (lf 32407659185))) (node (node (lf 14430743) (lf 21918941214) (lf 14430743) (lf 14430743)) (node (lf 48583321) (lf 16513910210590) (lf 48583321) (lf 48583321)) (node (lf 32815693) (lf 5779876012365832) (lf 32815693) (lf 32815693)) (node (lf 26130210416748) (lf 16243339876414) (lf 26130210416748) (lf 26130210416748))) (node (node (lf 7824008820896910) (lf 14183643782220) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 9816541705) (lf 17477328762920) (lf 9816541705) (lf 9816541705)) (node (lf 62245541) (lf 8390116636153864) (lf 62245541) (lf 62245541)) (node (lf 220441) (lf 7330466323521574) (lf 220441) (lf 220441)))) (node (node (node (lf 43855495) (lf 207763) (lf 17623375990852) (lf 43855495)) (node (lf 31319216777) (lf 34129116224) (lf 31319216777) (lf 31319216777)) (node (lf 8389164117101710) (lf 8741144852742220) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32274499788) (lf 8313701382760462) (lf 32274499788) (lf 32274499788))) (node (node (lf 27824824975) (lf 26220240950) (lf 27824824975) (lf 27824824975)) (node (lf 125619) (lf 7191376222523416) (lf 125619) (lf 125619)) (node (lf 126663) (lf 29978869816) (lf 126663) (lf 126663)) (node (lf 65399539) (lf 34402811940) (lf 65399539) (lf 65399539))) (node (node (lf 7656975893) (lf 17480961031198) (lf 7656975893) (lf 7656975893)) (node (lf 17062723127) (lf 8950870523287582) (lf 17062723127) (lf 17062723127)) (node (lf 24202299619408) (lf 11703821554696) (lf 24202299619408) (lf 24202299619408)) (node (lf 34560925375) (lf 34420637800) (lf 34560925375) (lf 34560925375))) (node (node (lf 22051) (lf 17072546181216) (lf 22051) (lf 22051)) (node (lf 28104297097) (lf 8739767510407222) (lf 28104297097) (lf 28104297097)) (node (lf 62770887) (lf 11291505739788) (lf 62770887) (lf 62770887)) (node (lf 197939) (lf 6697148158074922) (lf 197939) (lf 197939))))) (node (node (node (node (lf 83589) (lf 200005) (lf 6908804953305136) (lf 83589)) (node (lf 48059047) (lf 14039212136472) (lf 48059047) (lf 48059047)) (node (lf 54367883) (lf 15420031537216) (lf 54367883) (lf 54367883)) (node (lf 33481412265) (lf 17614234470412) (lf 33481412265) (lf 33481412265))) (node (node (lf 22722978441) (lf 201071) (lf 22722978441) (lf 22722978441)) (node (lf 46487207) (lf 30102583392) (lf 46487207) (lf 46487207)) (node (lf 28105872017) (lf 17484844955744) (lf 28105872017) (lf 28105872017)) (node (lf 15195757161) (lf 7330463102296078) (lf 15195757161) (lf 15195757161))) (node (node (lf 23798817417) (lf 13422886408216) (lf 23798817417) (lf 23798817417)) (node (lf 33200369319) (lf 8742237385056280) (lf 33200369319) (lf 33200369319)) (node (lf 65385113) (lf 15349989276714) (lf 65385113) (lf 65385113)) (node (lf 13237654830239832) (lf 16790411339818) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 8140299) (lf 17068650459190) (lf 8140299) (lf 8140299)) (node (lf 36419) (lf 8738253802859560) (lf 36419) (lf 36419)) (node (lf 124645) (lf 8174200038640648) (lf 124645) (lf 124645)) (node (lf 201987) (lf 8385584908751908) (lf 201987) (lf 201987)))) (node (node (node (lf 5511685) (lf 216397) (lf 8388197859500080) (lf 5511685)) (node (lf 14107824679) (lf 21244213278) (lf 14107824679) (lf 14107824679)) (node (lf 27567950477) (lf 16522768597056) (lf 27567950477) (lf 27567950477)) (node (lf 29153899) (lf 6486037897437196) (lf 29153899) (lf 29153899))) (node (node (lf 40704651) (lf 215971) (lf 40704651) (lf 40704651)) (node (lf 62738063) (lf 8736602387921944) (lf 62738063) (lf 62738063)) (node (lf 8459670569717904) (lf 15349176102924) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 32409244337) (lf 14315164835860) (lf 32409244337) (lf 32409244337))) (node (node (lf 6564371) (lf 17068642594840) (lf 6564371) (lf 6564371)) (node (lf 16255315481) (lf 12528167971870) (lf 16255315481) (lf 16255315481)) (node (lf 128723) (lf 16247775352888) (lf 128723) (lf 128723)) (node (lf 9024343486083256) (lf 16241729263666) (lf 9024343486083256) (lf 9024343486083256))) (node (node (lf 76429) (lf 33328787520) (lf 76429) (lf 76429)) (node (lf 15695472854148) (lf 7895340694935592) (lf 15695472854148) (lf 15695472854148)) (node (lf 27576869) (lf 17616917786632) (lf 27576869) (lf 27576869)) (node (lf 197903) (lf 17617730436132) (lf 197903) (lf 197903)))) (node (node (node (lf 69127) (lf 218453) (lf 8390123078604856) (lf 69127)) (node (lf 24876765863) (lf 15417628213302) (lf 24876765863) (lf 24876765863)) (node (lf 6020685853485732934) (lf 8951013599386696) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16806894157) (lf 8316587332369420) (lf 16806894157) (lf 16806894157))) (node (node (lf 14038137640068) (lf 215423) (lf 14038137640068) (lf 14038137640068)) (node (lf 32392958609) (lf 8456776676568088) (lf 32392958609) (lf 32392958609)) (node (lf 12041176792206358) (lf 29972572180) (lf 12041176792206358) (lf 12041176792206358)) (node (lf 9023792654426288) (lf 11429486808100) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 40185491) (lf 14044987168798) (lf 40185491) (lf 40185491)) (node (lf 17067308306584) (lf 7191377027829790) (lf 17067308306584) (lf 17067308306584)) (node (lf 49759) (lf 6483563459385352) (lf 49759) (lf 49759)) (node (lf 26130208839772) (lf 14319999819844) (lf 26130208839772) (lf 26130208839772))) (node (node (lf 42286737) (lf 27423209548) (lf 42286737) (lf 42286737)) (node (lf 14112033289) (lf 15417615614006) (lf 14112033289) (lf 14112033289)) (node (lf 118375) (lf 5991120222297100) (lf 118375) (lf 118375)) (node (lf 217375) (lf 8175441015762982) (lf 217375) (lf 217375)))) (node (node (node (lf 9808654857) (lf 217441) (lf 8389851421921360) (lf 9808654857)) (node (lf 8174891678910600) (lf 16519555768392) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 15187877453) (lf 16520087396428) (lf 15187877453) (lf 15187877453)) (node (lf 12886153900119142) (lf 12116139991054) (lf 12886153900119142) (lf 12886153900119142))) (node (node (lf 54337163) (lf 26894737480) (lf 54337163) (lf 54337163)) (node (lf 84629) (lf 13764328984600) (lf 84629) (lf 84629)) (node (lf 111193) (lf 67217056) (lf 111193) (lf 111193)) (node (lf 31780467) (lf 12666705834022) (lf 31780467) (lf 31780467))) (node (node (lf 9857679021583380) (lf 14182428744744) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 33324575) (lf 14177451154462) (lf 33324575) (lf 33324575)) (node (lf 30255981217) (lf 13078211099656) (lf 30255981217) (lf 30255981217)) (node (lf 9024756340341950) (lf 16799538145390) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 87715) (lf 17484863044704) (lf 87715) (lf 87715)) (node (lf 29180138121) (lf 8458429970553910) (lf 29180138121) (lf 29180138121)) (node (lf 8671741968485542) (lf 12253578421260) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 214327) (lf 8315629286219818) (lf 214327) (lf 214327))))) (node (node (node (node (lf 83591) (lf 209221) (lf 8386548592046128) (lf 83591)) (node (lf 60649127) (lf 17062869135384) (lf 60649127) (lf 60649127)) (node (lf 14649955909) (lf 17481623703616) (lf 14649955909) (lf 14649955909)) (node (lf 33481411241) (lf 7329775639088140) (lf 33481411241) (lf 33481411241))) (node (node (lf 5921439234722948) (lf 211313) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 50160295) (lf 17486997159024) (lf 50160295) (lf 50160295)) (node (lf 30253882057) (lf 17488066181240) (lf 30253882057) (lf 30253882057)) (node (lf 15195755057) (lf 8316999917668366) (lf 15195755057) (lf 15195755057))) (node (node (lf 7329364009621640) (lf 13770107686936) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 6697699689188502) (lf 8953893374980120) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 47643) (lf 14526162438192) (lf 47643) (lf 47643)) (node (lf 13237654827085880) (lf 13080364874800) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 79507) (lf 26886312000) (lf 79507) (lf 79507)) (node (lf 104131) (lf 14041341788200) (lf 104131) (lf 104131)) (node (lf 124647) (lf 7330049980126216) (lf 124647) (lf 124647)) (node (lf 208131) (lf 6697147352768548) (lf 208131) (lf 208131)))) (node (node (node (lf 18098693) (lf 213327) (lf 17623907620912) (lf 18098693)) (node (lf 14105727525) (lf 13766481711144) (lf 14105727525) (lf 14105727525)) (node (lf 31863442061) (lf 17074673999936) (lf 31863442061) (lf 31863442061)) (node (lf 62773995) (lf 8315625259687948) (lf 62773995) (lf 62773995))) (node (node (lf 44899979) (lf 199555) (lf 44899979) (lf 44899979)) (node (lf 16378902432910) (lf 11565289984024) (lf 16378902432910) (lf 16378902432910)) (node (lf 30706197) (lf 15972885909516) (lf 30706197) (lf 30706197)) (node (lf 34557254377) (lf 34401757204) (lf 34557254377) (lf 34557254377))) (node (node (lf 40184467) (lf 17475181233688) (lf 40184467) (lf 40184467)) (node (lf 16255308313) (lf 8456777481874462) (lf 16255308313) (lf 16255308313)) (node (lf 128667) (lf 16797534316612) (lf 128667) (lf 128667)) (node (lf 128635) (lf 13493755480120) (lf 128635) (lf 128635))) (node (node (lf 10069194215795726) (lf 34142485568) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 20745735) (lf 8741140020903976) (lf 20745735) (lf 20745735)) (node (lf 30722597) (lf 8316999112361992) (lf 30722597) (lf 30722597)) (node (lf 208143) (lf 8389845516341284) (lf 208143) (lf 208143)))) (node (node (node (lf 10231303) (lf 214359) (lf 8388199738548286) (lf 10231303)) (node (lf 31317118601) (lf 17479212530742) (lf 31317118601) (lf 31317118601)) (node (lf 32132931275) (lf 8742243827507272) (lf 32132931275) (lf 32132931275)) (node (lf 6561611630829422668) (lf 8177086793555980) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 18564735573514) (lf 26213893662) (lf 18564735573514) (lf 18564735573514)) (node (lf 10774259140674578) (lf 13764315349016) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 126681) (lf 29973626916) (lf 126681) (lf 126681)) (node (lf 64874163) (lf 12666437398564) (lf 64874163) (lf 64874163))) (node (node (lf 41758355) (lf 15419376713758) (lf 41758355) (lf 41758355)) (node (lf 21594306536474) (lf 8739489411272734) (lf 21594306536474) (lf 21594306536474)) (node (lf 115423) (lf 11014210853896) (lf 115423) (lf 115423)) (node (lf 13449173914926142) (lf 34411200580) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 30241275537) (lf 15420862808142) (lf 30241275537) (lf 30241275537)) (node (lf 5912387942937561096) (lf 17479207780406) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 31252071) (lf 8313288797461516) (lf 31252071) (lf 31252071)) (node (lf 204069) (lf 8317003138893862) (lf 204069) (lf 204069)))) (node (node (node (lf 4758337233296296964) (lf 200035) (lf 17624997095532) (lf 4758337233296296964)) (node (lf 87595) (lf 14183630412876) (lf 87595) (lf 87595)) (node (lf 13040392777) (lf 17482160601164) (lf 13040392777) (lf 13040392777)) (node (lf 34288819947) (lf 5992632319232014) (lf 34288819947) (lf 34288819947))) (node (node (lf 7258857692533894) (lf 30102568995) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 93751) (lf 8739763483875352) (lf 93751) (lf 93751)) (node (lf 45593) (lf 14523474927652) (lf 45593) (lf 45593)) (node (lf 33353319) (lf 16240118650918) (lf 33353319) (lf 33353319))) (node (node (lf 24870465161) (lf 26216560680) (lf 24870465161) (lf 24870465161)) (node (lf 34275683999) (lf 15414401744926) (lf 34275683999) (lf 34275683999)) (node (lf 7931769028452512) (lf 16239307053064) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 34560930545) (lf 6203878945082404) (lf 34560930545) (lf 34560930545))) (node (node (lf 26497573) (lf 32263436400) (lf 26497573) (lf 26497573)) (node (lf 7614145052117128) (lf 8459666921144374) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16270021193) (lf 16239308101644) (lf 16270021193) (lf 16270021193)) (node (lf 210235) (lf 8316179042037802) (lf 210235) (lf 210235))))) (node (node (node (node (lf 99979) (lf 214345) (lf 8316592164207664) (lf 99979)) (node (lf 6587436581) (lf 12528188943390) (lf 6587436581) (lf 6587436581)) (node (lf 14651005453) (lf 17069842143296) (lf 14651005453) (lf 14651005453)) (node (lf 33481396905) (lf 6485625580573708) (lf 33481396905) (lf 33481396905))) (node (node (lf 7048439728771718) (lf 218023) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 62750385) (lf 5921852599843864) (lf 62750385) (lf 62750385)) (node (lf 32401365649) (lf 15352396292104) (lf 32401365649) (lf 32401365649)) (node (lf 6633282059200667696) (lf 11291507836948) (lf 6633282059200667696) (lf 6633282059200667696))) (node (node (lf 7330465535301768) (lf 15413589067288) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 8668436978551958) (lf 7048440515153950) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 12182189159519258) (lf 16797529073712) (lf 12182189159519258) (lf 12182189159519258)) (node (lf 34559356601) (lf 16241460828208) (lf 34559356601) (lf 34559356601))) (node (node (lf 42284685) (lf 27691621440) (lf 42284685) (lf 42284685)) (node (lf 20220421) (lf 17065010298920) (lf 20220421) (lf 20220421)) (node (lf 120515) (lf 7330462296989704) (lf 120515) (lf 120515)) (node (lf 198921) (lf 8385997225615396) (lf 198921) (lf 198921)))) (node (node (node (lf 43324037) (lf 198993) (lf 8390122273298482) (lf 43324037)) (node (lf 7663276553) (lf 16515260801064) (lf 7663276553) (lf 7663276553)) (node (lf 8318658068976780) (lf 17488066179136) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 65920747) (lf 8315762698642444) (lf 65920747) (lf 65920747))) (node (node (lf 72205) (lf 213919) (lf 72205) (lf 72205)) (node (lf 90673) (lf 8455814603886616) (lf 90673) (lf 90673)) (node (lf 23380214450196) (lf 29972569102) (lf 23380214450196) (lf 23380214450196)) (node (lf 34557254321) (lf 17615041877012) (lf 34557254321) (lf 34557254321))) (node (node (lf 40184453) (lf 11566791020574) (lf 40184453) (lf 40184453)) (node (lf 65368759) (lf 13765120655390) (lf 65368759) (lf 65368759)) (node (lf 25475661) (lf 34422242926) (lf 25475661) (lf 25475661)) (node (lf 66975475) (lf 16379973524536) (lf 66975475) (lf 66975475))) (node (node (lf 5155429569463331854) (lf 16519569137736) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 54365831) (lf 16515255558184) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 8388192490790920) (lf 61196997) (lf 61196997)) (node (lf 211225) (lf 17624978221092) (lf 211225) (lf 211225)))) (node (node (node (lf 39654023) (lf 210267) (lf 17624985036862) (lf 39654023)) (node (lf 31321313957) (lf 30102569024) (lf 31321313957) (lf 31321313957)) (node (lf 8389164252632262) (lf 8953899817431112) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 32274502884) (lf 8390117173024780) (lf 32274502884) (lf 32274502884))) (node (node (lf 27821153931) (lf 26216570920) (lf 27821153931) (lf 27821153931)) (node (lf 94899) (lf 16513104904216) (lf 94899) (lf 94899)) (node (lf 108183) (lf 28366159920) (lf 108183) (lf 108183)) (node (lf 32828019) (lf 15964972306468) (lf 32828019) (lf 32828019))) (node (node (lf 48049799) (lf 17068644167710) (lf 48049799) (lf 48049799)) (node (lf 17071671) (lf 7895339352758302) (lf 17071671) (lf 17071671)) (node (lf 115297) (lf 11015016163336) (lf 115297) (lf 115297)) (node (lf 34560931567) (lf 34414346320) (lf 34560931567) (lf 34560931567))) (node (node (lf 30241272465) (lf 17482447125582) (lf 30241272465) (lf 30241272465)) (node (lf 27030030985) (lf 13768355516470) (lf 27030030985) (lf 27030030985)) (node (lf 62771943) (lf 6202638773266444) (lf 62771943) (lf 62771943)) (node (lf 200999) (lf 8389845784776742) (lf 200999) (lf 200999)))) (node (node (node (lf 22722974343) (lf 199017) (lf 22722974343) (lf 22722974343)) (node (lf 28598827) (lf 27418228812) (lf 28598827) (lf 28598827)) (node (lf 11829656495364168) (lf 16520355831886) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 34288819919) (lf 8314800894396430) (lf 34288819919) (lf 34288819919))) (node (node (lf 23794622089) (lf 32263446640) (lf 23794622089) (lf 23794622089)) (node (lf 8470687271) (lf 8458425944022040) (lf 8470687271) (lf 8470687271)) (node (lf 31765065) (lf 15350793013284) (lf 31765065) (lf 31765065)) (node (lf 65400503) (lf 12117486886954) (lf 65400503) (lf 65400503))) (node (node (lf 6484940155332744) (lf 13768365740086) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 21998972989488) (lf 8953344424468510) (lf 21998972989488) (lf 21998972989488)) (node (lf 52837) (lf 5851894024521736) (lf 52837) (lf 52837)) (node (lf 34560667888) (lf 8314941286140964) (lf 34560667888) (lf 34560667888))) (node (node (lf 60115589) (lf 17488084270200) (lf 60115589) (lf 60115589)) (node (lf 8177645701662856) (lf 8742241411588150) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6489413298765219912) (lf 5992632050796556) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 211265) (lf 8177090820087850) (lf 211265) (lf 211265)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6cb83de452851a6a844e30fa9b620189b522e1a1d21a89b2d0fbc3c60fc43eb0179b061389b2e1419b7a13d9b3e17f852e6c6844a6dd8d7614f9b7e2ed8c6a14e9ab605380ae1409aa20fb83ea0189b520f186266e08da618a8b1243e8ffa3f28f2e10685aa004462b2dd871a6d9886e333462717f805e6c1852e6c684421769b5917fc05e6c185fe6c6852e1519b3e13d9b2d17fc05e6c184e26cb85fe1419b7917fc4e26cb80626d4805e6c183c613d85026cf9aa214e853e6ad9b7e31a8bb68688fba3ef916e45c8faa43b85fe6e08b6e36983f20028b1117fc05e6c183c664e993e39a8b860fc8b7286d886e6d944e30179b060f785226cf850e14491066a84063018a1be6cf440f2e18cc9018c0620179b0686c9aa214885026cb4063189843a0179b066d8840e6dd8b5e0188fb2433902a16f84e28769b7a1479b2e1409aa26e18d7e33185ce172882621b9b71018c05e6c183c6018440f10e85be6d684a66c685fe880805e6c183c6103840a2ed80ae87846273c685be6d6805e6c184426c684766dd8bca18a83e264e993e87e9b7a87f8d762dd8c4a28585ce3978e3a168862632f8cc61ee8c762a6819621d462b0f88dae18aa1c610d4f1b0179b063c6a1d66cb4f1b16f9b5a3c6a2033ee916e3ea805e6c183c617385ca6e09ac22db806a0fc61ff35d8b762f284a631161fb0179b0616f9b5a1109b1a876c05e6c18506876406301883f187dc5ee386867185cc9aa26ba17187ccdfe87bca1630f8e613c6c05e6c1851e1489b1a6d884423c65b736dc9b6587ad0ce40a61e72f38fa9878db7e1509ab5877c85e29c61d7140a1b26a861c700a85b986fc3e20179b0614384f61449aa26cb91076de834f058a1bd018c06a018834e6b04e6b2e1805e6c1804a01c80626d9875e6a840d30348435396ce5a26b8e693f3d14e4414f573548cbd3c5d1723d54f133c48011221cf16004405f2219b3e0f58fce0174f1b0f285fe103840a2ed80ae6df85526ad405f2219b3e0f5993a64f85de6b08f1a017806e6a89b668719b7a13fa1d5871c86e8714f1b2219b3e0f5993a64f8f1a6de851613f9aa2875db2e452c1620d8834a05d84f23228a713c6c5de6b08f1a6a88086178914a6e061c764e993e86d5147451917244061b70d8834a31c8cc986cc3566b9514b25b9b661d7c72621b875d3c6c5de6b0a1d62219b3e13e9b2e0f58c7a452843a1749b5a332882613c814632f8d1a0608f568718f1a1e18c3a4409b763868c0d452c8866cf83d645284020219aa213ea1b26cb514b2219b3e0f58fcf2c68b8e6de851613f9aa26cb8fc305884f13e3d16e3f34f3b3ce8f8d392ca6621f4e3b2f2843631180ce0348e4a38e89d93ccc7261d74f2344991492f3d16e3ee48bb3c88fc11e0cb123cc90f9032c72a03288ba2f3878131ccc7231d8a7186cc0866a8801a2219b3e0f5851686f9b79221e1b2221a1b287686a286d61db1479b2d86ce1b2875c5e26e061d36e18c7a35f8cbd3f9cfce45b8fe5873c7260258b9a1d561cb2ce8cbd871c96e6d9a1c31c980962e6875986fcc7a13c61b386c9b1986ec3ca10361b386ca1b71719b5186cc5de6b0a1b2323896e6d961b31749b5a17d83ca36985de6b0824616b8fd23c68fbe10e84ba6dd8baa10361af3efa1ab45c8fd1221c52e6d847ff0f4845e17d87fd0d3daa20d39ae51ffc7fe00385ad21ec8862918879869c81a21f4f5b3d690234539021323c3d60258b9a1004177323817613c50f33c890f22c44cc73318b1a33361a30f380ae104619f4658f91866cb7e310619729a8875864c99e3e6915e42b618f199865219a9569862c0a62ea84116dcc71a01c87426dc879625b9ac16dcdb821e59b71861d77e3709779093c3e285480460938365860c4e61358b82310617f3788e2e85ec70e85dd15a457900585ccaae2b88ade3b68a6622f6167859963e5ab8bf25aa504344f904185bcaae28289462bb616b552955a2fb955d070c1c27ba616785996522fb964d859cbf62fe96f5315cd86314cc562c58c516c2c45610f9b0984bcaae2838efa2bc5eeb0ca838568ccab284b47d30f283c60f39ee91eec7d21ee89d968bda3268b89d9658d96265989d9858e15634561078418396857c33a01147ff2ea84151fcc7fe26a87f1856ceca3c261573208c7e29c61530cb8332011614f286830d852d0d6304d17e4244c0f3048afe303417b0ce8179851d17e4356143201884984fc81e233613b0f583da138507b2ad89da3ae8a713b4cab62768ed229c4f373cd9079264c99a2648ea984dcab21dd881224288c184ccaae245a12f1dd88c984ac7762ab891623061272ab892e2a48ae9848c2e6847cf924658f7d846c68a287830d845caaa0c88e7a0dda1133aa83133e890e646942ff0c489b20bf610f05c84f1842cba231a8ce1841c2ae0cd8395330c1963306103281865e3894a231b2a0f5260c982288897983fca9e2788a7a2b260fb0ca838983dc29a0dc60f327e8ac1057c15e0598a71) (ReplayFast.packedGroup 6 0x70818607c80460ab9ee98f8ca9a06583658f7c36e28d88a18f6c80621160f327e8a9e0b9a25e83c63d7204887d889cab61bba2258f4c07604b63cf0a386098f2c18601163c73a88e723c18e9230c8dba39863c33fc8f9506dcaba06d51372ab8a9224b8aed40fd13640f63bf462906343990618eed09e46262732aba2718edc7aa6a8daa241563b337d86966dfce5e3998dce3c650e36ad87a53e1ca9e6df90e243690e645791663e1a33b281866e0378bfa8ce4acb2a78ac98ebc94a048830227487f98e7c9f68e763ab1968de638963a718c8e91894c28a89463a32a4890e21c639f45e8e918e6d15638763972aa828a0dc6393238a335848c0de848638f89682e58e2c25a0c14f932638f918e1cc761c063833ff87098dfd0068ded15e40f63778c882e58dccf8645790061c1636f2629b798cee33a0b9636b0a883a604883018bbcaa68bb636707282398bbce7a8bb636338b9152464d1962a991923aa61fb2ada1f98d7ce7a2a986da37c8ea93f4cfd28d6c98e262a1118d5c69639663532ad8cfe3b689ce074a2858d3c9f639e86de3f4634b196a3473798e2d8d0caba8d045ab2ae86ee16a63431bc83898cfc2ea40d62eb2aaa2e93e4caaa1c38ffe40191964578f9245683728cec99a38b63371d987b18cccd4a456913745791358cbc64a163870d8cacdf639763271cd87a58c5c59a08d62fb1b48de21998aaa0a28a068c5a2f93cac0124338f29899caaa899623f0a282dd83dcaaa1b8a0f56c9c77688f5b0f2748301427d0e6427506b6e29b0e1129b250bad19641a42d70ba898e0b5632389690058c7d0ea404871144ed13e44e631b26c89d639763174658ffe4548f7e1c38e2e12182e5894ce76378a30982acaaa8944bdb19e8bd934acd1e34aa0a945ece2618cc63245e63131b0828a1c18cca6cb630f6cf90018c2c6de844caa684463078b68e256decaa66de630309c828201162ff3408f0d8a8ca9e2a08e728a862fb3e491920dc8a3a3aa463345f915518bc62e27586318a0e282387611384483718bdcdc225e62f3284a27b0aa867a89e62ef37886c66de62eb0dca2e7332870d8b8cc761c2614f048a14d8b7e1520d962db30491558b5c19608f62d304180f201162cf37899393eeca9e27d8a823ee62cb28683053fcd17e3fc62c71cd89718b0c0760674fdb4658fd98afd1563894d0b342a2b5875e1d60bf62bb86c9151429d196429899d8adce023828b4d8acc6ca333a2318abca3a6e062ab2ab89422828ae9405cd2e38b501340590118a9d1a241dd13e41d62572aa86e289562a33aaa1b62b2629f2538af58a6cbee38b629703181358a2caae0e8a2892b0c9f223e8ac18a4cbca312628f05780458a2c2ba1b9a0f98a1c92a232628326587b189fca1e39789d689ec27a0c1627739c9b8189cca9224d8ae9895ce72895a0f589bc6ae169863589accd215c620b3ff900e46590e63e490e28828371899db7e0a290ea0dc8fa74058fa5898ca9224e8aed3f7d15e3f7625f436a25b4578f85895c3126e062533338371893d17e45e8e95892cffe40391964398f92438837228b8ac9891c6ce6dca14531dcc7646462433ff870188fccfe22f61db8768f9188ece8239f8b4d86fc96639f8db53e8cfa286f870988dc1962a68912204887588cc29a6cb622f2dd8cbd88ac0da0b962270aea211888d0e6438621f0ee8af1886e11e0b762170a29b2d884c39e83e620f2ad86f2050cd023b9413f04f80160504f1b3088f19882c98e2b262073428d0e2d362033738dd22d361fb3408ed933dce763a44cef33b8cf62d361e328783053f4caa63f461db46590d13f4caca43491963e491923f461d703c81068545b672878e690cecaa66d941c30ad81c106dc33a06d838540ac9ee40a61d383f8706871d0e286fd0e640350fb2858c32399509343e909186dd0d286cd19646461472a98df21b38ea96e0caa637c86e23aa5b7f27e8ac96deceaa6dcd1924658ffe1c15b672a087ba64e917a262917e4358ac96d8cdf21b3993909dc27609a80456d6c7761fe5b533e28e916cfd17e45e5b2f2aa86c20c883716c6d09e439918a3a45ac31ed9ab74249aa345f9039425d15e425593f173863564ecaa639c87ba3aa910745e90fb45f919940ac97a0b78f83424917e3e04fd30dc899a3aa4fc30a883053eece922b28f8b85191793c6cdf62ad8c162d38e8233b8ed939ac2aa0c14e3b4398fa136bd0e24399165333c706332cf9231dd1963ff4bdb0aa8e0e18d486f1b2865279a47bb39c8e9118ac66a28182e5189c0ea180cfba45b8f3d17fcbda2f589d916ace0e3b740d30f68bda03440070179b060019b3e13d85121439b2e6de9aa20d3c3de0d344e345983f34398f890facb7631143c72df87ba31340630f78fc1001c3ea6d880626d4805e6c183c61389b822db8da61a89b2e149851e14a9ab66c69b7e02b86022ed841a3ee8fbe45b91723ea8fd216b800609183f26b084421759b59138c4e26de805e6c1993a64f8506)) (q (ReplayFast.packedGroup 6 0xec81220bf65bb20190b1965c93e96565b726b89d60c065b3022875196bc9d60c165ab1d9a285969ca1e30d869a399647329e89e223b873691c62372a6819688d8812968c75a2e2887d967c396966c1d60788045965c19621f65932fea349963ceee37d8e65962d0fe300517f37d917d43bcd0643b658704782fd960c2a206d81c209d657f37d8ed995ec9aa274830995dcdf2913657330b8b4d8a0e37a431a28195bc812233656b2e68f31959d07643765630a8830d952c27a952655f1cc87f5956c6d6955c32290363ff0a9a3fd26ec9ba29c655386c82ea39c8cd63a9899622a654f3348ee9952c6960bf654703084d9950c9ce233653f1bb838994ec07a0d95ac31cd8a866b0897594de30625e65331b7a39594bc08a1d5652b8ee8e89949d056304885625da52305fa3ed947caa60a38df241291a63a9651b227a2a63a96517056819d944d0da8de87b5943c9422a58a0a2bb650b0ca82ba1b983893e0cf8225e65070ae9ee9940e37a1ea64ff28c8e8993ec2ba38386ee18d64f7299888193cc08204c64ef38386ee3ba64eb068839590bc32290b64df39c8de293764e71a48e61938c99a38964df3358ea5936c6768f964d71b9a3e536dce0616d8db5934ca323a964cf0dc8a3a3aa64cb057819d8abe19e86ca0f78aba0f5931ce723788ea5922c9721d8a489138e4aa138a345930c07a04c648b1cc87e990edab625c42b30aca4396e0c6e29229b8192fce7a92ecde23aa6347197a34592dc77623064b3063804592bc73691e64ab0a3865e0b964a7378a2a1928c766228649f300a49b42e9101925c0821d462833708bee8a04b872e18e61924cb8632f648f2838efa2be642b867a4296c2c2be6c2648b4698e3a0de648707488c5920c1d208e647f34188c591eca7a370a0fe852e14a25c62df2a681968b761b786d8ac991dc73625d88464179099916c1c207e8186064a45991cc97630490d62b150e32a18736438897591bd0b6469646b2278d3a3cdcf3645064671e99aa36a88845918c212917ca968b7645b7baa4570ab8045914cde2913ce723aa644b0728229911c9b27ba64431cd9ea53add04e4678eb590fcefe2be643b16c825590de2da25c62bf20488bd40ac9ee3708a8a25e902a304899a8af64332a58aed90bce7a1b5a11190ac1a20db64270ab8255908cf2a2c4641f1e490a5906cb7e1d54f833e082d98f9c41e18f634f8d38e1d8f7cbee1ed63b33c48f718ebcdc2840639f36b85ad8d3c9961e96287201889d894c802325887d892c41e18b621f335889d882cb7e1d3618b0fe83f63cc61172218f41841c7761fa5b7f03189d96c9c59a78d5b0b0ac8045465c8de327884622782ea414517f3bb9b7d45ccaa28f7516f0e7a3e5457ca1e8ec515b2a0a39d453ca9e892513f2a7a20944acaba8415127286a3ad446c32289451170c8a34d3c6ceee3c651131b7a11543dc91a6c950ef2aca285439caae88750cf1149b092b4c46286243772aa8375102c3ca10245af2a78ad10f4c3d216b44130f28411106c3ca10647431c68741228caa22284acf2a78acd3aacaa63aa437f2aa837d0dbcaaa0db437b2aa83793abcaa63ab4ea72a98ea53adcaa63ad48ab2a888a9227caa222748a72a888a542dd0e642d504b4399049411d0e64114f1f4538f1d3d1d14e3d150bb45c90b9203d172203488745c8885407d1724074f7745c8f75432d172445505f44f905d413d15e41350c7457915942bd17e42b505745f905542cd19642c4fef4658fed3fecffa44a50c33fe9111422cffa422502f3fe902d3dad0ce3da4f4f4338f4d3fad1263fa4f7b4498f793c4d16e3c450bf45b91193d7d16e3d74b1343d8b1142ed0ee2c44a3f4318a3d42dd0ca28f50b342f8a3d42bd0c228f499f42c899d42ad0ba267504f42b899d412d0b6267503342a899d203d04a2034f2f413880d1dcd0321dc40133cb80113c9cf260044f1f3c78011905cde28c2ce7a0c8a309904cbaa105c3ca1054ac32a78ac1903c29a0dccaaa0dc640b27e8ac72a78ac5901c32a0e682a20e24eb32a98eb1840cde68404a232aa8a21898caae898636b286a3698bcc3b68bc5b671a29b6587cc68687c41c32ae81c17bacaba7ba613f2aca13d1d3c7261d3475b1c9875936dc96636d610f0f7a10d095c96a09544030f5840110dc3da10d4af72ab8af52bccaae2bc4aef2ab8aed2bacaae2ba48231cb88211d4c7261d447571c98755230cab22304afb2ab8af913cc3de13c48c72ac88c522fcab222f48cb2ac88c9233cab22334eeb2ad8ee93b6cab63b64ee32ad8ee16c1c05e6c145bb0f885b9846c2aa84643932ae839183ecaba83e43872ae83850e2caba0e2438f2ae838d3b7cab63b74ee72ad8ee544dca0a44d61bf380a1bd05dc3de05d6127282a125900c3b206481868ffc04609d829e0c0629f2a58aae0eea29d8fee1968f863f702088758fcca1630c8e618fbc25a0d943972ae8395050cab61ae8141884caba0ae86e688463eb2aea2118f9caba) (ReplayFast.packedGroup 6 0x42f90fd308e7b23089a6a668da461be9a61308e7b29eda7be29489c62ad8aae2728a422698f023c18e623618d6e30d8c2230c887e1d38352683a76618d85c667f8582668896e68f67bf27189ca173a7bb18d9a0d9ede7b268aa7b6178850e67e67b72718ab62ab89a63c08f063988d6e1459a659ecc9c6272a7b29e9a7ae17385e218d9a0e699851a67e67b369a89c62729a0e682863614785c6652da061409a21296d94a2968a420d985de17585e666b99e29eb850e67067af2718ab62ab89a63c08f063628e619eacab62ab8d923c167a72ad8aae35f8f059e8cd76168679f2f48435694da5211999f99e4caae2ada79164dc43a2ad8aba1bd9a2a694844e11f993510ccb3210c80459ddcbca10d5a5703080ba15b5a2f1cd967d67fc9c227189ca26999fe68b84666955a0f2ad8aba9dd9a0e1b69a131b59699683e7762ad8aba59786de5eb5a0b27189ca19085be18f59f7188861217a59e76799a2667c844268259e767d99e61199a0d67dc44e10f99f564dda1264da79b2f2a79703084359e4cf02678678f224a1099e2c0a203a678702880e190bcdf290b6783879a7559dfca82986677b2db8da637267771b18ab62ae86be1b096799dccaae2ae827a0f0676f29ea6199dac54618e67672ad8aba9d9963a1b797459d9cab62ae86c21b196599d8c9c62ad89ca2ae86f615586399d1c0a69d1675f1bd852e18e441702984159d6cab22ae815a07c9a599d5c0ae9d1675303080459d3c0ae104674b19e830d9d1cbb6104674319da6159cfcbaa104673b27885ad9cdc4129cccc069cbd0c23f25a5b02e81ed680da026969a2611b99f59caca122bc5a372878e65680da0268d847667c5a03119848268067272858a1e04e4f5b01987423d681819c8ca120efa261631c76623888a1625d89662288e2631588723d88ea23e9885625c8da23b98959c7c73623ca0c19c2c7da2df80821d666f70eda50d309c122449830230989d23cc87ed959c9f22388ac5790c9f29bd5b1727c85ad261c8ea33589863a9898a2658ac6959889d261d1a24699076888889e2618ac56c0cc2e39847570208b7e1f687556bfded27908d367b144876c0846e11584866bf5b036c0847a1129b156c0e70a6c0671b01e81399c5ddaa776844a79661db4f38bee4de4b8f2e384017ddc9e28765f432438ae97c8df227dd84fe7d05f7b7d19c1e1459f799c4c176321a10e29c4daf36b8e2d9c3c506759670b1189eed9c1cbc2384670326ba20d9bfca7e2b166fb0f683d6137667732a9ed98abc29a37989f61b8a6768ab8ac98e7ce763ce629b27d88fa8e7a2999bdca822b162bb4689076887615f39c8e268ae8ea50ade6c60e4838e0ada15d9bce2b63b9410b06e81c601140f704280f60114d0b3b78d0a3b866ef27e8ac99bac23608e916f064916d9b9d0c23ed66e323aa665004c01230166df39ea6659b6c9b227487f5903e63290366d71449f113adc1263ad66d337ca2a19b3e3c21ab63cb064a3c9909c94a08f43370cda4259b2ce2618c8e9d9b1c2ae83e66c32998ee1915c2b6915621f23c88061d9a21d9afc1ca0e366b32a4a6b19aec1ca0e465ef97b8e2d8c1cdc28c166732a4a6719adca0a2518af99acc93a2bd66af3278e763a566ab28289422be66431cd9ead8c1e30625c621b42d91896c6d7ca20197dd428ca8a3709b1a25e455313c85523a08ee93ceccaa3a54eb730e894a1fc4e2b3798de2604479326c8af11e3c78e42390a230490a63ce91560b8879238a49830a2a21a8e5497f1d98eb51e3c98225f878e0b88f7e3ce90a645aa6411e3c78e1e790a64548e299a9ca2a2b266a32a189792f1cbc62f089d99a7cd1615b669b37ca6679998ac59a5cde237994ad9a4c28e0b7668f1cd89759a2e3ba1ee60a732a873682966878888ac536bcdae2b166833788de65fe667f28190c68968e2e26682dd99ec9222bd667728b8a2a84450e72a590e594dc9ea3708a8a94d667324d8af599bca0a2bc666b1cd9e89453c6ca0a6914e1c1666746490d1876e1da16b66633708e25997ca1630c87e9996db3e3e56657006813191dc9e691d66536cf8e913cbd0f23cb664f07a88cd926e49a30262af8ab90d18f4c0c28f4664b1cb8a71991cd023b966431e28e29004d0c2004663f8eb8dae83f663b25c873221d663733f88bd98ce1da83f662f3998ede3b98dd22efa23998ac9d60e5662788e8ed9988e0fe987c6d60c890d2867a40d3f8cfe23f78e3a83dd19e83d661b0c886de39e8fd1985c41e13666130fe84d92c4cb1287a8741983c3f20b9660b19b8bf238c65330c8a531981c46a80d660330d8e59954ccd639ca1b29548eae06886ba0e460d71cda0d590bc29a90b65ff45d8e898b6c9728b68e1d97edb3e40c65f739d90b241465f339d90b197bd04a45965eb0a6a276979cdf2413919d978cef28ca65df3e99169976c18e0d965d78888ac9974c68e0bf65cf0a98135972c77622f65c703f82a60c065c3431a37a8d364ff327a4fe21165bf))) (q (q (ReplayFast.packedGroup 6 0x21d59eb3a18a71679cdc224659d31c9872e0658881673cde29b759b324c8875669cbee40f59a312d8401665c0da08a4cc32cf8b22330478f379865e1e359636e29fbe1119f6d433e1da4f14487252997911ac48665890ce7be846a6c759931c9872a28687f5663c322662c6de3aa99872668371660cab6258872a651ce0e651597f65f88da23b937565fd38e238937165ec7261ca812228687ed65bc92a6594c272868c2565adc5e72484fe70f59671cb872a98d59631219b427cd84467e4595f1c9872a997595312e8a51653c322650594b28789621ca8dfe651c2aa27659437dd837164fc2ba18f59371cd933964cd3aa1cd938940fc8e68cd903e352481f06f881e23056473bba57d55dc9260ee8af5246ca8a94a89791aac91a84146a71aa8a3a1a95573307a57133ecbbe31f8b4d33cca0e3bc8df698ba5e1324cca23504c232a5a7292e5ca2a28ea2652e3ccfa33c8b4d2d4c41e18e4ad35cf8dc25d04ab3166948d296c75a21d434f021834d272c3ca2b449c787983ed270c20e8f4475f0f784f22cf80450d3cb96100421f270821e2ad8aba296834e17185ce172835667486f618885ee66799ae66c806a1d783ee3ea8bce10280a602b99329d6997d1d7cb522dc8b6e2da9a6e69d808a1d7434f270821e0d599d2272821e0d5834e2718ab62ae996a1bd863a15199e267099ba13d84fe66b8ab26764a5b270834e08789c626983569e48a5a17185ce3978e629eb993667986226949a29296c34e087835627099d265a85826704a532e0808610049c30d3821e27189ca1ae9a0e18f863610785ca9d98a5227086620d599cd294c9ca26983560c1434f191834e68386769d985821b086c62ad8aae2ae96f2290e31e83f49c31b08ab62ae86c6559434f0d3821e0d599d10d3c5d20878ab62ab8aba1bd867e270834e2908f026819a2213d9a45290caba2ad86f6184867e27085ee17685d616f853a14fa7a66699a4a6a09a166659a7e0918da602b8bb60f4a1ae10649c317489c26819a7a1448506691852268849c32ad8aae3c0421f0878a522708a5a290998a143851666099926658ab31788ab1290ca5a2708a5208789c62728a422e399a29ef8ab230886fa68e851a67c85c69ee4c2368985166974ab32718ab62ab89a62ac4b8f2718ab62ab89a668a850e14599fa6999a6a1788ab33c08f0635b8e61296c9c2294821e651995e65686fa6598a4329085c69d849c308789c227189ca2698a5a651853a14c99626829a0d296ca5a2948ab22ab89ca2ae89a630882060f0a77214e8532149830a68280ba68381ee687801a140850a67e9a6612d8b8d308ca5208789c62728c226639996683993e9eb4c2330895726604a530878a521748c9266399826519a0e66386769d98582140998a661851e6824c9329485d255d867619e96469d98582682854a14c8c91591c9c22718aae2728aba26999d265899fa0f082061439a2955dc5d229489c227189ca2699a0e65899fa140850e687852668a4a53174821e2908a5214e9981294c21e2908a526518c2314085226614a53087853a290ca42294998267c84fa15399e9294c50e140998a1539a19290d946656994e13d854e654421f2ad8aae290821e3c08f0619f89c22718ab62728aba26986f6683996217499fa1439a2a35f851a699421f65e8a422968a52691821e650804e30885d217585be1769a066699a4a6a08da60918b6e55d85ee18483d26858f8e1118faa0fb55772ad8aba1bd4c2369a997a1749a066839a0a140851e688421f2ab8aba0bd821e0f04a53290997a174850e6814a4329689c62ad89ca2ae8c222909576691997a591850e6818a521bd5647691997a13e9a2155dca5a2908c2255c8522652997955cc5c665a4c9365699f21409a19294c5c69da4a432968c2265b957255d86ba2958a522718ab62ab89ca2ae89a61bd8f023c18e6236e85ce178863a68083da156854610b8a4268f83b259199f63258c9288092ee32a92d967dcaae2ae99f667f8e8e462a222698a0fe5925a630c8a39567fcab62ae978e94c965567dcf968679b3e4348e8e83f97713a3ce763a356472ad8aae2ae9586562953e9df9579290ca562948a4267d8d7a324964622059f72948a4221f887632c96471c9a20155dc9c62ad8aae2ae89a63c08e62178a7421bd557355c8ab62ab8f0230d8f0555ccab62ab8f062948d862908d6e21f8d562968c222ae8ab6068996e67f835265d86f61ae8aae3c08e4630c85ea67d85a6679856e13b9a3e0ec95722ac8aba5919656590963e32a88d669c55732ac8aae0c886a63fda22238ea39655d957255e88e26c55a3f2ad8aae2ae9486522943a9df947965dcb8265d59ff27289a667f83520c259ff2ad8aae2ae83c208c8d863c15977130807e100597312ba79965bcc229eb85ce65ac9c62ad89ca2aea75d308cc22659995e1be995a65e995e2ad8aae3c08f069eaa7a69eb8e163468d66362996a65c85e265d996e6538ba231788922d784763008ce2) (ReplayFast.packedGroup 6 0x578685fa159e79a16cb1a2ce8dd5601cde66016857759a8530b49aeda13c2b23839b0a011842a18f684b2e4a8470228f31a10ce0e3b965ff39d9a3e97f683f3319ed9681da06914683b2698a71058cab605d816229c8e8213c68372fb8631a0cce0e3ba8e829da841e01885692eeca8e2ee682f236a6fda0ac9ea8bd6827058819da08c92a23160f73e6a0f5a07db3e3ce6807378a309921c92a341a4859a8cbfa2a1873680b4bbb389a806455473f2a3a39d1c7c16e15d40b79a8897242982461cf80b62ee82663dd871d951e54613a681b1078569a03d09e25c4cef33ba645951e54604c42b30cb82b1a02c6de92f67f7370a7f5673e80ea06985e09ea40629fa81e67397a227d8ac643690c60e69872370a3aa5cea572a02681f23b98228da94c1a06d85e56fa81a5e8a63e61c681ba069871673c9f61ae86ee6739875a06e80e0ae985e27d832aa069a5e83e98761aea4a5a06e80ea05c39e530580737898059fdce729fd680fa039871a04c1a2233680f617a7ee5a3680b8529821a01db3e9fd680329fa7ea4359b3e8e767ff030813520bdb3e3048a8e27a8dc225c882e9ab614b23b87368528ac59feccaa3a367ef2a389f62b29a7a370a7ed9fdccaa3a267f310ba2399fbd0d66cf90d22aa8a8e0c88e7642c882f20b8e891edcbfa1ed67672868122960a7660c0477b1dea75d9faca7e9bb625f88fa25e9bb6687036825a9a167e7163948518cc632388630b0a2a3099f8cbee2fc946d9f7c7028c38e8d9f6e30e1c25b5b28289166d6617f1b49192263a17d3e4c3221b08f929f267d78cc8e2d9f1e7c681b67d38c387119f0e19e86ca7c19f3c6d282a8a3a6de67cb0c886c28ba67c778f8ae681667b79ed9e79464cde21b4870e8ba8ffe28e91919f0c6d292e8a3a8e567bf1b1a7bb8e19a51847c6c20a29a6284786299ede0a22b9a0919ece19e86c837628ea4b99ebc3221b09a499eace1e18c8e89946c8061d9a5199e9c3de9178162011679b34086ea15d67932488d062bb89aa232669f3798de25eb657309ea57190dcb360f78b429a763ff1ca89622764d433298d41862e18a13a602f27aa435803c9b28ff40d7071842a0355fe326889be0c05f237c89fe214484f68035fe381a85067f85ffb71d896e6ef5fd37f4851613e9ff97f4e04e1429fd1808e022745889280b677f2c68b2a31342570a782559dcc9a226f830596bc9ae96b443310c84359daca4a29b83659d9da1e2868122064a4022c98b363cc8c469b66483166892a92067630f883da18e4d63166823635885716c3c9aa6c340d71de80d5687c12268799916e0c6c26e0675f1fe87ee2df8f319d6c0ba01d81358b0c33209e868e8b082fd9d2c5825c566df0cb83e216e8b4685466bf2bc8aee2508efd9abca8642b643b27f8a8e1cd8dc290e87a59a3c2aa9d24e23388898a38c668723c8bee625645b3798652370a45990de43638c665f0aa811e1a0830d679c9ea67963e71ba8e0e0aa86828f966371a3a58598bc19e0d941df077a13d4a2d01292b52874a1928a011660b2aa949a52894aa9ab8e76978c322201a219965d2c24b18045960c2a60408301918ca122a58aee04180f2918657304aa5d1953c27a1a3830594fc6c691e47930e38392293879194acde21b4993992dc91e92d651b3788e7a335a51992bc58a1c064ab237a3472018c9e2fba34591ecde22a18dc264e645b27aa6c98f4ca0a2458aed8e8ca8e1cda3058d1c9fe2a38dc21cda5c24168845227c7662018a861cd87a640d82ea42c889e39ba54d880c3920e389b22938aed879ca8e370873633da1db8ee8971857c9267dd9fbf26a8aed7ddc1d234488c97d0c9262bb89aa26c88c229a83857c0ca869a35b8b2cd83da0f78b4234585696e0c6be1b196796d0cde28575b1f2a3a6ad154c16e1544217085a4596c5c39e9605ac327ca4ad6a0ca0698244e328184e169fc29a6e058972799ac1438c9e6438515f3bb915d452c3de45244330f68431621d8866255a7b278a47969dca068d15a732a6a595203ca0692a47731c8880d1c7c71e1dc5a272ad9a2555dca9655d5a6f39ca145270c4a22705a6b2a49f41699ca0e9785a5f0aea53d43dcab643d5a3b2a59a39308c3b630841c30e781c1694ce7a1b1a4b9663ce721b48fd13fdc6ae3fd8ff238e919a6635a4b3e883753b8cac223e90de380d13a3524cef3828e0288e8cee3b85a4723887662275a3f2aa8e760c890b145ecde245e87b968ec3ba85b4fc30e68fc1465c8062a3919568ac8066315a27258872a2878df6276498739e8985688c39e0caa6bd683da0e4e88ca64fb5a1f2cc8b22313848631159d32cf8b226748cbe686c7261cb8a9a065893e21d5a179a19189428c9e24284e9f2a38e9d683ccaa3289395674ca9a6745a0b09e9b65681d19a6cf8e89680c7261cba3a167fc72e1ca892607488c167ec7261cb8a9224e887167dc7261ca8b322c88a0a25187ea1fb81263115963370a0e941ad96241a846211e9f0167cc93a)) (q (ReplayFast.packedGroup 6 0x1c0696b27fa1e66476967895949da58c2aa19e8309a1fd86652f986a2a383b2378827a98d973637087362fea2d99eacbfa80b50b722790b58b6c9ea8b6620b10784dd424cde286ca7b28828eb1227c82a424889e50c646f28289162ba612b38386ea93f489f20a90929ea9a3a577a46e588a96219495a623c8bee27f8aaa0c8a87e383a12a58186ea227612b68e95de1cd962223c83ba209892684a687f68e95de58888f23858efe55da87da58c73623c8bee27f8ca6162a7d6352899645090461e9646f424882a9ea8a86a3c96320ee8a962aa832291b88069e496058d3c9724268c1241091568d3691786c9a51a43c6c233da30e1c150934249a3a9ea882a370a90e508a916a579429a45da3a2a5a91650da47b1b4a479a43c82a4249a3a2828a8e9ea8a962458aeaa58a17250a8c9e3708a8e0c886c2a27a5fe3e58802a438375a58cdc227a8e163bf9436378a5c2466919e30490c625c8e1e1cc8be21aa695f32788062a3a5fda53cde6194a3a1970c6d29145a071b49a054cfc4ee1ac50932a3882aa538c9e4cf9092a4895d2370a9054cfc9ea2a3941a1cd8dc22fb88f2970933d424d0922a58e160ee95768578efda56c766919695746090c645da19ea54ce1e2669b2da53d09220a95d6a48c9fe87950932a3a7aa20a909227aa94e50694221cd8dc2a48694fa3c8caaa5350932a3a7aa20a8a9685c89eaa549436506873637086d242469532a583ba9e45093914909225c694f2a3a94e1b48e72914a24e466694f27a8a8ea188dc2a52e1da3a3694736e8cf59fde65a95667ab20a941692ac82a5718a8e2a59a3a0ee95ae9fd95be3278bee9eaa15e92a95b59eada3a56b89fe57195ca3788e72370a7a99fdc82a68e95ae27f95c62a3a8f29fd95c9a50cbee69d693f526950e5358de68e8693b25b9e89a4dcdc252169333258e8da4bc0da3e0692b197948d9f3cde29f3482ba2f8829a49deb279c86763146923235880625c909a4178caa211691b38386ea3ba690b2fb8d49a03ce0e1baa6459e4c1d29e4667b107867613564ff3bda64520ac28a281882a905988240e94c9882c1a2334a13140eca862099a3a0eea8f260a98721cd88f22fba12a249985620187661e9903a4158ca6211612b7a7a20a7ac482b20aa91aa038a96a45828a0c88a8e5308dc2a278c9e3e5a5fe0db880220181a284a94b93a2ce762a3a4fe370908e4259a3e46088063a294ba32794c285ccef633f892299ea1722ba680f281873e462909e93fca8e52c8dc28b1482b0eea80e20aa9094cfd05a460a4fd20ac65e191a8f20ee9a3a2a388263318caa1cf91768679a3e69888061aea9227a9882a20c9eb66fb892606181920d7979a4cf9342a1369231d48092020a855a03da3aa0367f7370a7f61cda1d9a03ca8e0a28a06905873e60b918a3708736a03691b0a2a919a47d0ae3e5691b90594cda42ca9668ea8f22818dc232aa909a45cef68aa69133a2a7aa462899641187b1a43c1a284a690b857a9032a38e8e46090c638ca902a41c80697f69036138bee60668ff38386ea3b968fb09699e5a3dc94e3bf68f33bda29da3bcf263de8265a3acde61948e25a32c6528ac4c432dd8c41a06c6520a6a0a942dd0b656ea8c2a3a96160c88e761cf9176463a19e3f68fee40486b21ab84ee169a81a5668de6194829a182a4ae1c0837e101960e15f81a2340856da06c6eaa068646199a8ca18b681b1baa4ae1c0960e15f8582340a81a55e68eb42d95ba5869a524669b3e1cf9615a39c8069ab68d71b486ca5fe50b7a2f90b5a0fc5821c468333708e918e7ca8e8e7681f4008a3a893639f1c1a81e82a50b761990b6197979e19b9736191836a385841e446986a1ba862e8e783c21ba8826172a83232a8f0ea0f639f619911a61a86ea3838e16a358a8e8e7a8e368f9175a37e8c6914986942dd86642d979e3798a8e2818caaa36cdc29b250b7619911a61a8e0e1ba90b58bfcede8bf8ee942dd866446986a39d8a8e385a39e46290b6a3594bd42dc3222aa90b5a35c802201984a34481d23b9a8223c3681f4008a3aa074f2b3ca8fc5a34c41e1648565a33c91e68c646f39ea46e69468cb1079579a31c6c21b79869a08ccfea0868331658d02a0c68c31b095b9a2fc66a8c44e9f3278e9d17fc5fe10d68bb2c88b3231168b72cc8b46384a3fd90dc3da90d59eb2d18b3e1cb99e9a2ccb222cc8c418b0c27a98da2c1a2bcb262cd8c45a2acb262cd83da0f58c4213668a712d834da28c1868b4689f2aa832239d882d909c12290968972aaa896543689b1d4874e87380822df84e9a25c32239e880691ba4b96bec13e6be4a3f4138a3da24cde239e86de8d8688f329a7d5a22c7e231468872c68b1e3a168837d3850e724687f58c95de9469605a1ec17629c485731e84f1213c84e2898855977e102977a559380ce02461641b1f2a419a1dc8d29ed687310a86415d3da3a249974d22cc8b229c686f26b89b218d686b36a8e85a19c0ba04b5a0739c9a05a18c736) (ReplayFast.packedGroup 6 0x27d865245347f7379a7d51dbd0b602d8a122a583b62bb8c22385876e1fda2f23bfa69e248889a1b78aaa0c88e7a3aa919aa27a6ae38cc806615489b25394cd1fdc76e42d80b62848a960ed8aee3088e16a3d87f602d90b60ed827a284889a19183060a1a415226c7f638c876e02d90b68bc83b62a58a122bb8c223858efe1b48a8627a8aaa2488e9ea25a93e370a5ea39c9b422269a7d3a7c6d23788a8627a94928e8a8951fdce321db80b642da2f20da83b61bd827a20986c23a787f6191866619482fe5f0972604487361d49e893a7c3b62a58a122bb8c22385a8f51fdc76e02d90b68bc8e3227a94ae37987f654e4e3342d80b60ed8a961db8a12385a6bd31dc73631d47f78e894e91dbd0b602d8a122a583b62bb8c222098e163bd876e09ea2f21fd86460bf8e32251a6360418cc631587523a28ca63a787362fba0c93a7d79219697293a2d7a2196973938cc7f642d80b62a5a2f21db8c223bd89ea53294c25238dc2327865a4198e891fdd0b602d83b62a5a2f209e876e3088ef627a8a122bb88d238c8946249a6361fd8e9e37090393a7cca627a8d42a4098291fdce9e1fd4e332a189ea53294c25238dc23278bb91fdd8229a897391dbc0b642d83b638c87f6370827a1db864619986520bf972204794a91dbd0b602d83b62a58a122bb8c223bd8e321fd827a37089ea234876e3a7916a249858a47b8de61b2829a45c91f32fba88d47bc9ea5ef97e61cd8bee1d986c292ba37e1e9516b42d80b60ed8a122a58aee3088ef638c87f609e876e3a78dc227a94e61b094aa2fb8de638b91274a291693a7cdc227a8e162aa980254a98b2379829a249a63663fa1861d98bfa97b476f42d80b60ed8a963088ef638c87f637089ea85ba3d23a7952a1b0950e379829a1db47f738c80b642d8c223bd8a122a583b62bb88d24498d4209e87f619186520bf8e9e4bf930291894913a7ca8685ba3d298247f742d80b60ed8a9609e8a122bb88d24498d4238c8a8627a8e9e47b8c9e1fd91f298da45a52451ef3a790b602d83b62a58a122bb88d24498d4238c89ea5ef94e637986ca0a6892645cc76e6264e9f42d80b60ed8a964498e323088ef62a189ea85ba5728f4a60a1b08de6389915645a9b3e4048e9e9f98701449ce3202d90b63088ef60ed827a449864619482fe528931a4c5a461449d0b602d83b62a5827a38c8c223bd8a8627a8a122bb91ee449946e98da1e65ed91725d5546f27aa1e653751270ed8a9685ba57252886c2449947d47bd52a251a63647b51f342d80b62848a960ed8aee51ba95e5d347f71638bf21fd51ef62ca6a25df50670ed8a962a1a5728f4a9065cc4d432a187362fb8d4138cc0b68bc90b531dc9ea2a18971256cfa641947f78cc8e311b8cc963674607867829a0c886d668f837e200a811069c58e2fc86663e440b71b894be02d947a199951e3708a8ea4340b71b8951e37089ea2a390b631d8a1a1e194be06982c62aa882604aa3e65278de619486ca0a68e268c1915245587323f690a6304860a18187621fb87f630e895a22280b545cc6ca449c29a379866633d9176460918e3f690c6404860a38884561c0500b2e2874d350c9fe8d34c771b894da52f951e31d947a1998dc29a84c771b8951e53689fe52f81a642da3e6a53949d1dbc3222378aaa92b858a3ff900a86790a644e837e2268d411b8d0b61db86e231d864609ea5bd31dd0b609e90b60488a1a0ec83020aa89ea98d91725dc97f61608c7640190c68d28be22fc9126643517337089ea42d8a1a0ec81220c082aa1b091723798e26a27915545ce74a32aa7dd1b8c76e42d83b21b88646199882e09ea58520bc9ea5d4a1e65dc46e342d827a27a90b60ec882e370a63662997721cd85821b8900631dc6c21c046e32fe90c68dea34a38b97f6265867a1b84c278c3870120bc9ea20b4bbb379a6c920bd0b60eca6362ee882e6294bbb87997521b08caa160a7dd20bca8687987369ea97711dbd0b60ec986609ea6365cd876e286a5be89e86465e78de639d89ea3708bb91dbc27a2a3981e27a8bfa370873625ca2da80b909a265864641086e31eb80da0bf46ab160a3850c7da520c6cc7692b41a7069831a1aa951e54895162a38dc20c746ab42da96a0c6a47a286827a0698e163c0836a20983b296fa57289e8cc69d9a8d617486f682d9ca21469f5d0c7cc9e681431b0698e163c090b60da882661994be61aa87e673827a6078c9e96f867a331979e1b886f682d41a742d82c62aaa96aa5fa47a2868c2654791ee47c95222a38de239ca5c227a8dc2466919e46891a66818c1220b90c641d8e3a25c897a0c6831e387873201b88360998be23dc86aa3c495060a5876e0699171309c27a28688260ec81222529b0e30987ee022a97591ed8a691e98a9a60c6f67a6697f4d2934e52f981e0ec8122286a97b09ea582900a977166a425a5ad0b6a5aa87da5cd19aa5bdb3e3ceca8e3ce696b42d827a1b0a96a69491aa404a53e54783b298d97721608666)))) (q (q (q (ReplayFast.packedGroup 6 0x38a460b1ce8b9679f8b9638a873a182870f90b9721182cf922e58e2a1b48de21ce860a1c3919285f8ffe0a68bfa2fca1b29ec98025ef8eb225090925f988926c994a9182cf921ce8e2a1b48b968be860a2848abe3a88e160da86f67a68efe8c8a42e3f8c76e5f4460b37895a60a6a0f63f8860a43184569684f932e58e2a1ce8f92199873a38a8b963e486d2160870e4648ffe403898e0a6a1b288897f63f7e6a692e4f935c8a2ae5dc4b971ce8b96199866a561a2f21ce8b961998f9238a4b972e5a7be38a4b971ce8b963f7866619aa2f25614fdf2e5a2f22e58e2a1cea416263828a98ea892561a50e2fe95dd2e5ce2a1ce8b961998f935dc8a7a4454b9738a86d23858ea23c09e9a1ce9e8619e861277e8b968be845658589f6a244b975dc8b965614e2b1ce836a0c886c27558f926048e2a1bd86520a68a2221ba2ea9d98f9a1a390c63f7978e9d286093e4d2ee93f8a124058f921b0870a3ffa19e6cb82869534f93755873a3e49e7f19986525c84f934059d560c892ee1ce8f928ba97222fc8bfa60097be3bda6a9405d2ee93f8a12755873a405864619986525c8827e9ea858a600501793f9d561b083224bb873a961868e7a19e6a3bd8ece4059e7d968c9ea38b50171c1a0aa401898e266829a431901660065874bba4fe1ce8c223bda63993fdd563335e979688875755d2ee1cea4fe19a9d568bc9631755d2ee8bca4fe19a866619186c21ce95867558e0e1b083221ba841e18f82860dc5d57191857e1ba841e18b85ca17385c67559e969d084d69c2a93993fd2ee1cea4fe8bca76593fc6c296186c24bb873a9f08f929f2828a38386ea79aa4fe19da6699f9c58a58867c338386c24bb873a1ba9e6a93f867698e67ab3bda3229aa97d25ef8752990427f044827e0bf679b3299e3d9d2c45627aa3498bac6ca0a6a2e999ad6222fc958598ec58a160977d976c8e6a4952ef1ce92ee976a8ca5fd65db1ce92ee647a5da199866a5dca3e658565db1ce92ee64786c28c49616961c67a97652ef4bb8cce1cea6a21918666194972209ea58652a647b29e913d333c73a3aa86c233397671b083222889a6256952ef1ce8e169d2867a4bb8f027a186665e3827a98d95392f6c6ea9578bda39b975b16986ad4bbc27a1cea63a19986c23858e6a286867a0aa8e0e9d8a3e61baa55e4bb975a9daa47a96ca66a5d9663b19ea6399d2c73a9d2a767a2f96319d2c73a9a8866619a95860c886c229ea0fe44f90d28678376068870a15f858a588a6bf107a7999a8c6c20c88a7a9a7d13e1c1663b1b0a5d91ced26e1ce660b6cf923f2a28e9f3708cf520bc93e21e473b48f827a20b924648f873a3a7864619986520bf9716047949d20bd24648f873a385867a20b8f027a186665dd93de4f6867a09e876e0ac82fe635811203fa5a920bd23e09e923e491873a3a7866620b65ab011a15296a482f39a8a1a19e82aa383a762385a3e6957882e4b9a47a5d765db1ba9e6996aca9a976655f38386ea8bf523fa2f923d91ec6ea38382b29da818e066a84e6c2804616fa87148fc73a48f924727d950643a90124359b3e4348fee2a083221b0a47948fd24648fa8c20c889ea2a28dc233d9176462a19e68f909e6cb8376a0a89720a48296054806ea3b652b24f8235940c6c2938c58a1c2575732898e11cec73a2848dc22a28cf6a4391764628646867909e6cb9756a0a647b39d86b21c2a45b13f8e958c8ca9224d8aed85ccf720995277160858a51f4e6b19e8e691cec73a49bca8a370a5293e8c76e507473b3e8913685ca6723bda8be27a927649b95e22a28dc20c886c233d9176462a19e68f909e6cb8376054a82a25c82920a5873aa3b617385c8fa18c1e8be50d6173a2fa17227a8a8a370942a44d8cf645d9182506a19e4318beea5461732a489ea24e8196857cdc28c15fbf8c88711626ca928574fa33e891eea2f95f53e8d1ee3e88ef662686c26d0589b3a7865219a95913e8d1ee3a7866a57a8e767ef95ce27f8bee2a28dc26264e9f0c886c23a7a0aa40190c637092fd3b6e24e40043733e8837133fe17233f89222918a4a22f89ce3b66113235a5a95ccc41e38386ea18f4b9727d86d2378828a9f08b964349732844638b27d95058d3ca928d3637f2a2a8298d3e72a2bb89363bf6333379865297b5ab73708a8a1d989fe8cc8e2219183060c3825a036a82a6ad87b18ccca8a27f91564588c12410a82a8cd825a03683018c1ca8a33d91764629a3e8b6d09e879c80298e60cb27f8bee80bc76697b588b85e8e215d8ca8a33d574b5d2988a2fe97617efda3a507574b2fc8bee5d25b431ba9e9969fce769f68e91681ca922439fbe8af589ba558e915d5c2868e257532438aed5d3e502436573328b8ac9541ca822b24f373518f3622a54db3bda67151bd41a23994214bfc98e938528b1628c9147bcabe1db51732a38e9628c884545ad13a461514f1d8a55d42dc58e1c450672538ef62be503b23c8d413aac65219a95a53a7c6c21c1489b) (ReplayFast.packedGroup 6 0x37089ea68e98163e0983a2fb903a5e5829a3798e1e454a1b2429a2761d8876661198322499f7540ed83a2fb8a120aaa43228488d22499ab660c4f83284894e90c440b1a3827e102a14d38cc76623587a906fc1be91f498347b80b50a5cbee201a959093c2920a5824e6198e323e0a26226c8982191865e19b97aa5cc9741260c2920a5824e6198e3244d982a9ac8f823bd98722fb8a06385832261c913660a893a3f8825a0a0898288d86d6615a5da5ea4f830a58292a01988138cc2960a482c6093986692a98412e2c8e68cd42df2e28cbd0a5c29602d893a0658dc22a28a060a2832239d99ce0968f828bd80da423a42a08b42970a4824e0a58e3202d8a060b18e760b788d22518a8a370a5de445903a92a98162fb8ca267982d2a4442df446829202d82c6370a5de44590a20b79845445e4aa5e550a30a480b60b1903a191866e4458a964288aed445e4aa5cb503b0a4824e0a58e3240e86763318ca279e503b0a580b60b19a3a37082923858c5292a974a7b285da79d4e331db983920aca061978de697b42970a580b6536828a0a4882a19b911a536894e2818e165d181963338a8a370859e096a92e08f482b02d8e16333825a40a429702d8292446a8f20a542df0b1a4a90a5c82a611424f3858abe4458f0e0a4824e61c8e3206582c60a597aa1978de67a1a29a1a7982a0498932164823d0a5c24e0a4828a90598823858abe4458f0e61c8e322818e0e0a582de3dfa25a86790da69885ae1ae88ea3b98d12615429709382920a2a4166208e162af91163c38e32191866e5d09b4238381961ae8ede9da841e0a542df065903a0b7511738c893e065a6320c8828a0db81a28c54e330938292610a7ea434a19e4358a7e2af828a0a48e162aaa55a698832244597aa1ae836e6208e0e068a2fe39b8a667318f0e3b990b23448e31731ca7ea08985620190ad093cabe093478f1b590f502dc29209380b61e38e1660d934a4d389ea3708a8a065827a8f89f7e29a9cc685f8f0d2cacb2a32f4a5b0658a9a8f882fe7df8a6a0418b262965f7f875a3e1102c9d29d7424f852878e0658a9a2a089f6385827a8f899d229a83320cb8dc285f8f0e73182fe04180f28b4824e2c983d62d28409731c5da1749cc67df851a140a0ee804a18b31ea10d85fc1962a6893e69c88763258732a52614b1e382922a089f609ea636370a7ee4cd933a5cb8e763a4918a460a2224318ac68ea88d25e5867a89e82b296f82fe26a98168b488e2207983183dca9a29aa3f68545ee72fb8e215efcc9665a850a1459fc9428c9b25cc50930498c3a3ad859e862478f1e38292424a7ee02d478f1e397be42850f72a0a265428c65e0a48e1689798365e78e760658a8a3708e9245d918a86c909ea37a37e40ec25a40e491b3628f0d1e3c78e0a4891a424d5ba56c8e7627da0f656b8dc22a089f64288e92096918a673a2222349e41246c78e0a480b627d8a8e43d8dc285295ad1e3c2925ef891a4248a060a28aaa8ab98365e7981e39d8dc21e3825a85f50935ef891a281828a0a48e162a0a6ee86590d243590da096a19e6cfa25a0b980da8d3a946065a3e20c5836e068822e24f8f0e3709ee5246c2924248a0660da1da39d8a8a370981e85f825a8df891a4238c123259a3e45588023889a722fb985d85fcdc22a299ce24f985ea0d8e91424ca060a282923858a829bba19643590da0969b3e431a25a0b9a94685f8dc269e8e227b9879e4248f018d3e63e5e562af89798365e7893239d8de62a28dc294d825a673625f2a0a6ee4359b3e3a760f756e95b239d8a8224c8dc2673825a42859cf0658a9a83da3e143dc0b62a38dc2a2791564358e269ce8de223d88da57299ce56d8caa43d880297f61db85f825a86598362a6819624c8e762a28dc28df891a4238c9668f880221f61972a0a25d85fdd5660d8a9a065a3e224c8e762a28dc283dca6a21d8e921cca1d9755ce763eecdc23ee5b271cca1955efe80202d52ef8f086b1444c6765cc5093605819640ee76a95741bb08d823e06e80ba0114fe389889ae24e819668e8a96333a3e29daa8f229a887621f8b8a32f875a31b80823ba823e3e4c53a08b4e2b27aa661333da3a2a5819624ea6b28f88efe29a9a7221d8cb635f875a020823d2e5cdc240e489f27fa3a121be4b2917473b27fa591182ca9a09e868e0bf827e03fa1520d9825692c440b37585e90a5c5ca18b42931028abe0a4860a38a8ea21ce8e160da86f6227868e0a5886e3f8489f0a48ccd102c2923858e2a3a88f020da86d2a604293227a2f20a44297284a34d0a4ce1638a8ea23c0860a1b4841e77e889e0aa867617b843a0c8a41639e82920a58ff610285a63ef863a86aa5ae0f485e63699ee5227cb963e4866a182867638a86d21ce83229058e7a0a18ff6169841e18e89ae50c866a1cea26222795f13e4ce2a3e486d2405e2e292f4f931ce8b9619a961638a86d215f89f6378a4be4699112445a2220688a7e16b95f2234943206582352e5e2ee)) (q (ReplayFast.packedGroup 4 0x488a1a3f8a72225190ee102974143bce1639a8fe29ad8efe85b8a4a251824e0a480b6571a722286812261c81be5ea8de60a689ea2aa865a2fca5ee1d887ee9d78092022a5b608b823e15090a314e8ee93f8c0b60a4986602d829229e824e5718a1a0488e6a61c81be5ea829a27a93664da827a95ca5825d0a4022fca34a4549166867a2220c886d60df8ac606888d208b4e6b0a480b606f97aa27a824e5718e6a60a8fe25d0903b09ea6353f8cde60a68aaa1968bfa97b87621d998563e0c1d243b4e6b093829202d95c628681224d9936aa5e41bf02d829209395c63f8a722284984206f98723e0982a9a3a68639a41bf284a65e5d0a72261093664da894e2bb8a4640e982a2fea68e39a80da04180f2096826e011989606f88d6615503b048a68d3f8c24e0a480b63f895c51edc9ea91c88ee1cd825a98d82fe5d080da1ed4fe36198f8260a8a7a27a93664da827a19ea6367df82fe5d098420368bfa23b87369448ac53e0c122286a68d260c76e61040b72608f8202d4ccf39d8a8a99440b7093829233395be26080b63858fe239d8ca2a3e4ccf27a8dc22a28982093829238580b6a3c95ca333825a9a2a2f53e0e72202d498309382922aa80b626095b2) (ReplayFast.packedGroup 2 0x2d95c61ed8a1239a9872102982a2fb81be5ea8de60a689ea3858aaa196a5ee1d8876661589267dda43d1edc29202d8e6a61c840a60a8bee06f97aa379829a27a824e5718e162aa98663c38a7a2b088fa43490da42990c68de876638b985619187b661089127af440b0a480b609395c6))) (q (ReplayFast.packedGroup 1 0x4d995c639a9872102982a2fb87b69c88a1261088f206f9742047868e98d827e0c3825a09b89d20a990e20118766615892620741bf0938292) (ReplayFast.packedGroup 0 0xb70a4824e02d936a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,27952979976),(4,71118664410674934230664882949124),(23,14315832778760),(24,61429389),(45,21512909343),(50,32130567823),(52,26757124263),(53,7084654624837767),(61,3500750621911618697),(66,6836920374337156),(79,13766483845257),(80,17626476175935),(87,8811378329066123),(88,8987161398162573),(93,104107),(94,7118946850904203),(105,8330240348703),(109,11016496292491),(110,984044738857056728324228),(112,41755271),(119,31998184587),(133,7366887130079885),(135,114241),(149,12252776573075),(157,6836921314907270),(159,12667108536965),(164,21506589215),(165,293094673543910906301551172),(172,48048275),(173,3501489495608204420),(181,19248976242696),(183,32274502853),(186,211791),(191,12665898739848),(196,196383),(198,26334743264312),(199,4476745495641144),(205,23932512403),(206,8744181219902),(211,32927468173),(219,19657937923086),(220,2291251243922454),(221,19662099985422),(222,19662099983374),(223,10066995192540174),(225,11016497343630),(226,13078217176214),(227,13078217176206),(228,13078217174158),(229,13078081645710),(241,1173420042735280538865814),(244,21043474884114),(250,8742248823245992),(251,20079519484420),(252,219929),(256,30645766788),(259,32945591500),(260,20217226874374),(261,10351222039006729),(262,20217230544390),(268,3284542999021292676),(269,15829951401606),(282,8174891275718697),(289,16588422853265),(312,8329029759496),(316,61429386),(340,17556534023823),(362,17626477194911),(363,47270113360),(366,32528492178),(383,2051487103507484191878),(384,151305),(385,3813547374854559264287),(386,3699789717421244569),(393,10384342939601924),(394,9859947972275208),(395,13081444705446),(396,26198391443512),(425,42160645162),(426,26328300023849),(440,9023792647069805),(451,6415117670436895),(455,8386960924953739),(462,25854782762537),(463,99678797),(464,11406618723912196),(467,30655221957),(468,27432946308),(469,31326309001),(470,30654171780),(471,11770662554756),(475,16265550367),(476,13834752984389130),(478,3898442473229323908),(480,7335878509758284834),(483,4404719690462233),(484,9022686680399502),(494,26130479638620),(500,22860613667),(508,15970888681608),(509,572450534687663447895600),(511,5522757997423781415),(515,19257708261896),(520,16108059989642),(522,2183407863385043478),(523,8495679036007052),(531,11688643994617868),(533,62215818),(539,1064426750417419538861188),(542,16245767637132),(545,7081983121665035268),(550,8328092872223),(551,4406377425703480),(552,11757088458443790),(553,11759150178276366),(554,11759150178274318),(556,2309849960703854457999),(558,203559),(559,16383207118022),(560,14321487285390),(561,16383207117966),(562,16383207115918),(563,16383071587470),(582,17694252712113),(598,170783),(607,307644377235823480910674966),(608,7186149386780703),(609,4476193599430218),(612,26267917777943),(615,14926295303490582),(622,8813096587072666),(624,12185801661065),(625,20285677914628),(626,39487557129),(648,19662508932634),(655,577218765406924967523350),(656,13036187696),(660,31316855437),(662,984146629422577413859473),(684,16585867952182),(688,24204447889481),(689,24202299093072),(690,47270115416),(691,47270115408),(692,17065009512488),(698,17622442815696),(699,15491466895520),(700,17622442815648),(701,17622442811552),(702,17622441762976),(708,276136600307386213720409092),(714,32274501348),(724,8668024526164630),(737,4494256902109507768),(738,5912705703813616136),(739,8531211577296034),(741,8606204598857),(750,1155105335647731216439),(753,8213862748890262),(755,199463),(758,2900741232334360312858),(771,12674635349135400),(772,213845),(776,67224217),(777,26190861070384),(784,8742248823246024),(788,17074703667368),(789,9059457384681640),(796,8354875116201114),(797,23380892883529),(803,51728549),(804,12956454058762288),(816,16524535210637),(817,63036108),(818,164639),(819,109378164),(827,4620674625356528802),(828,4602448016538431650),(829,51035564124),(830,4530145099213014178),(831,17626474857167),(834,4620675243831819426),(842,4258729469528560190),(848,4265295669664329),(856,2374754780246983384204),(875,1118157381336404369464),(877,33618519735),(896,13413025589534768),(904,25854794059832),(906,25855332248632),(908,5911824375046506504),(910,219935),(914,8847524773337740),(918,17625670340792),(930,4329870759137673273),(931,51035564140),(935,51035566684),(937,26267917806702),(938,6414017755382329),(939,26267917802558),(940,26267916753982),(941,16588423123601),(948,1206236493492571726492822),(950,22075761285212),(951,17626477227198),(952,2039434103625912880),(953,17626476174526),(954,17557085609150),(964,7009925527627107332),(965,201485),(966,4602449191089046690),(967,7154040715702963204),(968,204661),(969,7172055114212445188),(970,5316572067735800836),(971,276136600307456858147800074),(972,30655220356),(973,1044226288683509637134),(974,51035567181),(977,203529),(979,207625),(981,17693045806308),(982,3523669570886154),(983,199439),(986,207631),(989,201493),(990,204565),(992,32400837777),(993,4263987179180569),(994,195425),(995,199475),(996,3753727289901521032),(1000,3680295232362003992),(1001,221983),(1006,16809259617),(1008,14868144796308),(1011,203625),(1012,2292127782252592666),(1014,211767),(1015,6893893873236750398),(1017,160563),(1018,204601),(1019,211771),(1020,213819),(1021,4476807366065690),(1022,208751),(1026,31863181509),(1028,222017),(1029,8743630961712),(1031,201541),(1032,203589),(1034,8606189629972),(1035,208709),(1036,14644820326779926),(1038,22724817553),(1039,1044190260436247273480),(1040,217929),(1041,219977),(1042,15102217163934742),(1043,14820742187224086),(1045,213837),(1047,217933),(1048,219981),(1049,8988606532239505),(1050,4295601049061874729),(1053,217935),(1054,1216004116748851499054230),(1058,208721),(1060,8493479472747153),(1061,215893),(1063,219989),(1064,8989227831878287),(1065,14539267210513430),(1066,15207770280201238),(1067,14680279577826330),(1068,14539542089471002),(1069,22005416226857),(1070,7083676930625537058),(1071,199535),(1072,208745),(1073,215929),(1074,201581),(1075,4476030499710358112),(1081,34418831505),(1084,7155734524663464994),(1085,4404720629986329),(1086,9024343485289144),(1089,196477),(1092,34273579670),(1094,8744182496793),(1097,25922426403896),(1098,1792762621681473227908),(1101,30252831392),(1102,217969),(1103,11300861594058266),(1105,191337),(1106,29851473549),(1107,8177644745035333),(1110,2256100638004920888),(1111,8989158429770905),(1114,195441),(1115,6836922119166601),(1116,6857161249587763780),(1118,2292234987865419832),(1119,4602449119003898018),(1124,2292090394021740054),(1125,2255783217497148484),(1147,30230747679),(1148,572496741056340161753136),(1167,99678841),(1169,8606200398367),(1179,8744182514207),(1181,16515260777009),(1185,1681505132091699915806),(1186,12956454058762305),(1211,19738880660506),(1215,25854794035223),(1231,21600898939930),(1307,3718013432088535576),(1345,47277458008),(1372,4494115958587740834),(1373,34418826897),(1425,17557086397166),(1484,17548210688662),(1490,4330647020657496652),(1491,6362184405965375496),(1492,7931631050267296),(1493,4584115506427255372),(1494,21601972681754),(1496,99678836),(1497,10075257795805727),(1519,6486041946020408),(1537,8953347644386928),(1569,8458432946422353),(1570,2183830762375639088),(1574,8987504601809041),(1585,11758256689549838),(1612,8950876178545733),(1613,14044964883008),(1614,4477021058021438),(1615,8668436978551967),(1616,3418389980394518),(1617,4601497422166322841),(1618,17140997254809),(1619,6676542930454),(1620,31319214733),(1623,17143550808771),(1624,9023997978407528),(1625,17555867672259),(1626,4257884090183741452),(1627,17555867403921),(1628,31320526473),(1629,61164169),(1630,14320680120977),(1631,7262026318266961),(1632,17552508808857),(1633,19669758524954),(1634,13460100985929242),(1635,2292233335369645594),(1636,15969947562632),(1637,6203464102778889),(1640,15691840557700),(1641,1118067449461121245192),(1644,3970394376727765644),(1652,53839505),(1657,8606340929556),(1658,8952115817449114),(1660,4060994341149155980),(1661,8742247204226705),(1662,16248049338001),(1663,30253352593),(1664,16248049867459),(1665,16385488820896),(1666,33468268697),(1667,32265832045),(1668,8947705116130871),(1669,26195163918416),(1670,32400311953),(1671,8739563109429905),(1672,49888913),(1673,17556937978518),(1674,11758256690336270),(1675,7047742447976478),(1676,16383207117454),(1677,9024343482921113),(1678,59085457),(1679,28397945263135),(1681,11759152459977801),(1682,2291251243922446),(1684,51304526401),(1685,16378902418055),(1686,7258857692533897),(1687,17548070436506),(1688,38402539033),(1689,17556950860472),(1690,17622441762509),(1691,26267918565943),(1692,16593123120273),(1693,25854790888985),(1694,16808985156),(1695,4406030335507504),(1696,13237654560985625),(1704,5930543354754667588),(1712,8606200404553),(1726,4618734459232002056),(1727,4295746323652600430),(1728,4494257382739767465),(1729,14311925762056),(1730,6838365632402564),(1731,13696690890888),(1733,6836922121267857),(1734,4330717666156254774),(1735,51035562573),(1737,7754883066042437),(1739,38403325462),(1743,213885),(1748,24274784544860),(1750,15973171958408),(1752,4477020783280695),(1753,17135753573012),(1756,51422460984),(1758,4476814886206520),(1759,4439367835568378503),(1760,17479216169535),(1762,8953350883729571),(1877,32830049),(1936,24206058496073),(1951,6415117267010105),(1957,3970500136137726084),(1977,13237654561002040),(1978,21516594318),(1984,23376453472788),(1992,8601228253153396),(2000,4060994472941265550),(2013,17551438220433),(2014,9023440716634148),(2031,37732249648),(2036,8317004497324045),(2040,14521324611720),(2046,4401715875092389900),(2051,1792258147742279864452),(2056,2198916025699580801072),(2059,572496579138409833197590),(2089,4258307258665177662),(2090,2291252317664278),(2098,1118157697787845963798),(2101,9023443386276425),(2108,1750639122732821512),(2109,1922161172281818157702),(2110,25543392918),(2111,180321),(2112,25854794034713),(2113,8177645703238340),(2114,12885191691639851),(2115,61429403),(2116,22967089928777),(2117,4776140112451341316),(2118,17135753573000),(2119,8323788976648),(2120,5173233621013901846),(2121,34418825929),(2122,34288812727),(2123,17143555274912),(2124,16385488818830),(2125,27836912270),(2126,15967659050632),(2127,16383070510219),(2128,5984022775561750540),(2129,26267917779511),(2131,7084724688596113),(2132,13353362459780),(2133,8425243860378778),(2134,9059459271868607),(2135,2032896065431836864543),(2136,1201699009486669683989658),(2137,4476028846138249758),(2138,2291726768534783802392),(2139,15491462938769),(2140,26666383713284),(2141,193345),(2142,25915983163440),(2144,1173364647401716808240264),(2145,8742239531753512),(2146,62215835),(2147,6415121025106489),(2148,10106036327320598),(2150,8742248285573317),(2151,211743),(2152,10351220562611727),(2153,8318658068945035),(2154,201523),(2155,157479),(2156,211839),(2157,51430864984),(2158,20217230544935),(2159,34289608370),(2160,52529829),(2161,181057),(2162,32677944036),(2163,27432946341),(2164,13036190776),(2167,2309849960703314965645),(2168,8773574548860052),(2169,1607637500241109993959499),(2170,207685),(2171,8777846443307177),(2172,17143951617705),(2173,5626939129337237528),(2174,17626477227249),(2175,17074301002407),(2176,7930802914541198),(2177,8988677133927586),(2178,8175373655558280),(2179,17626476176031),(2180,48053905),(2181,38403325465),(2182,13413642182628378),(2183,11760322838567497),(2184,220001),(2185,34273574545),(2186,9861050579038742),(2187,32274502889),(2188,38403337759),(2189,7332601893298820),(2190,8989294401258658),(2191,9857679023157780),(2192,28321164849200),(2193,8743765176375),(2194,13081444705449),(2195,28672831051868),(2196,7754883062094411),(2197,8744165195290),(2198,215833),(2200,15490927116433),(2202,13080367537263),(2203,1485095454364371966786586),(2204,17624591610061),(2205,26267918560799),(2206,29039083673),(2207,9024343201890457),(2208,3885295692415701651976),(2209,11759150178277958),(2210,59076255),(2211,605513308098220364005706884),(2212,8460291593556135),(2213,7050572180034180),(2215,34423030417),(2216,4477021053038654),(2217,196431),(2218,17624591612105),(2220,8738860575),(2221,8989020060222626),(2222,13484357070920265),(2223,16383207119558),(2224,7189247013237389),(2225,11970670340643401),(2226,7084724688596116),(2227,4477021460674622),(2228,3500503712831706249),(2229,7332460551545480),(2230,2027928117216508417978443),(2231,1894291771749365517444),(2232,51422460976),(2233,19731230257200),(2234,2290839871045146),(2235,17077404216),(2236,59076249),(2237,11971292709302292),(2238,4476739046882841),(2240,13353360888966),(2241,4581015158513762847),(2242,17076600345),(2243,195393),(2244,8738848281),(2246,17625670316183),(2247,47395926064),(2248,16591649610400),(2249,5912387943878922822),(2250,9024756205596856),(2251,11266773109730857),(2252,1117904827292116610582),(2253,5912387943879447048),(2254,13248581618389529),(2255,171849),(2256,17544983164054),(2257,2256064898767034953),(2258,13237652943826473),(2260,9024756339023505),(2261,17625670340761),(2262,4476810993090074),(2263,100204087),(2264,1173570270730616077368),(2265,7330465538974344),(2266,13833995626641),(2267,4476810993892408),(2268,37732252728),(2269,11300238277225480),(2270,215881),(2271,45666857492),(2272,55314775088),(2273,26328300023856),(2274,47277470305),(2275,14818675486108680),(2276,5912388563428479496),(2277,19662099985433),(2278,14645029713793112),(2279,2254513485438270998),(2281,25924051986524),(2283,25855332216345),(2284,4992312894565125124),(2285,6001896435775735816),(2286,195413),(2287,195405),(2289,471039780941973018393238633052),(2290,6836920374336134),(2291,5588619561984085017),(2292,15491464532640),(2293,8318658069502604),(2294,5984586550283639364),(2295,3027449752200130365448),(2296,14109008013457),(2297,34273579673),(2298,25543126161),(2299,15139800160277),(2300,8777846453801656),(2302,2032896069284832289420),(2303,16934844335766),(2304,1995748863673328013446),(2305,49888921),(2306,24202299088921),(2307,6674125176346),(2308,10351428197436934),(2309,17077386774),(2310,16039743163012),(2311,3811382051075671731209),(2312,276136600307031751799606276),(2313,4348554215717937804),(2315,33320479),(2316,30255718560),(2317,8953350880052878),(2318,2256064280291217990),(2320,8317002333592137),(2321,29167271566),(2322,6203465982613640),(2323,26267918593086),(2324,26267918594622),(2325,6836922120737924),(2326,13378667727053355),(2327,2078759212486459722884),(2328,2078759212487132914313),(2329,261619953289292855430646852),(2330,1044226431070402024518),(2331,17622442811081),(2332,13039342100),(2333,1948797509168566804),(2334,22071987420698),(2336,16589218980488),(2337,32400839825),(2338,1607748324930485331472455),(2339,17143555268768),(2340,32946379498),(2341,27432946313),(2342,290681526059101579167420450),(2343,290681581417453893118873634),(2344,11757088458445326),(2345,4477021455691838),(2347,22005416229944),(2349,14252096430734),(2350,26267917808190),(2352,7047339814490758),(2353,26267918594670),(2354,2309849960703166847620),(2355,6891571704267030038),(2356,26267916753995),(2357,8668024523800214),(2358,16930540704406),(2359,13449174320472655),(2360,42979328574),(2361,8777846451450025),(2362,13078081645583),(2363,17557083483807),(2364,7050432593597062),(2365,8847524772546700),(2366,17548210693279),(2368,42979328543),(2369,24603868814),(2370,48054431),(2371,32405557920),(2373,14038138165892),(2374,2292093695785998921),(2375,2292128675071028761),(2376,15139800099341),(2377,1009284532702381567085943364),(2378,4348694953204194444),(2379,15695473642125),(2380,38419578393),(2382,7751577682121349),(2383,8744182520385),(2384,17005708940430),(2385,1097437019286539520254084),(2386,33462235784),(2387,14866131792534),(2388,1951815966526823238770767),(2389,38402551327),(2390,75001375),(2391,17557086126263),(2392,7612490271502984),(2393,24202299088457),(2394,27432143492),(2395,16383072373902),(2396,27022147737),(2397,26267918564407),(2398,13699912116360),(2399,17626477228782),(2400,7613658501032071),(2402,6993816457030715432),(2403,8989158439760056),(2405,2851421384130754590),(2406,6836922119429764),(2407,1792762621682012202116),(2409,9024343485272729),(2410,1894291771749365779588),(2411,16998448837268),(2412,27432946317),(2413,16995225774216),(2414,7444245549810489882),(2415,13837351069841),(2416,13449174320448031),(2417,7611459477776519),(2418,16383207118025),(2419,3608801210791957124),(2420,11635106588808),(2421,57604880472),(2424,6867784797507066399),(2425,6903989515847233046),(2426,2292233128675667487),(2428,14539748247901210),(2429,11724998480794650),(2430,13413367303670806),(2431,4406032490075167),(2432,9024343216844969),(2433,4618172045046598153),(2434,109378169),(2435,15100150462819336),(2436,8178535827067558),(2437,8175443316396708),(2438,17071126559),(2439,92565023),(2440,25456159),(2441,2365785584796439774370),(2442,16999253881998),(2443,2032822425506220676228),(2444,147041),(2445,11635106588817),(2446,16515255534129),(2448,17618534701641),(2449,17626476176062),(2450,8811378329093786),(2451,16383071587487),(2453,7047339142091398),(2454,195359),(2457,1173570163732780195902),(2459,17622442807968),(2460,17624591604384),(2461,17623903435341),(2462,12599330949256),(2463,14820949679419924),(2464,8952248132759136),(2466,23450420045916),(2468,9857679029449236),(2469,17479212528247),(2470,1173569424516829969463),(2471,1750638092754107930),(2472,13036187679),(2475,14680279573894170),(2476,17622438854801),(2477,17622437806225),(2478,13078217174161),(2479,8988600884613774),(2480,17626474059454),(2481,25543392915),(2482,1155105406568379756600),(2483,19738880664602),(2484,4477018232093751),(2485,3428728344696873514),(2486,15969947823752),(2487,12531010440324),(2488,600867924394477550083646),(2489,185125),(2490,1921962380580192330382),(2491,47270115353),(2492,2365785303046307806370),(2493,32405557913),(2494,15966585308808),(2495,24202298040397),(2496,17626474853023),(2497,8953906156130998),(2498,61180553),(2499,8314526804757012),(2500,8812546831262891),(2501,4185614701918446633),(2502,7048439730082438),(2503,4258729881844619849),(2504,30252806801),(2505,8775843361131652),(2506,17622442786969),(2507,185127),(2508,5318195439232651304),(2509,1034912775658805415430),(2510,92324432),(2511,20217629527558),(2512,15967526671012),(2513,20218434833929),(2515,20217226874383),(2516,3500680253165605508),(2517,20218434833935),(2518,7048438654769801),(2520,16929735394966),(2522,33730668684),(2523,33341983),(2524,14524547674772),(2525,16036109831814),(2526,13097123768985125),(2527,17074032578728),(2528,20149715357199),(2529,9291426235683332),(2530,9293627406422532),(2531,6597218146120390159),(2532,8494925137920145),(2533,15829951401609),(2534,8315627945368112),(2535,16448426692230),(2536,16317835202704),(2537,2078759529145810095236),(2539,8736751118),(2541,8318998419644472),(2542,4476739052400688),(2543,8743630958640),(2545,8318997345902640),(2546,4474294779414),(2547,4476739050814998),(2548,51154022448),(2549,572496741761678349201456),(2550,51154025520),(2551,2255888631291473968),(2552,7048438648988265),(2553,8454711321846296),(2554,47270107673),(2556,4602518591439195810),(2557,99905055),(2558,51035564109),(2559,7048441742037636),(2562,51304526367),(2563,34426708663),(2565,16514325209152),(2566,4261784124669466),(2567,22075757606939),(2569,14041762306692),(2571,24202298039885),(2572,26130210419292),(2574,8811240487490714),(2575,42966741033),(2576,17626474052791),(2577,30655220365),(2578,32936921741),(2580,4257036908131267093),(2581,4257037736536470041),(2582,65137387),(2583,4257882987718301721),(2584,4582704558118308376),(2585,5921439236297348),(2586,34157226730),(2587,14937676148402),(2589,8319001795024952),(2590,8811378329081498),(2592,4257883261515100209),(2593,66713317),(2594,8742248280051849),(2596,4476744293707807),(2598,7191382290686121),(2600,3500503712831707785),(2601,16860071664265),(2602,4476028848290484899),(2603,17074703650979),(2604,17074703667395),(2605,4584398230452530326),(2606,17074703664808),(2607,16257400345),(2609,17484837060127),(2610,16257412639),(2611,16383071298190),(2612,6697629222511246),(2614,2256065246125928504),(2616,26198922007583),(2617,14680279574419994),(2618,13237654554444343),(2620,34288812689),(2621,9059871719006865),(2623,34426707127),(2626,6633563740329513520),(2629,55465275969),(2630,34291178679),(2631,10106311206278170),(2632,16808974921),(2634,6413467581968921),(2636,51064928884),(2637,11564231223848),(2640,13237654147853849),(2648,14868009003144),(2649,2069319032077952237082),(2651,56001623117),(2652,51438220365)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34426,get4 s34426 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34426 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36bc9f636b64d3934a501948cbce3e384162c183d1793de6a78186a2793484b1cd9f029488849972c3220a686d60df652b065a529969c04e03a65a32d58baa1e88d3230165932d689ca1d0901e3ef471f1c784f1137c5d2137658732284f1960c8d2650656f2ae832a1e25a7b69ea541897d0d243a8fee40486ae1c185a6897654327d85ad229c2ea86c88a594dc6d239c8eae0c4a395389ca0619a8e252baca0e2a58ae9949ca1e3976513769a4fe77044577ca9f4a1159ef1940dda676b848276f438f0ca838d93fc5166f364d3934846e1199e75934de3a11d9e29841ddca74f896e76d490b242a10592fcaa229fa5b922ae86257d48a722a88a6265a4d17d0c1ce7d083ae2918a4e23089d20e164b70e8a50d92cc3a283e64ab1e78741923c6ce8b89a6d91fc6be1c1643f253a48d90aca0e3bc8af18fdcdf63bba5a50ddc3221b083758f7c2aa37f868a9d84c1b30a8c1a88e635b0c88e7a8d685ad8f1c6de1b098597d0c3ae7d05f032799f018f0c1f29d663ab286a5818e8ca869496283279a281663ca8266363632a9a5e90b7c2de21d634f9508ee51d1c74683f634b1d185ad662c32286ca19e39e99898c5c3b253162ff9c280821d68b9239862f73618d6e21e598734096453accc363994a3b867a1b23ab8eb228e99853b8cbf63b8628f1cb8726220623739c8e9588acd12244613788895053e1c59a3e1524784d854285f513f43e8a168f14f870428231247c28a0de40fb24780f92f6e77615d46b71cda3dd088cbda1ad889a3e183b208889f649195f25698a7e0c886c29868aca44f963288aa7e61c25247a2f86b53e1d2461adcbda0ec9d56571828a088984229f89f688d90d23fba19e3858abe2aa8322956a61a698836e5ea98821ae81a29578e6e29986b65d08f8660aa4b696e98551adc43a164a6be1ad625f19186352f6c36a2af83c2088a25e1b0832227d8e162afa2f68bf8a7e2b290d28678fee9568bda8a362ff49194fd8bde25e49194fe29fa61a54e625f75594c988dd5062b28a7e6104ba719a87111e2c96299242232e982221e28e162afa2360c886c2897623788d822249186c20c8a8be8a69621899c28a19aa7c988dcba6088878a3858abe0c886c288da25f83f90d23fb8bd988dc2222e9878a491a0fe88ac6c20c890d243aa19e4049a620dd87061c281a2199857e9af9585865da72299a55d860d0129384ba70888ba60eca1824919539860e0fe69ee916434477783f828a1dd4ba783f90d20889a7a86ca19e8858ba569ed2460884edf3b794b15d9cbee34e46830aa86822d44edf23e94c1343ca821ee422375582220ec94c91d1d0d66cf9729088e0fe1e2836a2af83c208890d243690c68969a7a1d195c686ca80a0c88fee867828a8ce9a620db86ba0688d1a3858abe62086b73838f0e5d097663b78676a34862e39b84ee16986b51d1da7a5719a7a434a1b2a02a19e1e2836a2af83c20888d1a0658a9a3859a621ae8f0e60a936a4d9988224c8e0e3b9a55e3438a6688e874621d5a7b4359b3e5ca82215d9c41e5d0572b2a08ea9244c1d22448c8720488c5088e0fe1e2836a2af83c20658a9a38590d2436a19e86c90c6896972a1e18322a02976656f98760a29a628ce836e1ae973a0688676107a8d2164857632184f205d8d0e0069e96088a1815d9c93e5d9572b435878a0da8abe0f0819627d972a24ca1965d9d0d286ca80a435819627d9a7a0c890da89690d286795c60a2836e0689766166866e88a8231865d87269edb3e3709a7a1cca93221e57676209742166a6bd5cad0da89690d2867982256b893e0c8a5320a2836e60b81a2166a6be08c972a036866e0b9478b1e2889a1e289f69879506865478b89783b21e289f688da2669408ffe403a19e88895065d962af3e28e958a6e47a938625f1e2a25e8a3d24652a62674919801897c9f688dd7aa5e88a82541a1db435a1d76cf8eab39d8ca23a5478b1e28eaa0eca1d6569889a57161d749189f654190d2867a55a5634eab75594ca22694a91e2c2c61e28de675597aa3aaa311871d506387e60a435478b0b1878a387a19798897a9387ceaa9a8478b0a28d1a2098aaa1e247eb30e87e91e2c9f654190da43190d630490d23708e1e389866e1e24763334876295b4ba7a0296311e2ca8227da2f669e90a601b8b5a2e9878a301874240791010acc2720ac617f204890a972614b383841e15d9fb315485695d3c8e25d3a5656dddb767d884467ec427f1a3827d845c9be0a9a28d804c27a0bf5f7f2fca3497a1c29e09b83011edc17e1ed5cc716487b56d0da1a4d65ab70158b6a0fb59cf194866a566589703684e5573e11603854db1469e3d459d13e1c251532e68759445cffa3f250ef975900d438cde28d84fe3244a2353f7c0de847494727d894539ae1c683f49473ff900e86ca2223f7481f0f883da19047b708a823e06888d2228477704790d1102c76e573424f114a74506fc58a1609769047e19e6cb40fb1dd9f75035c0fa0af80d5) (ReplayFast.packedGroup 6 0x9c4a10e2f58b3e9925ffb09e83b628483d617484020c18b22975408309e808201f80760d99ffa76966ff1429f097fee6fe78f851a1419c6670ea10ea169ff99bfe18a9244b2b2c58b29924ddfe1409bd98a5e85a9244bd72848c229bf83b67388ab698aa46215d8eca27687c28a545773ba85762f5a7959bfcab600c8b328ff84369a9ceca3b18575992cc222ada64a9758ece98a66a3a2ea8ae975664b0a782a60eda5d69e983da15965d72a583b60a9a5d6917662b0f683de15b661f21a8cc5975c29e84548af85588ae20848b30ed9cdd0e0c38222c44ab12aa7753f9c6723f9a6858a1c2ea86ca2862658ea592fca960ee8aed929c2aa18d57532a4975190ce13646264238ef8e998d6c9f223b873e8adcf8a9bf625f39e83221b78ff587fc9f6929618343b8709856c98a9755e67434a19e0c886c26cb82868975e5f36e85e977ec6628c44c872438c8577cca960e88af1591cf1a39f964577bca8227e90ee9984cf31ba8cf11a6c69a87b5d6f3bc8c21759c6f29015ce3284a431676c2a2672c27a671c69687859c314e856236848a722990d1667c2220a4599b27da1b6694574f0aea4b1251c6c6251a4e1419c6e69874ee786091a9396c64e8914e53378866a6de4e438d68e1366290d1315c2ba4444bc398a8ee92d3c66a8bb4a3b1b48a3a8e04b3b32d8b4d2c4c9f21d9974d2becdd22dd8e59273c8da9bfa4be43449671c68b11186cdf63b9452b2df87590f1c8361e68741034cb3a27380d2174852a0f189661868afa9dd851e2f0a3aa1a74bc33148d8a77385062dcc5be7804afb1839daa1478af9186c61a2f28e4e394851e67880ce1839daa2bec506780496716f9dd9170c7ca1d343eb2848af90f1cbc20fa83c618685c216f99c9186c96a25999c618385b9170ce523938bca2dc80cd0f1cbca87f9e5e67599da18683c67a985c29d64bc3174999e6669d3e7539d421838bca0338c56394a1fe759452b03485d214a9d3e7508c567598bc287f4d773489065315c51e1419d4514acb3a27380d2174852a3158d763908bca2de8c463628e11419c89223f4d7731590661478d75419cc563908bca14b851e419850666e99b618683c625b9e09186c9b218680cd419ddb21a89da1390ce4e384c51e9ca4d7777285067874c573158b7614b8d75315cbca3158e123118d8a7b64e1367699d62f28e52033861235dde8e14786a27854c5735d8cc69e88bca35d8c4a24c85320f68cbe2cf819608b80c2043a2dd14acb3a034852a0faddee3158b7635d8b2a0fa452b2ce80d21749d9e315852a77c8506774851a6f49dfa3628c521688526086a8ce7359de6348889263e80b65b5a36a941869d315ce4e77e452b2ef85292f0ce4e75b4b731839e65034cb723939e49033c0d210d80ce2764b737529dd62f299c266f89ce2ce8b7210d869e033a3aa0f18c4e2de9d4a78c896e7914b732f299c266f861a0f19e3225b85da79149cf273a6a22ce861e39089ae27583021a749cf2ce9dd62dc8c562f08e420fa9dee27389ae3148c462e08b7e76787ee1469bd231ac21a168452b0fa9dee357852a3119dd22e085067674b732ce9dd62dc85a27758c573629df92dcce422f083ea77b820e6f499761469d9d0facd760fa44d314e853e1344b3b13284aa7754a4f1f6a6491f4e7820fb44d3185a6a23908bc2134869e0bd85d229390661f48c5231183ea85687e21f68b1a2ce8522018887a9d24b3b168856d1f4d0661348e429a886161a782f20bd85d217685be31587e21f68b3a15ba7a29a9a706134856e9e88e12773806e1c687d22dca2b67b59e5e7859dee7b49ce2369824602b8bb631a814e90862b71419e21384ce1274f4b3b148a2b62ce8d9d384c56e751a7a29c34c571858e4213485da174869e0bd82f22f0a77e313a64a2c78b763848eca31580629c1a75e7519d661419d3d9d7e72a9d6c96e7b5672b7888506773670776da5137a985067824c573159be676d851a7a94c576fd8c56148a51225b9ed61469dc9944dd461429d65315cc5679250671348e429a886161a782f61748bc2048a7069df8c4e15b8b762ce80627929bf6315c50e9444a4f2f089ae29381223138c522c790663844a4f9c289ae9ca856e8ad8a4e1f8a77e3148c56018a3229d2de4a7739eda7ab9dfa6fd884210f94719cac9ce26ba6a69ca8afa2918a921f88d8e23389559a9cbc23b28d8a9a96707048859a3144a4f27589ae2be8aee3b28a4e0e186f52cec9d63b2a7061bd8b3a84383859d1c02600681358adc3de2758b7631e84f2843803e0e1a2b61bd66ab009801a04b66a79c18b1e31166a318799719a4e86602ea40607b668f0be87e604f668736983d12dbcb6e01a83ed82ec5f694860af11083ed7a4e0ae7a48ae682e666b29b8395998c64e91f665f193a691994c3ae9ad664b2df8c4d212d056304884998fc39e7ba661f0ae81ea97bc32a0e55f432499f41973c30697382fd97ac6e690165df0918265976c806a476503595964e3279641)) (q (ReplayFast.packedGroup 6 0x593457709e83b62af85769c8a6362b4858660e968e2f4c76e61b4ad32b4963915dc27a0ed8a1215d868e95ca54e09fa8aa476a5d512ac27a0208c223bd8a120ed9d6e73884aa8eaa5c60a98302084a3c27ba8576163c3b61638bd250e44ab3088ef60ed8bd69c89ce22848a9602084aa8bc81920849e861d7827a7f8a6360d288ae6234bd728483b63089ce22a58ef602084aa09ea2f275b8ab61e2868e95ca54e09f80ce9dca8aa0a780462c88b462cf872e37585ba01885ea0d2849629c8ec23af85692f4c3b616282925de458f16395260a494552b4d73e1db972d12ac18612aa5721e2d27615dd46a16194c112ac15a061818e0cc803e00e8036006827a2ad895615da13e3af88ae84584aa7f8457709e89d26c384ab953a745020cc223bd8a120ed8a9675b9ce202084aa09e868e98da572953827e971a772274829e15d890e8b088ae98b815a84f45771a3a8aa2ad895615d818e1d780460d2a7821e2457705681fa75981ed12ac0823088ef675b84aa04a811203f843a2a583b60b1a2f209e868e0d9a8aa29aa6de9178b222d18b3e1c9a8b23758cbe17a88821259a0e7e5a06a761a062805a02a0918e1a17d8fe512ac0820ed80cd10cd4421db94b5033c27a97440833088ef60ed9d6e738808209e82fe17680ce24ba7223149e4678e8432a4da7e22fe94dd10cd5262f59481033c0820ed827a0bf84aa1748a960d983321918a120c082a20a982867f8a5b67a1a2f23088ef675b8abe2ad8cc62b49a3a3148432026874e2c58b1a033a10e11a994685985762f44ad302083b609e82fe12a85d22a583660cca76a1918a120c082a20a982867f8a5b67a1a2f23088ef675b8abe2ad8ad23b1a6a29b699923cc8b268544ec702084aa0ed8a1209e83020a88a960d983320a99ce22ad8abe75b8c223bda2f27a1a5b67f882860bf86461748ad202687ca78e8ec63b3876e51c8bf253d4ecf50e8bf25154ec728483b609e80820c082a275b945a0ed8082284827a0c082a22a584aa0d983320a99ce22ad8abe75b8c223bda2f27a1a5b67f882860bf86461748ad2245952602687320c588d22aa94fa54c950a2a38806329a5f62114ad33318c5210c809a1d38b16033846a5d2902d10ccc521d7994685985762f4843211a44ab02083b609e8a120c08c222ad84aa3b08ad20f580863b1a5d52b4cab60ed808209e9fe24528ab60ed808209e9fe22a58c2212a8ec2057a2f228483020a88ece0a99e863bd9d6e738988e67b8ad2314a77624599bd67bd88e066890e10c99bf07b856d2b4c3b6738a2f20208a127a1827a0c082a630884aa3b38a960a88ab67f88ec2057988e0bf86460a18ef675b8ad225581ee9b69992022a649623c1fa064843215b4ad32af89162498cc62b4994615da1655d2d74a15d9e392b4cad240bcbd25944ad32b499452f4e7ca5cf4ad31ae99ee1c090026cf95262fd988e6c798b912ac3b60208a1209e83020a882a67f882fe8bc8c223bd9d6e7388abe2ada61e45285d2176902e7c88ad266f83da10d84aa2cc8bd29008572056a00e07b819a2459946859857667bd8262fd986d66fdd6e0ed8c22020827a0bf85da40b8ab67f8914a7388ef698785d27c88ad20d28a9611a99be314502f02083b609e8ab67f8914a0d28a120c082a68bc8a963088ef675b9ce240b8c529dd99bf44d88ae15a502f02083b609e8ab67f8914a7388a12308834a0c082a20a98a9640ba722243818e21681ee9df8a7140bc0820ed827a0bf85da1748ab67f8914a7388a123088ef6987834a0c082a20a98a9675b88ae15c815a07e81ee245902e651a1661b09b3a11e9f2d651df367f6a06140bdf22861902e1b0974b859a50281848af2ad8ebe05788ae29c502f80ea042347a03d3b1cb221004e0b40b8f5203948b32ad99450cbc32a4a4928e85440830ed9ce29d6825a02081169d791363088ef633199ed020c3b6738832e080808222c4bd72fd94e122dc2a66df45771db97490cbe75a09683b63b18a960d9832a0c5a76a7389d6e3088ef6a229bda78ea1660209cde02e816a04d88b6a46807e769832e3ba8e0a10d856a86294d90cbdcde1ae85566929dd61129469020c3b69d6825a2a58ec60d9832e0cc8c2275b81a215da2f20208bd69d245779d6825a0ed8ec69da8c2275b85763ba8a960d98a622ad80827fea712924457706885753b1c3b67388c222848076084a3c204d82a603180c22ad99be9a989d915dceca3838ec615d67671bca0f99d7c20202e8a9604d9136245816a0d9815a98b416b05a832a07b675b0ed827a75259ef0ed9ce275b8c222848a96020827a2ada75e0d982129d699ee1f09136067a826059a7669dca4ca9e0cec29dfcebe15c59ef084a746973813606782ee17480c621699ed9d9c2ee17499ef67b90797f6c5067f6675b9d78a960ed827a0d999be78f81629d6675f0ed9d6e2a580822ad8a6e0d29ffa2f5a4919d6c50677f64939249da59d2cece15b9a5610c4bd729b8a6209ea2f22a58ab6) (ReplayFast.packedGroup 6 0x692918a46098d60fc909e43199be25c92fe38898921e786296c3ddee5f55a4b83f90d66cf98ea48f98ed5d5d8ee1919a4a63597565b3a3128ac95f619e97d5692c6462a28e7683fa1d243586be6cf97d63a4867e37098e95d5c6465d5a28a5f5575739d8a8a91f90026cf8e923a58dc22a583a263aa12e5d559ef0a4950208883ba63559bf282a4b63bf9df1669c3b673859934668f9639e89926cb594719aa7bd63ee4c204c80760d9508f4239f01623da5e29ba4ed622c1ca94158170ec80b5600c6d21a357ff1b4998a8e057ef0c883715f7c6c2194a2e695647b71d988061eda1415f2ce964418ead229c8a69ce57b7191a4061aea1d15e8e3c20d9574b0a8839a0729ee95cbc65291f571b2aea50aa2d56bb0ca8aba59bc96267a508f42382ea844559f9b0a34d528ca1e1a583094d7c766068906e228532f1bf8cca885531b08880b54c5c1ca98f51f30e699d9464d1f26004c830a2866a464482332088214a8c3b240e51f352891f25e883b20e783ba567966e5fb83221b090f547cd4a24a8966e47c92971ae9a2147cd1f25ff8a8a5e88e764a8966e676959e27b94a24a597ee2b290d66cf8e9643a90120ca870a32a851214597ca065a3e21779bcd4a5c32a2a293164c692954a8d1f25ff94a22a297a239d8aaa0c886c24a8959e88590f63e597ee42b8a962838aee89889266c652a35e899ca40e82865c685820dc52972a58a0e85b9f422bba2625ed97de23482165f28366201825a32aa475480e4569669ee947cce7638591f256791723ee97ed47cd7a20a4966e19a8dc25d8918e40497a21c186ba68894a145ccc220c3c0823bf42772878186064830e03ca2d209d829e878430f803830d428c1962a6832a6c583651feca161fe509b0f883da18b505f2d6a4a93bacc9e34f4ec73b19ef61189b753b1c3e611e9b752f5c39a7ba4b5f104a72e3004917088876d233c6f207a8eea2998a6e23389d20e5489f2a28dc28b3468f39ca2e292e426f0a7826e6714607107a6be3409fb10e0c69298041db194a245020c1da3088ef6020838228483b641741db75b83820769d665169d6e3088ef6020838207683b6738868e8bc89d254c952653e94a62f59b1e2a3895645d8d12181468f09e83b628485a2953827e971829e480920621b41df3b08a71076c1de0e081da0208c223bd83b675b9d660a4a2f215f8ec622796ca370868d227c27a15f83b67388a1224385a2953827e033a5c60a780da2278b5e24592c24b1886d2d7c4aa4ac886d245c9fe2fb8b5e21b89164a84b5f4a98917328903d227d29a4a5886d1a3d6c2599969e1af86522fb9889077d09a0ed9ce222789163088abe1db88260e081da02088d23bd8a122a59d6e8bc827a2b49d66350865245c843a953827e03384a212d868e27489d63318caa3449f4e7e89d8a825a09e0778b5e01a87d298b9d2a29b90a145cc3820208c223bd85a1426cabe1db8382759945d417e54e1684f330ca9a5d227c3b63088ef60208382209889d3b1c3b62f5489f7388bd62554383076808215f83b673888d23088ef6284820a089a72268e89261fd83820a182aa3b180b63cc8d421948de62274d43598967659b8dc2350489f02d905e5aa889e5be505f02d89ea2a1905e5ac8c9ea36505f27a91f13ccd69e5ae96c259989fe2fb87662a8a3313b1dd6e28483b63088ef62a59ce2234808207682269c89a3a249820a1fd83820aa821a15f8ec663696c663997ce1b28a8a3cc870240be30e3aa4ec73b18f33191a0113b1c2aa09e857e0d983163b18f3264098ba5c0980a20189e61cd87662a186ca1c08ffe40090060ba90568dea1122118d1e1e94f3315f8ece5b697e21b28c266c74ecf2a38ecb2a8880697c91766c74ec763e99225bd86c22018a8e68fa2410e0c27a0c041db020857e0ed9ce22348c223bd8a1275b8abe076820a089a72268e89260e087f70a8a63d0e0c27a0bf830219182aa0e0986e61e983e6149692163ca8e6c78806a38438302d858e0e096825a5965e27f8bee32787f5076c1da09ea2f20208c223bd83b675b85a21a3a57203384a22b48ec60f88b262d0932e4d593664bd8cbe2fb8ca281ea09617d9fb93b1c3b60208c223bd85a203380da284a54e0a789d209ea5c609fa57275981da15f9ce22af8ec62558d1207780464a4876e4ce4ec70ed9ce2243886e4da935a4cc93422798ca266941db09ea2f20ed8a960208c223bd8a1275b9ce22ad935e4d881da168a54e09f860a0a7a5d639f85b9076d35e2f597a661e983e2a389560769692168873e344a54e45d89d21814bd795c85a12b4cc5213284ce0bf458f605876e59f43872a389e61cd89724269096417918245c438360e81e71db968d076cab60caa4060a883860768eca3b08382079a3fe25a8276011836601d830115dc29250f44ab4ad82924f940830208c223bd8a120ed8a9675b8ab609e84aa0d9a76a0ca85762b4858e1a3a57209fa5c6a2aa15216291fd2b4c27a0eda63616285825de8292))) (q (q (ReplayFast.packedGroup 6 0x1d0901a2f38f12868824616fa715183c076083815a8f08542183a17e06744b31429bce01d8baa2f88732191845e104a1a2734815a8f080baa19819e286835e3f0890a07b449301582561429bce097c06e3ec400f095850a015800e016806e3ed825e14284b61f6425f14284fe2da400f09584fe015800e2c18baa0979da6775849212585e278a9ad20f99e45097c00e2ea8b0601587fe09784b21239dde17883e677d425f015800e2ea8ba234d400f095850a13f80562da825e003843a2d982561428f221238b726f49cd6302808605681f6440819e4078b5d3c8c056097800e7348dcb14c9d9d097c43a104871a095850a13f83ce015814e8688dca43f910e3d38f221ff80a203b8f120978faa1238fb76f38fb30d79d3d3eadbd20d79d413c8c43a09584fe0159da677584969e29ad1372c43a2d98c0a3018d1e3729da677584921789e2a3869e45372cb7234ddd9e14d9dc52dcc4b21239dde38685e277d47ff1ff9aca1239ac51ffc4a212d9d9d104cb663ef9b163f2400f10e87d22d9825614284fe01587da2da84b613187fe6f39b1a20987420d7901a409a1ea74f8bce3de910e104a1ba302800e19782652dadda66f685e20d78ad3791896e75247ff12d9bce7348076083a5151f6dac66a285e20d79af625b9abd1f4cbaa1e7805a2d9a5922728ca69cc43e73868b66016848a0f9874232a8ca6372914630343e7409a1ea3c8910e3728ca2303425709583e678242571f487860159da22e68c8e10e87da78182566b399765f584967849dfe7748b5634d8baa30190fe17885c62f38f8e7879e0236987fd095c7da781805676882561789e1d1f6c0561749da1095c0567688c8e10e87d21e18256774848e1269dfe7848d363868c0e17791024439d463dd8f4e01482d26ce42570159da2323843a1f4878602987da75180520b480ee3cf8256271c24682e47db01585de76847d30159da20f9a1c278243e70159da217785e2751896e78742571719e01015cc9666d85122da850614699ba77f9bd60159ace01d820e0f984c616887e6095813604fa3c202780c603082f20be89da7749a4a01a84d267b844a2ea89c610444d335784d1095c07677f820e13187e61688d1a66e99b61e187da067834a0d79246095860e7749cda1f49e129a387c51f9c0be0bb812d183c53a9a4425713180760f680c227082ee0be85fe183861e095a3fe01147db1e19dfe131820e1688d1a66e99b6009815a9aa9cda0bb82f20be87c667b87d2774867a17f47c735787c603489da10184d313485791f4c44a2ea80ae9cd43e7141851a6f583e601a99a10f9c5061469bd666883e66c685060159ace1469bd61449dfe2da8c9609687e63ea8fae3ec8fb62f38f7a87a90c21f499ee11d87da1e197b61e185060159ace2da8c963298d321d09e0e1f3a5111f6c20e01d87da1289dd22ea8ad204c809e1044ad31289dd22ea80760b180fe2b4815a9d39cd92b4e5de0999e02090800e0f880469048b4617b85b91f6c20e01d813602780c29cf9dd11f4cb6a141851277f851a6f580566b383e66c687e63eca1ea083807632584ce2dc87da04da3c297380c27368a1e7748ad211087d23579e191f6c5060159ace2da83e632587861f687e29c19e0e20d87412dcc07604fa6aa1e187da067a7062d7c8261d047e708380760fba0ae10e84767749e1265c80c227082aa04d87e60c144a702b8b5d015c3e66759b1a11c8c962dca70601585061469bd61449dfe2da9ab63ea8fae3ec8f7a87a8f4e0f19e0e6dd874241787867848d8e668896e7878b7a1739e02091a0ba77484a68a45b7711c80560d79a4a0b48266003873603b59d732583e62dca70617685d6675896e69257b73018baa2e89dd214d9e192dcc5061469bd61448c966dd97b60d79a4a0b49e062dc85da7874b731448506325851a6f59b765ed835e69282d27818b723258512141851a6f59b760d79a4a2db8fb64308fae3c88faa3e397b60b49e0677f82469a185ee6dfa77a3289e227379e121328d8a3939779737c08a30387861e887522189e0d6dfcc9614485061469bd66dd835e6928b6e3ea8bce77f97b60b49e060b18e161a784ca12799ee2729dd16ddc35e6dd57b7141851a6f599a2141851a6f58b6a325808a01597b60fb5b7711e84721119e120349e055edcfae3ec8f7a3d39b3a1e1852a1d499ee21897b56cec0ee00382656c6ddae1419e056c5d01e43087423298c05675de1e1419ed566dd9b614199d5692e70e75159ef78485067b059bf2dfa845668c35e75157d701f99a15edc7a278357572f389c94e9e50a5f593a657d864e0e783f263a9756635a43e63898ee2a286be40ba4ad5d5d3a657d9dee63b53a70e7832a0fc98ea4ea93a62879b165d58fc25ed98d55d5c3f263a8a964ea93a65d5827609e8365624c3be02d52ff0eb98890fcc3f263b512b96691290fccdc20fc98d683f8cce43543f30fc95f60ed82925b38a1209e97563f043f3385866a2818dc22a299ee5b39762) (ReplayFast.packedGroup 6 0x12d848e6b8806e7784167004825614284fe015809632385de178843a17181666f69e2a7919d4a789849e78d849678e84c21269ad277582d201489c60298f3e03b878645444970918da62d8843a34c8e1a0d39ad21259dd62ea84b317d8c020f4a1aa440434f386834d127c096218a569059cb9a1718c8e10e85e2177850a5f584ba1238166131849e6a29be26fa9bf26ed9bde12c9bd1131deb279c9e567ae9b067579de612cc5f638682d20918fe5127c862a114167323848e12e8b9a5f585c610e85de0599d627969aea79d9dea0b4805227180a60f9cf3e0384167323848e2e697d6171843a17885de34c81661ff8b727509dda777834f1e88c0e0b48052097c2464408f76099416734c8b5610e8baa01b9ada6bd9ad638680d3097a58901bc4ca9684013003825614284fe01585d201b8b5666a9da66f39db6022834e0349dba21883620d2801212c843a1279d9e2ea89ca3f290c21d487863018c0a3468d1e3859dce77188ae3bf401376e9ac61f38011034c34e02299ae66a80d26b184c61f9816676780c227081360be87be276861e17f4167131860e73485a202287e634c88d266b99aa2d58be23198c960f98f7243f84d21e1813e9d181360be819e03188b60d8834a738885e0598d9641e8e3e3c044d302b8baa134841a3f28ffa9e3816677144d32ea8bfe38584c60f385ee1a782c60bc85da16f9d3e7729daa3699dce3599dc6224a10a44890f2002a5dd0f9dcd202b8baa2f390be10683e69e39dc50f9cd0214f9db20e486da1b586be5a640d334c8b561e880d273483e614c9d9e134854277144d32e88c06132d75643f43e71188dc9034c0da068814e02880d10d3cb5608381f60869ac67349dba05380a234c80d30349dc6224a10a0d381a9034dac673487a2034853676741673599dcd034cbaa1188c069cba1a101bcc6601b85d27699bce76f9db61328b7e0f99dba17580d2029816607d9cd205384d21249dc62ef8c46393a729124cd2212444d33468d5e77184932ed889206a8ce20d3cffa3db416705985a1027c08a877a4c9003c25614284fe015800e0d3809e174805a2d99da66f39dbe13283e676e88361e683c6408908605985a207d9cd235d9dc614f9db21a885be76a43e73638c69027c34e09580560f99b1a0278491133c0a20168b661e68e0a0f1449374f82d213f9da6016871a12485ce76a824685c84131049cd214c9d9e116a0b9124c732841409f01583e6095850a02744130f3814e0288f110f9c00e095850a1049bea0d785e20f99ec9104c25614284fe17787421778a5217884ba2b4434f003825614284fe0d384126b49a8a6549ae9104d9761789eca17783e725b9d610d3c0566b180560039dbe09584fe769850a6f384ce08385a2003805676f825613f9da6059cd8a773406f17499aa66b9da66f39ac676f84c601d820e1f9a68e168860e01b813e04d80c213488b501bc5d61f1400f095850a13f805600387861e78796059806e004c5d266a99ae7699bce6b19dba00484c601d85a204fa74604da3c21f98d6a0be819e03080c62f5857a22d885a219834a1854167177809f0d79bcd01bc00e1e78786095850a13f805601b9d3e6af9d526ed9d4a12d807ea29820e04f813697385c675aa5ae03082a62879d4e3869d4218e845e17d971d01bc00e1e5879e1e187321c6825614284fe015806e0599da66f39b1a004809e76a85ce841409f6b180760f382460d3a5de0b1813e04c843a1ff809e02e8baa734a1a20538f290d3c2466b180760f38f723de825e04da3c20279cd20538f25097cbce10e87fe2ea85f686e416701b800e1e787861c6825614284fe0f385e2171896e7919af67989bf212d807e08381368f0824604f809e73982c6053a3b29774013083821a6b9400f09584fe015800e76985e21778ad1003c00e0958c660f381661f480860d3840217785c61748b16004860e09784061248baa02b83e675a9e627a0806e17d845e10484190f9cb661c6896e7539d523698e1a0f9440708380c2270843604d82aa8b243e72ea845e9264013059800e1f485d217185de0d380126b683e66bd4013059800e1f485de0d380121018491004c00e05987d20d385de17185d20049d6a0f99d51004c00e05987d20d385de174853209780a2095814e14d852e01685c62d9871a0f387da7989e827b782461228d1e2e880111f6c16617485c617783e679347d3095816614285de1d0c5e26ed896e6fc43e725b9abe7538da60f94493750896e77d425f739896e7324167003825614280566f38166767825e14c9cd214d9dc6124883676e821a12cc5a23649dcd124cb661d08ba23478c66406a1ea42f910e337a10a2ff9dce3a888923858efe3649db9059c0560599ac6101c4621f441671248baa01582561429bce0038be208384b276b820e1839cd216880761f9840666b99aa2d983620d2835e7ba9d3e1f6882620d819e76e81669d18d6a1f787c215e89da185c6163b486f51f6c0ae05384061c683ce)) (q (ReplayFast.packedGroup 6 0x48ea8be4d0486721993b9222cdfe1f5486721687da48e934222288a645d9182463a1b2431901269b88664c293b637f8a0e1f192a61b48705229ca8a1eea23637093b62168a0e32893b23be90e647a488b1f6923a4d0885a19a93b6283864e4c28dfe1f192a619892de0fa93b22a2886366297fe0c8917694d8d2688d485b1f6923a4d091b21c58b3e2d193ae27e885a4ef93ba2a0950639c90d243590da43aa1b26cf90c68de901269b930a21892a621993b637f87c63a18a161b18cf64dda2a23ab87061c2a2363718dbe2658dee1988c5e34990ba95b91022a68c024e3997e8c9486719a8de238a486321693be4ee87da48e93ae27e8e12541485b4eb87da48e934221692a64ee9dee4c2a22647a485b1f6923a4d083221b090f64ee47db1f6930a21892a6216a42e4ef47db1f6a2f24eb486321687da4eb8a122ab83aa0a8a3fe218930a37f9719218c85a1f693ae0ea8a120a88aae17b99daa2d485f38a8dc23339155216c7da02093ad1f6d3ba1f693b64d08dc266792a60e6a4061ae885a87f93bd216d34266792a63cc930a39d8de619491591f6d342258872a28787da4ef9a2622c82a24c292a61ffc6ca1f9c32290347db4ee93421f6930a1f7c21e65247db27893421b3a6d11f5caae283a3fd1f4cdfe1f1caba0aea3fd1efca5e29589d91e5c9f28e4410f043823d1dac76a14385027f3476b71884f6710474310785a119cdc0670f8506724461f3398b0233a44933178491185cc7288b42cb27b8c9e2a3880623788262a8888a34687661cda47617f8b96211a4663348cd6414905a4158be22fd8d2e0baa37a42590d62b088a21ea897206882ca0b48dba4298dda18594be25498625cd85921a4a021185c61661f9746283a4e5185cc9e2378826346860e5cf94c61648cc69f1460f2838ef239545ff1d9873646545f31d9876a3cb45437179c0613d9c3d14fe5b2021836514dc7661cd880638ca33e228452b541898a91344d32a8820f23587662a1873640c90a6267905640d907608344cb3359ee1131c4f215c44c31199f9912ec8ea33588a512cc1ea25544a7110a025127c73681543eb37f86860fa44970ee80b5123c28e3799a76907880d11bc6f268844133bd8cfd015e54e01544073bba80d073c1ce98f43eb2838efa3ac43632378c9e39ca236335834f8a19175099c2a22f5425f9bd9171095c9ea3708bb9094c54214f838d090e2e23ab420f38c80da1ed41f70eba43d07bc2ba37fa4d5059c6eea10415f021a4960bf40ef0f683d6136403b00b803a07ba629039cdfa3058e65034c73680740c300c80420b0a3fd027df9e11b9f89024c0ca0e54087024875101bc3be90f40570a8839a7ba832a5e8830100dc0da847402b0ef83e9004cb763538cbd003e86a3a18db217a400b0158256142806e6f3800e76d80126c684fe769808676e800a08381f66b19cd2028835e0659d3e0b4805200a80e2039848a1e19dbe2dfa52d00ac35e74f80520b48f423d48f76430a5de76a85ce77299be76f8d3238687a21228c0d002c056095850a01b9bce0039db60049b1a13f9da600299ae66a83620d2809e00a9dbe385808a66f9dce246913614a402b3858e1a7728b9236a8dd5002c06e015825613f9da61429bce0049b1a0039db60219dba02299ae66a800a76a802a76f8b5634c83620d2835e0279d3e17a8daa0309dc62e880361e882d2014825e2ff40c366b99aa8558e863af9dcd00ddac62e88036734860e10e80d100dcba26b180361ff9d9e9e380c244881363f387862ff40372ea845e129402b0158256004806e6c6800e76d84fe769850a6f3800a76a835e17a802a9c29ac500add3e091850a6f3808a13f9da603682d201482fe9778f7210492664968ca23918e3649490fa14a400b0219dba022872666b99aa0f885ca74f800a76f8b7e0d8834a9c2809e6b182fe36c82d233e9dc63489dce36285a25878c3e14a400b0219dba34c85ce7728b621729d3e0f8808a1c999ae66a8c660f383620d2809e2998db200a80ee00290fe0b182d22f39ac62709d9e2eaa1a2734815a02ea866067804604c825244d87d61ef9dce41e85963c1402b66b99aa10e848a1179ac676780c210189c204d842e28685ba09485fd002cd322d89d3e03b910244290ca3dd8fea19c85ee16e802a00d82420678266209800a0148cae36f90ba2e78baa1ff843676740ef3038c021e88b9e2ea9ac61ff8406767408702299ae66a821a218a41a0679dbe0d8835e00d815a0579d3e1d49cd21e187ce6b182d2014848a02880ee3d08f4a3dd8fea9779daaa128db2772a1f616e406f004800e095850a13f816678c9be679b85e27aa99527a88e1a01b9e9e086835e75685c679482460219eae36485a210e84b63f982d26b8408717c85f67a2852e778406f1429be60d784fe78c850a6f999527a88d3202185e27aa9e6e3868b62756806e10085c62c59e5236982460d39ae21019de22ea845e12c434f122834d01bc50a6f984fe78c99527a8843a) (ReplayFast.packedGroup 6 0xb0d36a2a88322201922a47682c23e58a0e94c936e3bc90e50b0ce769ab41ef030933a2838ad247640c307b82c249a80c20b0869a2ab994a4c940c30b0869a22c879607b80c2020a42e50140c317b8a0e2ab80c237da42e49e42c31a68a0e2ab88b21e5832207b87da27082c248880c237da25649e42c328382c248d8ad246d42c32018a8e0b09256a389b1d0b0d1b61b08322222828600880323be82c20fa894e48b921e04e88d65fba0aa11f9b85270c69a1f689c22ab994a30880823be91924ca8a8a0d891ce9c89305270c69a2ab994a22c87960c887da2cf8b322888c220208efa1bd8d1628da2562704a372588aae2a5808267a8c223be86c22cf8b223288cbe82c834a335a28e4ea4a2339d83222a888069ab8f9628849c33bc8efa4fd498b2a18b551f7da1a47d469b1a681ee49288b21e587de4c4829a0c886c282a864a4b992a247d48df39e8e7650148b31a681ee47c924a218ca0e2ae89622a5832a77c8ef267a47c73a18a9695b47971f6869a4ab81ee48687964ad803200f80220108aae65292861af8b3e2cc99a602088d24b38d161bd8cd67a447973be8c211a6c7da1e587c61a688624b148671b188a5218c7da1e587c61a688625019a260a1a6326cb48631b087da1e587c61a68e4223a87171c593ed1a6ce762a0869a21986c20c88fd2218829a1f79329219c69a008804200f803221992ce434a1b28d787de4a1469b68982861ca896228788b237d8a8239d8aa2008804200f803221892861af886643490d643a8fee0ba9b3e4048e9633d870a1c18dba191864a94992823bb869a4ad929a34989e21d99a464298a3617e86ad219ca829598ace4a688d265e91b9218ca8239d86c20c89b2e5fb8f963fc9b3e1f4e45a1ac47c71e581ee1f6921a0c887c639d8a82663927a37d87d243488628678a2248848631ba9e651f1c1ee49a479707b87da1f1879649a8a821e58df61f490d66cf972a24292551f4e5669ce922e23488ea65792551f1c1ee1f68b3e2d187c639d8a823a191f249e86c60caa56e2a6923627888da201a82e9a6a666434922226586e60ba8b151f1caba07b8b3e2d1940649a8e8665293268d791a688887c629da56d1f1c7da95993862b388d223a871665e95291e5c2a268947171f688e2234995e4e142c3250995d07bc7c61f6886607b87d21b18e7639682c237f8862262864619887160c88ff6662a53643d85a645d8cd64b9841e18e93c626c8c362378e611c5c98a198864639d8e5a0b086c6385871646b92ae4a089fa541a2a20ce90d243690ea2668dee37a8dba86ca37a896901287c8eae229870a4a68cda4ad857e1e5841e30d9895262c6c639da3121c19b7a4ab900e262a135218c96221987c62ab87da2a599ea0c58a0e07b87d239d8aa221888062a383622d592b63be89c12d5c6c642b9991218c8661f181ee21887d10b0c022010803e00c82c24a18dda8c248632a28b564a7a31221886624e583ea4b64b572838ad22d58b5f2838efa89c4b572a291ba21891fd2b4c3ba89847d339d92ce1b0a2160c8a31243d8f9619386624f79b3e4ca92f20fa8a8a4fd8e966c78c964ea99fa48441ef2d187c62cf88663a187da95b8a762a58a9a07b93de4ea9dee4ca87d22858ad24e29932874a4720b48b1107bc7c62d18b3e2198e8695b8a9639d81ee39693120d6a5092c0c94a65741ef1b18b462cf8e8695b89ee2a6950677b90d66cf81ee1cf930507bd0ea404870619890ea404870619186e607b9a2246f48671f687c62cf8b462198b0239e86c64b18e860caa56e29d8a962a689ee4f593a283f88da20190d29a6a6660ba932626586e62c5c8a20aea4e91e5c76623887960b987aa2d686629274b070a3a5e68d74b031f194052b4c6ba68892111a1c68607b48a739e8cd63ab4867885a19e434886683f93d5219c7da1f194068858fa646a86c239e8eae3358a0e4fb8efa21947c72298e761f18a570a286c288583225fb87d73e58ff26cf86b22a2a4591f1c7c622987d64ab8ef228389c343991b91f5cdf60b089fa2a095064359b3e33d8dba19f87d68c68eee3aa92b51f5cdf60b087262a089fa54190d66cf8cf619f90da8968ab600880328ff8a164a697324a0a72619880de6d5896e0b542c30b18022010803e00c82c21f589c24a19dee4ab49c31b083228c490f61939311229c7c64b1828a6cba19e434a0fe4f58a0e3bc8867439920d1f1c8a61f19326889920d1f1cb3e2c8891a32f88a62198df61bc9a2224687c6462a22227b950647d47c72a28e763a58eaa683919225487c6257ca16257499f47f9b1e47949531c9872e2a68871246cdf624248a719388662299dee2a28df691f90026cf8eaa4f1890b3bba20d229c6be193886687493d5219ca0e3bc9df1216c66242d47db1f688664ef885a22993b63bc8aae2838df61f582864d09df24a980c26cb8f964ee9b3e19fa32a237cdba5d848a721993be21687da48e934219a88a64a983a24ee8f324c288af379885d229c7da)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba8b20b289fe2fb84960cf866aa2492110cfc7da46d8bee0ed9ec633592110b2cabe1db938a4dc9a524698e3a94c922e9c891dd04bc02a01b812e020922e4e08a064e1a8be37097624a691820e88f32431a8ea4c0412f01b804200a87da1d9812e0ee82ca12a88e60cf99fa12380b62fb92c690e929d123caa24fe92be4e68e762a3a5e26c7433f2a587261cb8b3e2c88cba33099f10b2ca9695b81ca0b2412f1f68766020806e2a8812e0e8a50a1bca4b20a191b648191fe4738bee20a42cb0e89eea0e389b23b09df104bc08201b833d010c02a01b87da04b848e01082ca020833f46d9206a2f91b90b2cef60b240432a5806e2cf8b463a1a56e0cf92061e58a962d18b3e3a1a56e2af8022010803e00c84c64e8876e96544c72a58b462cf8e8695b87c6131929d1f1cabe1db82920ed92350cfca962d18b3e3a1a56e2588aae67a87261cb893621d99a60cf87c6497829248647c74818797a2f92c607b92cd123e8f22ab8aa2258848e2018a960ee99ea23783160ca87964ff898a4af479702d92c6131e53e4b3448f2ab89622a59a1a0ee99ea4e680b60ca929d083da1a48d41ef1b1889d077d10688d412f04b937a01b9382755938504bc12e07787da27ca82e43482ea68a81a28678a7e201802a01b81ee083848e4c786be131a5564af44c71fd925e77b93f9123c48e4af82ba98f448f68f93f9083c9f2a0b90d20ba9a2a06890da89690c64359b3e29f8aa2083a63e1fd82ba3a789f249a848e4c9420f13180b608344c7245820f6b092c507bc12e077a35a48341df1f6812e01b81ee47987da01b802a04b81ee0838b3e00f84f21f688e227c806e16b90ea4048796077857e131870aa0386be47341df07787da23889f216b90d66cf90d20ba8d022a6857206898c628c8a264838e9632583568a347971ae86ea1c1920619491cd131cd9235f8951077c7da23889f216b90d66cf90d20ba800a13181de06898c628c8a263a5920d077cd022ad8a9a1cb89621e589528a38d9207747973408ab62a687261cb896235e8d7e21d81df15c834a07744c70029ebe7889eda360886a79284fa6fd420f2cf803e13c8a9a1c9872e2588f0208799ea0d2834222088766fd9e2236084fa79241ef2389a1a4e88e762a09e424359b3e3a48dc24e6412f04b87de4e4412f01b87da47d8b322c881ee31392e64f38bfa23589fe1d9812e41ca37a8c9412f4f38bfa23588061d988a2068876e4ab839e98f9ece7ac8d9204b41ef16793ce1db92ae0e7931604bd3ce27f8aa20a182ba4c48de6083412704b87ed00ad1da049806e07b934e131802a4a484964d8402b4b593621f683ae00a8ef64d699f66228bf24cc92fa27f8766239873a45890428cd87a6037922a9c8993500ac3ae4b593621c980222cc8b2200c802a994a6b248a9332313813a64d8bfa0379b69131c06e4d881ee4d3936e1318b3e2d187c5131cde24a498928c2922907bc06e4d887da07b88261fa8796131482723a88da222479729f933a0ca8795131d3624db8de239e89f62cf803e9998ac61ae90d286c81ca3a98cd2335935a16684c507bc06e4d889f604992d61f688624d688ea22c81ee2b190da4319f7e209486321888b34a4931a4d8486334688b24cc9a1e48a93626d0a2264ce92fa236886122cd2d64d888e24da9e4243690c61ce882788992f9049c06e4d891da049922a60592920e9903900ae7224ce83be00aa6b6234894e4cc936a8d19359049d1da01b87da1c981264d68eb64cc88b24d3888a25393621c98b462c88826235936a64d8dd6370a0c522cd35a6d0933a1c98eb64cca35a4da488b6d09339049c06e4d8888a4be865e0a38de60498a0647687da2a888b280b933122ccd1a01b93621f699f64d388ea07b8dad222d1da01b9362884929202d929208883ba4d3412734691da01b93621f687262f88bee4cc99f6049934e9b687f223a89324ce8a7a20189864db886244492f9218e73a43690c68eb93691fad31a4a4476b3a49b3e8e6432f1c9872a28289421fa42cb9c09df107bca824da40c31bb85aa0aea66901bc32e03091da4db99d201b80c24d3933a29f87da201876a4cc88e207b922a2a8936a39d82ca4a48322902a6ae43542cb1da8df624280c24da933a1f6933207b922a0b293591dac1ee030922a01b934e27e87da2c0935a23aa34a4da47171c9872e2a699b10cbc1ee01b80c239e934e48a91da27e87164a4a2124be8df21b692924d38ea21f6802200c832e1e5933a29fa6e24d68b0265f87691e5caba2588a9a67a471707b80c248a806e1c5934d1daca7e99947171b7832227e90f68e5a19e3e990d246a87da229871616b469b1da9f2e7c484fa70241ef07b80c247641ef01b80c21f6936a07b99d24ce41ef4d383b22788e762738322676929101bc0c21f68b3e2cc8b222ab81ee65291da9c8806e4ce935a32e936a3278082218936e34592921bd86de335a0b107bc0c207b88624a442c30eba26107bc0c21f682c207b45ff33585fd) (ReplayFast.packedGroup 6 0x3558d6e36183d215b898a2f28b8265d849a08c8c8e100a2f6005804a02384361848622270814e14584fa7f4a0026cc883a11f9471053c9ce11f83e60b4814e13f9b9e71284ce711414f7139ca66eb9c7e0f3814e1c680a209195cd0f9c98a2889bc50f4c54e15583d226299760f985f6273841628885de6f14a2313f85de6ee49cf6a584fe6a94417114841517ddc2213f9c31105c05226280a610584fe714824e3f18f4e03882d217497bd105c0a6014898a72f824e3f18f4e03882d217499690f9c3d2262997614584fa8009b327e1a00a01380a609384521778fc675e8f4e96980e21e682d27f489c212f8c8d0f4c3d271b9f9611d9f3a65d85de6d19d86029805271b84767ce85c617483e680543d30f484761429f0a7e099761779b2a75d805202985c61749fc60f9c99e17d824611682d294883e50f4dc7270e9c261418bb670099761779a9a6ef85c617885d27169c7626785f60918da6116841686b83d1270d7be65a84fa7fb499f5efa029262c98a143851613e9f19262c98670584f6713498713f85126ff43f30fc9845258c6661949635254c9e68b149432a69e950fcc3f263a490b1cd9829237dd7e6cd82d27fc449302b8491233c3c61e690224218d75124c14a124454315088ce7ca84fa7c348cf14385027f248b32a5a66d228cdc231d488b1a5a27d1adc8f21ad486b013a7850f1cb660f1460f37d860d004cc6e004486367f802920ad96600a482765b80291fdda0200a46b727a86b51fbc39e9ba43bf0efa4611fad46e50a44a72a1a475120c3222a0916511dc51a1409fdd117c51293f44577cc8516703444b1139f4e1459c05027c09e1128456113845e7cd409f120809e11984767e444837bc9eee1209ef9112c43e11284a5006c3de9b1801a1d7803207882b5103cc7a103401b0f7801a00f816e0ad47df2c6801a13c47db6bf87da3498d2e7b047db78f8d1e78e47275bb8dc25ba47175a58dc25a445af34488cd132c6f234481ea56788ce3ae8bc10b0cb3e2c882c1123cdc23884487370a3a638a42c332f99f9049cffe93840cf0029e3d01bca0e0b040432fda33500dc7261cb893a2a4887500ac4860338126123804200a806e1f68b3e2cc85ae00d87164ab91f6889839e34593de3c284c91c5d9f68a291b900dc7261ca876e1c58a0a67d91e644d892e0ed87ee00d91b5121c0ce049848e010802a01b84861db871667da8ca473471747d87164e444870338126010806e121931267d91cd121c06e00a804204980ce16b84864ab99f646e448712190026cf87de47d83a244d899e48347df67d87164e49b1e4f545af47f99f64f144871afa4e1033c126123804200a806e1f689f612180ce1f787f628687ea16b90d246ea19e95691cd1fdc7de27d87f616b40cf121848e27d802a049804201b87da1c580ce1fda542a0b88ea4e547f74359b3e29e8e9e49a932619a87c71afa1d1033c1220ec80ce68744871f184851f7c8ea47f4487121920d1f1c486123931a1f1839e4b147c71f6802a010848e1c587f64c684861f1a2264b147c794292cd1c5c1961c54487755848d049c7da00a804212387c60498486755920d121da1a12187f61f7a2264c6929e27d8a7ea0b90d66cf8e9e4b147df68689f61f783f2a0b90d2867a21688492cd1fdc9f61b18de269ea2a223693a11f7c20e49e88da69e41271f1848e01087de049924a1fd9a1a4e488264f7a2261db92ad209cde28c2a2124ab47f701087de04991f51f7c7f601047c7123804200a87c61f787f79bd848647d47eb2ae82a290186f2a2d47df049931267393d6379972e40190c638a412768e81251f1c48e00a87da27d87961f185ae4359b3e4c98a823a747c723691ce68693051e5ce6a5cb44c7888a0fd0cbcdc21da41271c980221ca8032282832e250812504bc3a60a8812d12ac3a60a8a14d123c06e00a848e4f387da01084aa497a0fe434a19e88592be86c84c64ff8e7a851931e1b99a2248144c701b802a12393ce1f6804212a925e83f90d2867a2164af93fa77b931e889920512aca1a12a93e6121920512ad3ce1cb89621ca88ea9ce90d2435a1b26cf88664ff99824c787fe4af832a0a8a4064fe8ed26c78a9a4e6448f01b804268e92050cfce7a1b18cd6090412f1bca6b9010c12e01b80421f6833e12393ce4e08a7a4fe88ea8769e41123cb462c8812e01b80423c38dd6a2c848e43399624f5448f2d18b2204b87da01b802a0108f0e0cf8dd6a2c872623a848e4e18bee9cea0ce83a90da25b9d9609e926a19aa67d123c7da01b804204b833e23a89ea8d2433f4df93e64f193ee2388e1e9ce42cb0a3882904bcaae2588a9604b82ca0ca99e90b2c12e2af804200a806e0b292b64f993f6694876e469939638ea532495a72247f42cb04b802a01b87da0b293824ff92be21991a2469907638ea21e94c939a497a72248142cb2cf80422cc812e345806ea2c87da0b2929a4b388e62fb8cd6946a0de4a7893a46e42cb00a8b3e0108b3204b8d16)) (q (ReplayFast.packedGroup 6 0x7d49f4611f844e6c499727c144731199f527d1847e6c4446711c9b5e1199b4d11cc472981461307ca629180ca8625444e31ca84e200a45f7341802a2e345ef2a8a8e5138c92a23042b796682b512fc4be138450f23c8736213445f17b845e770850e6fb45ef76994da6f644372628435170c9c226744f713d9f4510dc43614ac52a146a6fd14adc021419c39138c4e27cb451339e83221b7a6ce94c44f77f9850271e44e380f85067f344cf0c892ee95644bf12f9f5a13d9ff512fc4fe9b5449b20184a5124c57e7de85121439cc1121ca962bd41b70e7832a07081b68c0836511dcaee2bd8a0e3bf4457a5c9a6d114c80222f444b1b3a69910dc98a7ce9fde1409c6d106ca8a39c866a0f9cde212143df1c28ffe40383d386ca22214a43cf16094810f1c6c21af96710e9e10ea1e42f70bd83a67c4850a70243a7146850671042f77279f5a1409ff50b7c2de86382f50bec672142851a7c342f7198864a56842f30c886c29a742ef0ae86e696742e77ef82e50b7c2de55ba18e56042df0b7970e197973d0b7c64e863971d093d0fa28585da39540a70029bee7858502770405302989ca1e88052189424b27a89e227b961108cce7e3a0a2069bc41af0f683de15a41ab8f7930d060c8f68ad9b1d053c3221e3414b8f79321051cdf62839a662de8e6503ac2a20ea8389038c2de33140b30ae81ca0e540af3278e026c740ab39e86c61c19b7a856900d025c7521f7874d023c6926c040672df85c1017c7ce925404f3f5a685012c9a2a0e40033618d6e3558d8a0f4808e0009c6e819a05a748814a224804a813804e0179f3a11d81762a6887d017d9763239b4610e849a02883ce7e5404f05287566d180a206a8f6622e804e7ce8c8e30ea1cd013c4761519f96111a755012cd8a3558d6e36183d20238002748a05a819889271b814a34686ba1cc883a8bd804a65d9f3a11d85467e5817602b88c606a98323d98f6e22e908a9d58902110a1d1012dc6e816883a748a06622482326d194ee1e69a3253440030238d8a3558d6e36183d2000a05e7479c6a142851a7f59f32151817665d85de0179f8e231804a08c9d8201380a68bda04a21094ee019843a12fa75610da021019c5d251c845a80840030238d8a3558d6e36183d20009ba2142851a7439cf2151997674082326ac804a746a2f6053845a1749d15012cb8201940030238d8a3558d1a0009c721469f3e2e099766d2804a8148067323809630e8759012c14a20f8b661e68f59000c0e20009c261519c3a1419c022e099761268c8e1009a9a719804a10540032248c5e2f886ba20f814a0008f663d88f6e03a90ca1dc908a3fe919a467890223f824e338861e8de8a9e2bf8b0a2c38bb22eb8cae2a08e7241390ae02a824a3c7806601387ad000c14a20f889206a81ae00080b202a8146060911d051c83e3178ce21878bae051824e42081833c58181093c90227c88fd051caaa42a904a3e991a693340eb3178f623db90ca3fe8ce21878afe2eba44e32b40e32248c5e02b8bb60f28ce244888ba408841a17b849210e80e22e0997632384026a69c6601283c5038d956656843a70084421119c5e6a68e4e1a782fa0bc82ee1768bc66ef9c76293896e719408f3628d5635b8d860f48be2346808e15183a6051851203884566e59c1a6fe8c5e22480ae2ed81760f28ce22318582114844a44894ba6a38e4e22e8236614841a0bd84e256d40e33618d5665d80ea0179cb670b8452029824e1778fc66f08f4e01480e20b485d272240eb65d8d560f99b9a6a19bb21778452029824e6e48fbe3f180524078f4e0f180ea6e9878687043e73628d8665d823235583e670d9aaa17784526f285f630e84be72582d2133a1c272a45f73558c8e8bd9caa20d94710f9d9762e08c5e0f9843a323840201285f6114844e1749a9d17dda9270a841720d88cd0f9c8923628d8665d82323558d1a0f29a9205d88c651d8c3a535879a8709c290f2cbb69d59116338414772c9cbe70c9bae22480ae2ed83ca65d9aa6051824d0f2cbb602b9c1610fa756051cfc63f28f6a3fe81aa338814631684f10e9c08e1518d8a3558d6e36183d2346850e14583ca7bf9cfe7d99f7202b8bb6052889205d81aa2318f663db88ba3fea756106861e10e858211285ee3a894ba393869e1bd83a608d43cb17799762e085463618d6e35583ca100843a12f83e601385f60288416764a0e27eda0929d584370b4843517ddd2a7429cce74e82d2029824e10dc602038441701380a2105a09e7f09d9a0b485c6038a07e2718f3d105c0a2052889206a8f6622e8f46093886a75c82d27e843e70019b8e6c89aba05280ae22483cf0f3a7550f2cd8a361997608c854635b8d56025a2f60f280066e39b6e6ae883a22494ee05d88c50f2c3ca11f84521749fa10f2c09601283e674c9d92830a0e27ed814a02ba756171871a0f28fbe81d824622143e7053a0d27eb9d2e09380a605288920f3cfc63da81a9053c79a20e947230e94d1023cd8a) (ReplayFast.packedGroup 5 0x2069e950e4c6420e44987194885d1cbd23e517452b1c1a17638944831b084810d8ca8e0d8418b0628b45023cdd202344171cb8529016c05a105472f1458985154c54e154472b1ca872d02cc6e602c41473bc81451edc8d61ed484b2a188491c8c3b229645f31c885f1181c6ea18142572a2825509dc3b209d4b8f0368ec52e0c6de6644b7f0e690a12dec2925024b738598e212dac65219a95410f2c8920f24b670428571254c58225443130c484e12d5cb525e14b4724fa1a51fec8061fe4b3f192a2e92c8c5de029472f2c88b461cb4b3b58a864e602423308c8d09109c6c20dc42bf0af842618e47fb235a4a1048c12230ca57a1fe455b03b85f6156a61128ccd3a91a913228ca24d2ccc6eaa46909a2214b17396949d2c3c6c62c2e2ba2294aff198a83d2bdcdfe19f8e612b7c64e19897152b3cc7232f453727988d614d4a9f335908d29dc4fe88d4a6334189cd293caa296e449f057849d1fec12225287f921accca21a472f17d872e993802928acc3628a4a37160977528acd562f64a2337fa4a527cc6861e245b33fba26d10ac6e618d863e16c842a44a41b33d781b119cc64e19c49cf243a2bd272c6be8cb49c790b97f525ee68a25e49c3331858a9e6499f5588662595498f36e9b61254c58a5de49031cd96ad21ac58221a48ff1af94a5233c90e8f548c31afa1811bede4a1be9e99190c5be190439338386ee64f42b71bc83929b1802a0ad43931bc85ae07a89d60e448bf960882922edb52541413300b83da00783d684e84da1678131221cd1200aa20521ac64a1bf411f263811d1b2c6ca0a68371213ce8255c45ab16a8a6e69748433aa883b8c3a4e1108c42288e4043239804120dd1921f7c64e8dca65d1efc67e33c47af23488c51e6d006266a38d032d17688d40931bb82ba3838ab624b8092697988e0e48a6229b80ca16a8ada27640931bb82ba383892e2b98ade16a816629b80921ef478f074817615c477b23997651dce1d6466475727d8a8239d870240090064039b3e431a2223a58e2e34c8ac51a2c68a37fa5251d4c00a893474f10f809d1c6ccb22ce469f27589b21a48c3639846731b389fa1c18e5a28a90ed189ca960e88af5188c53a792461f851856b193a385138c6de229404328080de01043ab28483aa0a88301130cb422c98f5511fc23a01d82350bec2fa7fb86721409f4d119c1920488a1a1dea401113c72e138444317d856910fc44e1199972110a03610f9fa5110c442130444f))) (q (q (ReplayFast.packedGroup 3 0x5a043e75a483e6196d63a196965d0f9ce720f9969131ace7a17b919a1384c676c78c5b6629175313cdc25704c473288caa6324c3b21e887629a8acd305cc165888caa57a4c173288ca657c4c0f8ee88a1301cc063288ca66104c0761c8caa60e4c03608873660e4bff887a2a61384bdb51a80de52c4bd72808cd61d9a51d2f3cdc22fe87692f1d70a5bf96ce2e596b52f0d86e327983d2efc51672643930ae86ee38383912eecde61948e2d2edc58a5bf4bb33708a592ebc89657e4bab1698b512e7c58a54b4b9b8f994a92e4df7e85da32d2d1c8e6a424a5b194a17aa3a4643) (ReplayFast.packedGroup 2 0x66280c90a7cc466438ca6634416f2848aae9dca5ae0bf830622d829e05b41733288caa638416f2ab843605d875e05b817208d8ad629c8c8a00348732f19705018c17621c887e022875a2c680612c7cb1e8724caf3228e850cbcde239c832d294d87a02d969521ecc8e294887931eda2e)) (q (ReplayFast.packedGroup 1 0x88d4c8b3228cb21b1946132ccbda5514c8b1b08bda1b795c9311c6c65b34ad72b586de1b098752f1c6de1b098452b5d68e1b196fd0c1ca8e) (ReplayFast.packedGroup 0 0x18ccdc218c4cc36c7a65a885484f39f884d32cca8e)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,17693313171084),(2,44646509),(3,8954110554491028),(4,62773993),(6,13079693835908),(10,105667),(13,15489448092300),(14,8388060434480272),(16,11548249968366105),(18,17209454072986),(19,27915825210898),(20,3699930725886473),(21,2033040006077013634196),(22,3912966614556169),(23,28105083529),(24,8318658068975787),(25,31327623365),(27,17141402517137),(32,66962073),(33,27432946325),(35,17144227410089),(36,8987504870256287),(37,27432946347),(39,8175442374248489),(41,16240656597132),(42,8740416815672),(43,4405825791629872),(44,24603604113),(48,17626459618958),(50,28329502890076),(51,16241463476272),(52,3537308137304649776),(53,27025810055),(56,4331810448400815244),(57,9024342811586744),(58,15487425393817),(59,15967660888739),(62,34279887505),(67,3754079064902932613),(71,55455285791),(72,4494078499885492369),(73,55327359550),(75,34267280017),(76,4349646583745562264),(81,17556946928312),(82,17133067368502),(83,8602968145433),(87,7191382290677913),(89,17626474049183),(90,14177053777542),(91,83562552615181085799917073637644420),(92,8953350598490733),(96,8605126668365),(98,8495681051632267),(106,8776323730554934),(107,31993716899),(108,26742353305094),(109,3970004594206515852),(111,8459665037886001),(115,27824827537),(118,8743779861047),(119,26336638064732),(121,4329023103179987520),(123,17078481473),(125,17143555243665),(131,8492854410516504),(136,21640823327),(140,9024753373904034),(144,4476813812464688),(146,33344794713),(147,9024343485305033),(148,32124518559),(149,8606203277367),(151,33345082009),(153,41759374),(155,33462235795),(157,4492423663213421197),(159,22724817541),(167,16522792720992),(172,93843),(173,17545251864196),(175,8668024526164615),(176,16522927244945),(178,4264468483173913),(183,8738253811253817),(185,1587557907759901704),(187,3501243204868056196),(188,6678154342431),(189,8316591373621310),(190,8316179056760888),(193,8744179112479),(195,17694254547609),(196,19739565137439),(203,4477021457528920),(207,8742560891440),(211,6867962645929041485),(216,8744180424269),(221,38403325454),(224,17625670345385),(225,4406032486931017),(227,25543392910),(228,34273578143),(233,8812203233879211),(234,15483263068296),(239,4060076585948095113),(241,8738252460687935),(242,2021525393510518287),(243,8737288508965425),(244,15122493848470078),(247,4477018226064432),(249,1172828573449204140113950),(250,17143555255977),(252,17488086629452),(257,34290918071),(258,1885176131572788641304),(259,32945576107),(260,34288812751),(261,12117487982701),(262,8744182514201),(264,4602518591435525794),(265,4473216578582),(266,2272450800899027971204),(268,7188488942567488),(269,16241463478412),(271,4619896645981653033),(272,2236405538076844706978),(274,1173569424516829970999),(275,32397664910),(276,16383207115851),(277,4477021584654903),(279,16241461903500),(281,1922143406373879489165),(283,66928273),(284,9019867303841833),(285,8953353441747104),(287,7330465535302789),(288,8602970775583),(289,34418827424),(291,25855332241464),(292,17623904491569),(293,30237061663),(294,3805420367155732),(295,619935230400455706932449840),(297,3805420097933844),(298,13837352645265),(300,4330823221700796559),(302,8742565617166),(303,8316592180512830),(304,34556730019),(305,219745),(306,34279866010),(307,8392112100383),(308,832614856756552040485398),(311,8175511094512776),(312,26267915427359),(317,9019316742723632),(323,11688991350100492),(324,17058774553),(330,2183901955753537561),(333,5439192570888),(335,7754607528067226),(336,6486041952327736),(340,34290095759),(342,2236405927993172648105),(346,13480089611952153),(349,3284260905296364086),(355,8605121944095),(362,17626459619487),(363,34290114207),(364,1952609736168466842942490),(368,8316179863640120),(379,28672417110554),(380,539329260602073164825610),(381,16662522611874),(383,4477020377225801),(384,45664475721),(385,8988952268464297),(387,17556950864097),(388,8385997100620425),(389,4331810379952923802),(390,17626476960958),(391,2292125579200978969),(392,17617863646768),(393,34418827423),(396,26198929625144),(400,3970500135853561476),(406,3284542377171120670),(412,8740409732633),(416,16929599869593),(417,33468273311),(418,17625670315673),(419,4477021447289904),(422,6697148184860734),(423,17143962096279),(429,11548804288647688),(434,4474160561690),(446,9020279619617337),(453,17063667335198),(454,4367980190407951522),(455,8389986462291622),(456,1922161385590969673873),(457,8741138677940254),(458,32397673631),(459,26134645371422),(464,16517282746000),(465,32825953),(467,4618172473502418985),(468,14683586979755100),(469,591413968056697774174256),(472,14252483599943),(474,1155123526658521348184),(476,51438215772),(477,13036174873),(478,6633563740605292105),(482,32256368689),(483,8388132784922769),(485,16265806391),(486,11302372884099592),(491,16383071558737),(493,414275532480398515733928383044),(495,8989156282298018),(497,13036187703),(500,3510542301579443724826),(501,10106521114927642),(502,8390129538383985),(503,3100699845734932),(505,13035400735),(506,4330717387260207640),(507,3753832774570418830),(509,31734471363),(510,22962928652814),(511,13036187167),(519,16930540701334),(520,16451657373322),(521,34288797329),(522,34288804035),(525,2216891856079600235028),(526,51166609982),(528,8605125345854),(530,3850114947133618820169),(531,4602520039785583266),(534,22005416219161),(535,16808995896),(536,59082385),(537,26267915427393),(538,19731230256681),(540,2347212526486424189982),(542,8319551422156965),(545,17556010027170),(546,17625670303897),(551,17078481470),(552,23381431065161),(553,26267915427390),(554,4582848597644053016),(555,16808964151),(556,34418823840),(557,4439367835569164935),(558,4406445881997400),(559,2356308207065429193750),(560,3419218112704048),(563,8319003277499020),(567,4618171645102674969),(575,8738250581639743),(576,4474618578572970526),(578,13760558565952),(580,31998188177),(581,21640813087),(582,34290918047),(583,19662099984910),(592,7332464051689604),(593,8743643562561),(596,8742239532515889),(599,4494044900505263248),(600,3284542377171382814),(601,539329297475363698656260),(606,4477020783292436),(609,8606205903415),(610,16240656586801),(611,8628915336675895),(615,3031988542403539486),(624,4330645370314201665),(625,7893823370870815),(626,22005416226345),(627,16385488820934),(636,8777425928134705),(648,8773990094824601),(650,1215949155415756315368582),(652,591340036789777664613958),(653,4583550082565046833),(654,8742154559519),(659,14539541817629210),(660,8736740638783552),(661,8606326210073),(662,2183829662864010800),(664,16591647251142),(669,13378805568660011),(679,4476191179575828),(691,4331810036355540122),(692,30255717009),(693,17487000821823),(695,4041640379618193945),(698,34425127632),(701,17143959761079),(702,17625668504248),(703,42966733337),(704,17143548970641),(705,4474886715633177),(706,4476191179575870),(707,4476191179575873),(708,3419216906848264),(709,2069319032077549601305),(711,63824109),(712,16240655542924),(714,63036135),(716,8989227292389559),(718,4473984848106652217),(719,2290770210209306),(721,6633563740329251376),(723,17077404185),(725,1173419158373056356872232),(727,33483506381),(729,1125715986037995769242244),(730,3284190121133634078),(731,20081801185813),(732,910285580456043206893662238),(734,2887873357026722328),(735,7226149641728657),(736,55867900447),(739,4186670233060135433),(740,2183724109747744297),(742,8983649047345206),(743,8953342545396273),(745,22006489964569),(746,8668024523795507),(747,2069751658013747064847),(748,2256063178762382896),(749,4584112345315566110),(750,13237652943831607),(751,9019862457544753),(752,4476029115234835008),(753,17482147462687),(755,1155123526655295918633),(756,4476022789139365919),(757,2292128880022285849),(758,7048438634000905),(767,4476191179575839),(768,8458294947514944),(769,32265787968),(771,26198929611337),(773,16520094734872),(774,4602520039787431074),(782,1135474891664607765956748),(785,4582845701209488926),(787,8736186446413848),(789,34273579679),(790,99941919),(793,8744180423199),(794,4476191179554330),(798,7191377025990686),(800,4476739048717849),(801,16385488820878),(802,2346345298915636575753),(811,34157225131),(812,26130479634509),(816,4405822163795481),(835,26130479638625),(848,1135215914484071136521246),(916,4476815288859673),(918,8743765175833),(922,164449),(938,51035562588),(946,4405824180754970),(947,8605121944090),(951,8458012549489216),(952,2039433621913493545),(953,51435045438),(954,3396456692783410879024),(972,34273575071),(993,1140012284258481949708420),(1015,4262334279466521),(1016,14252498821764),(1035,43116716636),(1049,54357663),(1062,25549696675),(1080,2292129433137478712),(1103,919961765460238958187051612),(1116,33349026457),(1124,32260022326),(1148,65355417),(1152,3500504195613136004),(1189,41755199),(1192,44380817),(1215,30247042705),(1221,41757841),(1222,19493339679),(1227,2291252322123289),(1239,14646536432292937),(1257,2346417075102473033793),(1320,17131724417160),(1425,4602449121966916770),(1435,17484601198234),(1454,34149074591),(1482,51035562593),(1483,42981425719),(1490,41759377),(1491,30248890015),(1492,15490927663776),(1522,2292235055783786558),(1527,8323795279903),(1535,17062715423),(1536,4477021447282719),(1541,20573385247),(1570,24603868817),(1598,2032750367912719618694),(1617,8743630954521),(1633,34291184369),(1634,108330527),(1638,8743639365697),(1639,16265806367),(1641,59089049),(1648,9023791841771151),(1649,17132664728724),(1650,33462235798),(1651,4041639283470139961),(1731,1201365937606770841125401),(1841,1578832042567824429585478),(1881,66928281),(1915,8602970779161),(1916,34418831519),(1918,8734916121),(1943,12668317542517),(1953,14864921994888),(1984,45654250004),(2000,30253334161),(2015,13237654151786025),(2130,8988395667546281),(2143,31998188233),(2144,3419218112707632),(2149,2356435935909907885713),(2161,16808985176),(2175,8744182530622),(2186,34279889553),(2189,26130479634524),(2199,33317919),(2201,8323793436185),(2208,7588468149247316488),(2213,33350344941),(2214,3982508575702554),(2219,24274784540764),(2237,9058976347293836),(2239,4494255454697123977),(2245,17064079454272),(2262,16802683465),(2264,4477017019411999),(2280,1971258852934338459245124),(2289,17482416422431),(2301,17556950045337),(2312,11725002245199964),(2314,17556945877152),(2316,51169772120),(2319,17143555244177),(2339,8744167829040),(2348,30248877718),(2349,32405557919),(2351,30255718545),(2356,8175442373722153),(2377,9024343486066841),(2378,8493544830476942),(2384,47276409424),(2401,65885834),(2418,38400704014),(2419,1021879155278530267390084),(2422,5174431337615759898),(2423,18973426985476),(2426,48053913),(2427,25543126158),(2439,32274489997),(2447,21380014734),(2456,42966740505),(2465,21043877537298),(2513,13766481745545),(2521,34267545238)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17484be2ab914a025809a9e947b71fca50e0168ef63be87b60a4897a253823e06581ee5ada9220fc497b1fc8ef60a494621fc8ef601687b61068b791ede50e25e8a3a25380b608f96b20659a525b2919a4688cca2a1905641d87b692096dd28ec9922d39561264e8be50c497b5c280b654e47f32b999a61fc48c727a8dc22a289791fcc3a20ee8ef61fc8b4e23147f350c87f250d48c7a2f94611fcd26e502437b19a945e54e828a9f3405b3be837a016859a53142072a581b626ca4bd016c05a36487f2081459f22794c9111d5ca22795c50cbe45244183c9081cd92669837a0168ef63be88c6167820668ea4be29480b6277963a5a684460cb48ef5a6876e61148cb3389545231cd92669837a22dcef611848938c2969511eca8a1da43ab28483aa175a5610dec05a3648ef63be847a0de87f314e851d0ded9a6068857e165859a0de978a58b9dfa5c1437b54c8e720de87f2198a7ae59447f30de87123ffa19e1b1891e516437b55786d21c28ffe867a1b2264837914bc89e50c866a9ee447b3bd857e364805a165853a147859a11e451f2a583a292c89b22bb447b669847a14794368999461147c6c61a3447b54e945e521a2fa50c405b16580590f2ca8aa0c42e72a583a29118aed028ca0619a828a0b9405b3648d8a35f8d6615f8ef63be805a11e99a602883a20f2851e5e297fe594451f147965a651953d147c52ea2f95890f2c59a66980a20e8857e14783ca1fc8c8650b953254d945a53e86620a286d28e743cb02883a2166857e1998712401a25a43199a60f294468ce94090f2c6661c490068968ffe86c83c9147c0a20e899a6166a132147857e1fcc00651695361b48a3a1c28ffe867950a50b8892247451f02883a2669859a15f86661c48ffe401a1b289686660f2a2ee51843cb0f294360a286290f2e2fa9709431028ca966698d1a94380a22bb89b27ba88b61fc80066bc9aee6ab8c5e00283ca1479ac922dc0066bc9aee6ab889264196da00286d21489add1fcc0066bc9aea6ab88922fe989e574a2fa5a8448b518841a51740a302888c911ecd923be8ef61668bce166a4b653199a6118d4ca53394424469415111cbfa36b866e56b41b302d8bfa55296b610696b1028c8c626a8a462bb405b3648d8a35f8d6615f8ef63be848a028859a1188c8e1fc99a611181b219985d201641b366984462fe81b20e894e653a980251141b366984462a58aee26c9eea06c444753880de50b41b32fe94ea2de841a539405b823a09a749a096016a089028c48a3648d8a35f8d6615f8ef63be81b2166846222d83560288dd67d840a322d83a2669857e3468abe1118d9623b847a0288c860378907337940923be13237248b72a599a69438aee26a88ca369847b11188b6224906a8399f6e1478d7506cc48a364857e3bd8efa06c859a118c47a0e8846114bd802320958511eca962bb89b27ba84635219482522980250e41b31228d923628d7e359857e3bd8efa11e859a06c87a2118906a147852e7c788ee24194e653894ea0d598028809445241c35694341b3166847a3648d8a3bd8b8e36c852e7d5890606c847a76e49073648d7e943835636a4463166847a118848a3648d7e359857e3bd8efa3468abe1e88dfa0289cea14b9cf673481b366983a232240a3028889253994e253a890660081b241f4dfb15fa1323729cfe73a851e73ba50e0d5850a6e54dcb224950a543951292d9802513448b3648d8a3bd8efa1228c8e1fc859a2f3432f2a2832d36bd82e609982a20fca8a37089ea45e448b166848a3648d8a35f8ef63be883e51a84463728da78369f622e385061479ffd111dcfa74d84461419d061479d1120fcefa3bd8d6635f8d8a364848a20f946a11e8da60d59cd1369c47a369835676e483f36b883e3758dca6ea851a74d4dd7836851a72b4dcb22494ba6d68bcd20fdcfa7d89c127da889220f94ba32194b536bd46a11e846236b8db23699cee1479ce936cdf161478b8d36bcdaa3699b961429cfd36adc0e1429f65369c8921e894ba6d694b1122c59a1224d978399f6e1469cb923bc8ee141850272f448b3648d8a3bd8efa1228c8e1fc8bcf51a94c653294ce52c8de239c89e62a28bcd122cefa3bd8d6635f8d8a51a94c653294ce41aa4c6378851e46790c6122a0e67db8d77141a005122c48a38a48ef7dc850a70648db35d88ee2369819360d5ba197979d009c0269954d7760788d66124d6b2928e49357ca4a93d4d4f01da7fd15ec2661bd857934ee6da2554d378f1968534ce4567ba4d2f6c28639349e1c22204d2327389aa69a4d1f0eea6b12f7c9aa26b8bde9894d1728390e522dd47650880de535479304d813e28788b5134c9e613443af0eb81ca1bc8791342c6c61af97f933fc64e8c4440b10295d933ec58251e4cf3192a2b133ad34a4d3915d339ca4e45d873d119c94a119a425109c322109490324096c52f4cbd260e4ce356c876e5704cdf3e8942d336d4465168bee5154ccf5b387365ad4ccb1cd96b1) (ReplayFast.packedGroup 6 0x5158f3a6cf8b81320e54a50a8dda37e864e3204dfb39d8cc637e8caa3ce918e4049e7a1c486921e24dfb638a2463204ddb2b58dd61c2870615f878a191864e4648dda30fa1f2178a209376ccc6a2694f65378caa9104dd739d8ffe4009b3e3ce98e266296c1126d7c212697e9372e3be2114db320187662a3884691990522fd82ea73196592decb7a50b4daf55682925874dab204890e5d49a0611d8ebe01246cf63896c23bc8292636456b69b86ce15a4da73278cb1365c3b68464d7f52683625254d672e09b3e6c7941d338c3d610d4bff6949671049c1260ed805a95291711e8c7066628ffd0afe31251641270af8bfe1e88ce20498ef2219c46e54c41272a5832a2ab966e01683a211d8d1a68e9f424a5812650098c20858a020d9825a1f78d7d049cd66049a1b22194d7f8a2981135dcca6331a7b69f18d6f1a485a1359ce7a396a28a5f94d1b54e830339e8e5a0c04ce30af8bfe1e8805a6488ef264a8e7a3968c838a291910afcbfe1e882be3208ef2337ccca5c049b726da2bd320c7a22ff82be3208cca5c24c830168efe28387a22ff82be2a58c8211d8c5a68e8ad22498b0b1b18cca5ac96ca2c296dd332c28a322c58a1094c831e88bfe0af83ba316c58a025945d303e31251742bf01696fa6488ef264a93ee4faa30a8c497fe90ba25e3768646198857e46485a65df82b20af952a99e83ba8f285de0fda45d2ffc7a2016962a3bc8b8f58c8a0e5888b8e0e88bfe57c8c0e468907650c9a3a7d095de8879605303e35e94295a52ffca0e2b494312e3d56250c9a3a2b4a4be57795f22498bfe581484b94291911e8c7a2385805a3bf8c0e3169a3a125884a1628992281866a11b89975b296b23298bee23c8d4a9f59142265904633287a5264cabe11b8991212da3a2a58abe58898de2e398b2281832a3cc9f4246498fe379828e2a8876620188d62129031316c05a1e88c0e3858efe54a94322148f322608f320ca8a96282a3d22bb88d219a8a0616294fe52a950e3298de60a386be2a8a7d692b8be23ff9002429914e8e84c0f0ee83a22144b8f5be876e637499357c876e558431f1b1831d22dc6c640547a31e8805a22d83a244d846e3cc943254a898319a94e652aa9421af912522dc7a2385805a22d913621480b6065893a08b96fa55896b208f81a21628bee62696de2a888e61d982ca3cd9676334a91a164800614ca76a31496561778b8d22dc3ba214c99251747a30168e163bf423b51880970a28425016c09608e8efa260823a0258efa22d969292d982661e805a214983e0ca83a22a5853e1e848530e8893621448b73be809608e88b657099a6260c94e53148b73be80963bd823a61f987a01688b660f891f316873d22dd87a24d8a962a283aa214e2d653143ab0c886de2a98e720d5a3966628f9645d90ae894a23508eca960258ef63be8abe08e83aa57299a609783b62348936248982e23b9846616832a09988060688c811fed18248f43ab62083aa5a683a23708a8a33d9182431a10294297ad0eac496533423b025823a66983b624d894e0ea8abe10c4453260969508ec0960168efa114894e0ee9a3a08f823a06581ca1fcc0b6294967e2149681114c09611487f292d87fa52c94b6214ccaa3038cb11fec09653247f324d851e167c6ba167445322d80973bd8efa02584521fc805a1fea50e62f9536253823e065a5b263a87a31cd8caa7a79ae27a987a235b9ea11fecef63be83ba54d44531fc80963be8c8a94384526698936253892266987b72348e72538950a53e88062a38f3a32a918a41887362114453322805a11487b611480963be942e1fc8e720258efa396a28a529445332287f2025805a3be8c5e9438e72253a4be08f823a26889aa05f81960688a8a337891e5b189025ab8f3a32a917646282ea86c90621b187fa3ab885211496d9247ca8a2ab86d22478f966cfa2364528009337ca8a39c955e57b95da1b487363ce8caa45d918a0baa1b241887fa3ab885258084533348451322c7f20258efa0e883ba317ce7251686d229dca8a5ff8b820c88ff26cf8a761ac47f30258efa31787f26694c831fe884a41b4c5f0258efa3bd84e62d587f20b981ca54c4b5714487f32539531144d62a5c0992e2a58aee26b89b25ffa31214485821918b3a1698b55139c3ba54c40971fc80960ea80961fca50e0168ef63be84e63178c820fc8c8a19a8cde2538c85337cc8a19a8a962bb89b24c58c85322e9225784c8324da3222778c8219aa2d6321c85e8a2a695320d23e3709182431a8ea8a295a9317c4e60258c5e24d894e106a53e5074c5f1478bcf1ae889d139c0963bd84e654e8b4f253897b92f89b24c544e702587f201684e61edc94e8d944e7025832a1fca50e2a5805a13988d224d892253994fe5439a52201884a46644e70b9851e27a84df1ae943214b866a39e858243894862f8855613784e50c0e28a52a40971fca50e0168ef61ed99a6284827a89e9e8624d892235e83020bf9fe21bd9b8200a82a6)) (q (ReplayFast.packedGroup 6 0x249858d180c36634a8602148a0290d1c05a2a5847600686f63bf80a60d18d9618595c62b68cc6301a85d2b6c93a5324617328a87633182fb243893a03ad44252e8a8a07784e1006cb4692c89d626f851e2b6832a03a83a22a580a60168aae3bf82fa62095ca0068ca20d7a61ea1742fb92c89d626f83a20e3974e1478a962ab801a07e9e6a1b6948d006c32a0d9828217785e600682fa1858e61350c6da5634d2b0d985de0be4b472d183ba02994ce333d4425328cb36628a8a32880c9123c48e68497ad2e1c6162e18acd2d1c0a632c969a0168b463bf8cce5eb86d679a4ccf6208a8a2a584762348a0e15f8d965728ca23338ea932cc05a3bf8b460299e6a2a584762348a0e15f848e3658bca32c8ca22a2a236333d18644e8d4a2f88af617985cea17862e331893a1d0458f571954656c858e56d4cb31b79695123c6de1234b472a580a60168efe11da54a2d1893a3318c0680aa082180a85e2f295c9180c35e1804bcb1b795452d1d4ce51086de79a47cb2a8a0c913ac4ea13587ca2f2a199180c5dea2043130c4a531123c6da597445b7c098250dccde68f3422f17585ca18d4127328858a938837228ba81d029c12601680a61238efe180917268e83ba1628ca232c893a065989a11b822e08f8cce116849655295522d1916a48f445b576955e58086c22a288e63aa918e001859214c853a40495827ea845a92b4ccf0ee893a065822e068823e2b489de3289a3a2a58cce39d8a8a370923e679918a096909e8f89b2625c4ccf162a7ae5ab96da2a28eaa462904616480425944cb311b88ab331858a45c9a3a0ee88aa2dc873e45d8c4632c849631ccc725524cb31cf918644e918a4188ca216295da557850e23c86c205fa05a02b928a3e48d29311ca8e39d917268e88d224980ae85a84960c88a4e5804b7357b849655348ab3318ca21629a3a0ee88aa92f89ae26c8b221cf8cc2460918e4319012311866a92b86ba1af8c725988dc29368b7131ccbee23c80ad311d6ae23c9eb52c8ca8a3aa9176460a19e431a2165b1969e19a8dc27b948ab39d8ca216288d224988aa2a3873e33080ae462918e85990624048b2219aa4ae1af99e6350825a3824b235b689028f648ab328858a2a28eaa45d9186867913a8858d4a5b18bee5a74603049805a12391723bf80a60ee860224e819608f846e36b857e02596f619a86cf9f4923d180c05a12391723bf80a60ee860211b8dad180c05a1238efe029846e016812602983ba1238efe3a89a3a1b3873e45d918a867909e88596f622896a9123c0a6049805a3bc848e2a583ba11d89262348a0e2b4a54a68e858a2c8836235d8c450d8ce76328858a2a3873e02b91764628be286c9062427836222aa3da58243630d8a14657495961808dba2bd4c4757d97fe5534b23328858a3318c460ca9e3e082821a0e383661488b21311ca8a3aa9176867a21627b8ca216288d22109e3e31186c60868c725b88cce36c448f2a583ba11d89262348a0e2b4a54a68e8dd65898c1657595ea57f8cb22a2848d375da3a2838ad20ee8e763728dd62a28e9646390124bfa6624644dd739d81724bf8e5a4644dcb2b58e763318dd61c2870615f858219187d65b096aa5938caa1cda89a7a947d70c887d6698448f1cd880637240a7049805a0298efe45c8dfa12383a2390942e502858a06984265f7940e0a191125044e430e88e371628ca22de866a1c490026cf8dc23a34b7b0259459123cdfa049805a02991723bf848e50b8b7a328832a6978e2f5048e2b1948255389c2820d9448f37e812601680a63bf848e0ca9a5e2e9c58a2a28eaa46390122e988ff52988fe388c64e92b4e1f2a28cdb1af8841123cdfa02981260168e1e44d8a8a3aa9176460a19e431a2165168cda19a848d387ce763318ca22a289ee3aa9176460a19e431a2165168dc2679a8ea6a0825a15d943a382c676a174dfb01680a645c942a049805a0298efe549866aa2f94560e8832a6978c8322b9191029ca96049805a3bc80a63208e0a2b983b60d583a20d089b637e4e1b2a286c62104c7302596b526dcaae20488ce0388c6e26d8c71382ca0e95297523828e1a50d8a8a3844e1b2a28e123aa918e404a28a52b864e1afa4ad384c7721b18e7285188a68a29499382e54a37ec24250d8dfa5024243090858a08e42431b1858a39c97fe0908cd65134e032a28ea9320c0a63bc81260168c822b983b650a8c820e88a9654b9456359ca8a0ea4c83952942a39d8a768a29192396952d29dce762b5952e29d9455029cef2049805a32080a60ed83a23598e02162823a36986c69f6483b1b48c45029e54a0298d6635d943636986c620e4d7757d858a923a28a5644d6750d8d6650240a72a584762348e0a3848c9e331858a35d9e3ea15835e0a085de02985220064e13382950239c8e5a8a29495382ce023278a9611d88d2331858a35d9e3ea15835e17780a6148823a1b19e8d380d5025128dfb16297fd320cef2049805a32083a253d8ddb39d952e) (ReplayFast.packedGroup 6 0x239a2810bed44231994b505fcdc636f89e617ca361032c1962a2a37e25c825a1cca3f9029e2821fe40870e38202147405b17884bd006c32231a400701680a6006808600180ca3bc808261b849618ca2265a340cb0219a3a029805a00198220ee8a960068b2e28384762b488d2249983a613880660ea54a33195be301a85212940070219a3a0ee8a960068646029805a0018cc630180ca3bc8a0e952847623489260d182faa15817e09685e61388e7611e8a8a4c58e962759186398913a2f88d4a15fa449138d88260a98562a7984111ece762a289ee3a5918a427847a31e897511eca8a27b8eaa45d918a86c9a3e427897620c845b61184e260c434757295c656c95ae17f95b5032c0a6016801a02180063018cc60ee91723bf80caa15825a11b9a3a0ee8a521859b1e462909e0c18496116430759f8b965a4422f2a384960c88eca61440cb68e8abe23295c28898479001da3a0ee8a9624e8ad29c8896611d89de283857e626846e0d18a520018e7632884965a1967e6798bee0b4903d021c086029805a530408702183a202980ca3bc822e2af858d08bc0ca3bc80862b980a60e883560ed8a96510941653294c63288a06086ce762a28dc20f2a5fe8b69189032c21a01680860e880a630180ca51094ce0c194c9032d8465a080ca610421b01680860d083a20d58ae62a580a626d94ce53280eb32880e9021c01a029808608b8ef2191821a3cc9416a4a94c508bc08608b80a601694ce53094b60d3d4ca369917686ca35e8a2948d0bec6463018cc6a17835e6fb4087029805a530822e0298abe0218ef2163408708b8a9600680a601684763bf82fa8f4a54a3318c0619194b252d86021cd80867a942fb23494ca53394ba52d8e72335834e369422f08b8ef2029805a283975244da54a0be862e56f9876608984e27b8766212866f2a98b0518be54a2a58476234941653294ce52c94ba39d8a8a2f58eaa52391760aea5510bec2fa53044eb002a2350beca9611d94ca14882fa533422f01680a6530805a45c8ada44d80a650594ca08b8b2a310a29652c8dc22fb9ec908bc0a60168ada3bf8b465328ca2006866e38386ea191909a1fd8a96a17835e0a085de172822ea1b862e6c28aee1d0881a22084ea51a4b4701680a62b68b46006447b27a95c656b8c4e5638e762fb8de611e4b4745c8b4518cc63256f4b47a4a94152b6c0a6531496724ea2d5202cace22046331979191164e7f218b455755180b657044d78d7958d11ac2aa5cc421b284a561078e42e5be401b029805a0068ef208681e261c986e125968e8898c81078c21a0068ef2029805a11b9a3a0ee80822948ca239d8346078969260983222a28eaa45d80061858cc623c8a4e61489267ad400768e83ba24e8196626800608f41e368e8496078967d001d82661488e61648006037973d0d1d5c21259545086c01a3bc80a6016821a0e88f320d19872320986d0d1c21a00683a23cc8ef202994ca531948e098cca2095421b029805a530801a3bc80a608683560d1421b0068ef2029805a11a8ae60d080822a58abe532944247494c6505858e328876e26d8e7652e821a39d8a061e18a8a370902a0f2808a97fa6ca098918a2f98bea2028dde427896625c421b08694c511ac01a3bc80a60d1cabe53294c61638e7644d821b52c81e32fb808b18c83c9006c0a6016801a4d681e20228346029805a078832a0e88a960d9808a3bf806e6888cc617584d5078c0a6016801a3bf8a0e0228ad292f983a249984e61c8a8e61d8e725a380cf0c88ce5022c05a00680a6530401b2a580a6016801a2b683a22cb8e4e11d808a2188cae08682160f683d69be8b45022c05a2b68b2e0068e4e0298cae35b83a22a58476987835e0ca8aae1a485be174966e0cd808a1e29eea26f914a033408b0e88a9611d808a155846a51a408b07a81e2056a4b26e28046066808a34e4caf2b683a22a5801a0ca85d60d94547151854a0e34b4711a92d12cbc05a3bf48ef23b987d2b6c01a029805a3bf8ada0ee94ca19f8ca22d14adb006805a3bf867e01680a62a58476148801a3bf8b2e9878ada1239e8d2d1d44253394ca523a276077ca8a0774b2f016801a3bf80a62a584762b6867e1a485d2175852212383667a38cc6862893a16886992b6c67e1bd45233018ca22b6434706181927d083a207282e634c821a90d401b0d1801a029805a3bf83a2283a5622a584765ae86ba14884d60d7860201b8216301a85e48946035329416328a85d148cc96331806e24394ce53294ba39c8a8a33597c9135c3a20ca8a960d98a0e2ab8d2a17785e605d854e7ba89be2758a72398a88632b860215185222cb8c061359136312461760f84965a0458f10c94c50d1c0a60d1969a16383ba533458f0c880a601698822a58476533892624e985a3b398450d1c0a60d183ba33340cb6628a8a032434700686f60168efe2a580a611d83463658a9616395c62b68cc630186020d7a85d163cd962a58ca20be8cc6180835ea179416))) (q (q (ReplayFast.packedGroup 6 0x4dd40a047c6c21f440a304680ca0178ef2028858a2de40a300180da0178ef2032811a1809532517858a028411b00c80ca01780823bc811350a9456a2f9525032c0ca0e88a96001805e02080262828aee23491363cc832a3bc80da0448ca20468e2e50b411b2a28ca21628eaa461918e44e901235288fe2fc866a09591c6519811a0ad4113162943252a953253f89ee0a3864e1af8ca692b8a5a40090068e8a25a25b82e1032c0ca00c83a20178f324648a96001808200991363bc94f6056952a32a8e29032c0320e8805e3cc91923bc952a54986be27a8bb102fc11e45d407312c8265017c0320018efe01799a60ed91f28bc827a04499ca6e086f600a80be01c895604a81161f8805901cc0323bf805e47c811205a405f001800e00c8efe017813601c8a8a03240732a584762348e16009878644d87ce1f88cc605c8b9e7a99ec29f18b5a16884b6094843a7709ed201c8ba20fba6e630241370178a8a0e8805e00c800e032d4621b0884254b405f003953900ccef63be800e00c83b6284a3220fc8006669805e35e894e097802e8bc953a1bd9b82032a0a662f40cb0a4946100cc136253a4be27783ba68e80323bd8efa0038a9600b80ca125962e39d8a55032d7065ad8dc248f918a42780ca31d83f1061ca960e8a4b600941370038efa3bd802e51895363bda30500ccef63be800e64b9632a2f80325c240575ab96da2c396c5012d6b25b796ca2c396f9003cea204d800e21883ba2a580063bf8476089821224e8cc6012810609e86960ef83d605b404b015800e04d8ea22a583ba11d892624e86c633180060899a3a01286f606181b21e8a42e46441b31e891925b0955a5aa96d637c828e134418701281360038ea22a583ba11d893a2498efe0159a3a2e38b0a0789191012c00e3a880063bf8a0e37f867e067800e04d8ea22a583ba11d893a33180060848301003c13616681360ee8a969e48ea2015800e1bd81b23be8136253a4be26883ba669851239c9a3a2a580062ab804a07c914a2a281864669b3e13a41871b1a26a3ab404b00a86c639c80da08d81a20128536851919a6dc9b3e1938f3a57b404b08d80ba0cc807a09c85de190875e1a6400f06c80563be8136253a4be0ee99a63a8851268e8a960018aae9e482b21b189b226b89a239c8ea200a81f601d835e0d28196061914a0c58cd2208a1563ab804a6dca8863a186462d2800e03d84010c5c4c29d89a5601141f700a82b21b1823606880ba07d83320d98a8a0c584a23ff917688d8c961c186469d8810a01f845d130c6766958139128ce722a9a19e86ca44e266837e42c96da20196c50cce3e229aa0f6007894107de71a17285d62d440570ca81360ee8a9600180563a881f611d82120d985de01b8cc60c0c22611742f7669820209941df39e86b1056c58a54941373a881de0c0866e12881132ab80062a58a120ed8efe8f4a27a1bd9b825d499ca09e826e1a58cc626f89d227580be05683660cc819e0bd875e04485a204d419f17884c104dc13649d807e718a03e1469f2d056c076067a4ca056a13e31fa86a00384c365d8e61128c1de09e81de669800619b84a225587e2040811604a802a3a88efe0c083b66d99b821bd805b0ed8a12672826e1a58cc616889d69e9805a39844a33a8866e0c081de05ac3b644d802a3bf8a122a580062ab99ca8bc827a09b869626f89d602f86f68bf816a01d834a063914a21b9a5a2cd83da858857905acefe67280be09b827a00a836629a833205a88822158b1e16e856616884a218284c215e456700a9b8a15c8566182a79d1e8c58a328a03d19bc1b23be81de9bd99a624d89221ed953109ac2a225a826a2768e3e3f043030778ea20c08ea23be802d14dd7ce5ee85365f8430347c8efd077c7a219b830207787f65ff858a50a43430d5834226d47f738695591f4ca8a21047a319b8e720c081de1b18a8a1e883221f2c0966628b8245d8ff21f447a3210945519bc3023a88efe2e381de139cc5a54a430307784e60c040c7204862e21d80c693c462f2338d5227344e73be81b231743033be81b23a884e62d541df0c080062a583a2009a50e8f4913619b862e30581de69b466f0c08e720018a960e88026943a3d244d8e5a18be50a35f91910c0c3a22a580060098ea29438efe0c08b8d06ccea238581b2669a8f606c83b6284862e3858ea28bc8efe6e0a3222278ea26e08abe517876e1e886525f441b307b81b118cc27204241b318c8ea23858efe253a4be27789b226b83ba1259a3a18b8a9655896b26948e7a1b1866a46a90e24048be206c8702595857e9e496de1d9866e59d86769d0879b1718b5118cc62e07b8a3918bce16015cea200b40332d383a23858a9600180269438efd009c32a009803263e402f0ca83a22a580062ab8efe59ba50e2d3802628482a209e8055009c32a63e8026005802e02e8d31180ca0619a923e217918a266a60d129e36e12945ff56f8efa570451f86ca575138cde61f244a71c1879a6de447b) (ReplayFast.packedGroup 6 0x2f08006331a49608b8736028407b00d80ea3bc8ef60319a3a00c800e04686160c1968d00dc0ea3bc8ef60319a3a0ee80320038006065893a00d801601e894220080ca125986e2a28aaa39d83228868ea9046c0c611b80e9032c0c6065893a68e83ba0018036005807a25088162998a9619085ca2b489b226b89a203a8ef23bd800e2ab827217585de07883a60328b2608180f65a4865a04640eb03180322a583ba06c8476249800608980ea68e800e0368a8a92582023318e760da8c063a591764628fee86c90624118322094825e3b2985a6068d36077873614384ee7f4425f608984e27b8c0238c42531169839080c03203a8a8a0318a960ee81b211d892668e800e39d8c063a591760ba82025a396825a69686887967d080c1b20318a960ee847603a8cc60018212089832a0d985de11741b303a80c668e83ba00c800e2af8efa06c861623b891e06141b32d380c5061c8ee1fc969103ac0c668e83ba00c800e2a580062b4819624e803626a89ae26c89de283801611d862e01e85ca19080ea125987e60998521d98272175a36203297a503aca9600c80c60ee893a11d81962b489aa18b8a0e68e800e2d38e760809699031c032031800e03a81863bc81b20da94c20be94cd06cc00e0618ef203180ea53094ce52d834e510418700c80c63bf80ea0038abe53094c616383a23cc948e197826103ac0060b1805e031803200381863bc8a0e01b94c203a94cd01bc06e5d4418700394c606180c600c800e00180da09481b223480a753080a652c41b30618252281803203181b20038a9600180da53094b23288e7608683ca0d2918236a847a52e41b3281800e03180322a581b1094ca0600380c600c8a9644d892e06cc3565308ca2086418700380060b1805e51040c700182c60618efa0038abe1638ef600c800e39d80060b181863be94ce031a50e8c889aa298820244694c5031c00e00c8efa3bd80060b1818624d94ce39d8a962b8835606c80c635982032a9969259f96862818de2231883e0f287660b3a5f906cce763598aa65a487162818de2231883e2a283ca0b3876a45d918a4298be2427a489028c926830403300381b261080320289a3a60a83ba0018cc69258c0691041b300c800e00180a20ee9a3a2b4819624e80360058a0e01e8fe268e83ba2a5987211d982a61e8a5261587662fba2262a882ca5ea40a300394c901bc90e2a58341017ca960e8913600940330038abe3be8ef661e803200b845100cc00e3be93664da893600c83ba065820629440330038ef66208efa61e8de20b180060618891003c06e0179a3a0ee80320038a9600180a23bc8a0e218847689888d20898926331820206c8252097a2f21bd9b821e8425f0d895f5094c3ba283a26268e82f60d88d7506cd63250081b1080c86258993f206cc27a0ef40a3001805e01b9a3a00c8abe45c8efe06c8cc692581f608080a22dc8ca2162873e45d8c46094a71e102425331c955d080c03245c806e01783ba0288dad07dc99258a41b300c8efe45c8006017806e68e83ba2a580da2ab8ad2065893a0b081b2005989a26889ae26c89de36b807a09c85d617785ca250864207880ca05d8b2603d858a0b781f6328811a12595da58095822fd903d07dd5621259629078c75a30e411b314a1667fa9c8e1409f49032e7629d48d2d028c0323bf846e017406f001805e00c83ba2a580ca0468ef211d82262348a0e898806e028800e0788cc22f187d1078ccc65b38bb6327a7c5046c0ca00c8efe01b80a2017800604681e233183ba3289a3a9259ea62408cc207cda3a2c841e368e83ba2a580da2b4819624e82c262689de005825a01e827219081e20a282da3dfa19e88541e35ab92ba5b680f62398c528599eb1005c1968f8833229a8016250406f017846e01b41b30179f4200a81c20ca9a3a0ee8032001819624ea3e20b982069c685d607fa8a901bc00601783ba7d0832a00c800e2a58efe11d806e08482024e9836698f82ba09680a20328c9e00c805e0ee8a9611d88d268e800e1758cc6126864e9ed40a3032805e68e83ba00c800e2a580060288ef228398b611da26228082120808dca0ee8a960ca808698f83661ae82ba0968835028c0ca01780320018efe028811a05cd6f68c48e76025a2161b08322191864e2548f964648ff21ba975a892411b03280060368601028da3a0ee8a960ca80867d080a288986ba00a93e262b919245b8a028fb87dd032c05e0ee80320038a9600180ca0468ef22838476898822627098ed046c172046800600380320178cde03241730179a3a0ee80320038a96001832a02186ba05c8ef211d98c20848202280836698f825a0ae87de6044173046886600b411b001800e00c805e032866a28180a201784963859a3a0ee803200180da3bf96b22fb858a265871262690065b7a37a2e240cb03299223bc9929032c4965be80a319a83ba2a580da0ca80861ae8706401a25a0b5862a09682860d981f27ba405f0178082032811a0289432)) (q (ReplayFast.packedGroup 6 0x30c0063088a968aa83a2029944651689fe51080c250240a70e880062a5a2aa006841251780a65439532279876600ca12a52a40a724598b901cc0720064083006802e00180823088a96121a42a029836a031894e03286160da829257b81f263640cb12598e5031ca9690a94b60a494f9029c0062a58af226c801a90a88b21218c2200b80a6253892600a80c601c954e5b08b225a040732a580722bc40c74e796ca08581b5029c006006802e2a58af226ca76651240830ee801a00b800602080a6283803652d91e647894fe1b080922a2884253d40a730894b653ea8be507409345f8f1a17685be86f408300b83a251240575d086565ea401b0068a0e00190e6015407703784a500ecd8e3568039015c076015801a28380063089df2020943250a81365054083001801a308943250d94162a380063088a0e77c940a1b48a968aa8af20d58aea020a42e504408b2a3a422211407701d8055021c58250e4077001801a2838a962bc835677c8aea01d94ce54e823a51886c239d87d501dc02e01d808653282fa530408713986c62a388423764077001a2aa01d94ca247944101dc2c600686c62a180820218e72396807650f408752a864e3034083283800637f867e0fa8e66397813e35c8d8e36e85e211c94861249a7d015c0560068a0e00b80063089df2507950252d883a39c944a01dc7d65ff405700b94fd009c58a792401b009802e0018abe3088082021807668ea29e55d83ba331805623b985261b9692006983d015c056022962d015c05602295ee580801a36b408b7b68ca2372405701596f501dc00600b808201d40870018c2254c970258a987a8a78cca64840832a58aae77c83a20ca89b2282966e83e9eea15380920ca853e53ea642538404b1b8a235009c026012800600b8abe01d9a3a8a783ba02d887207b818501dc006308802e2af80760218905012c02600b8006308804a2148075012e29e55d9a3a2af8496114804a5c24027009800677c89b24c583a277c89b283e86ba3088076227808250d4027022802e0018aae2a59df20e8832a26c89de282966e83e9eea15380920099539024c3a277c89b27ba86262a5a29e08281fa3318ce206d40271ae94ca009852e15f84dd022c006308402f0018c2200b40332aa829a379a192956402f0018d1e00c9416001802e2839df2510a12652c8aea24394ba1d98aa22d794c20c494ce0018a0e77c94420c894ca39d828a5308aea2348a0247691d600d87be2f8948e1488a8a95686d63e58f9a3fc9b3e8dea25a41386ae3a687a617e896e88f402f00c94c650580065328076001802e52ea12652c809253088e632894b25308bee39d80a602282d26794093001809251083222aa8e7684994b22808a9224da67289c835626b8a8a37081426988f96304a1e642b409384994b2189809224d890e52394c252e828e19784e101dd4c6533846277c83a20ca89b2167838900cc0762d7803250c80062839df201ed40a047942900cc07601e80062838aea2439df22348b5e84980362f8802a1398a8a0288cca511944e210876632886ba00c8a31028d45647ea312191864e051805a464407b00180762839df22ba890e2d784e60908a7501dc0068498076506942e50c807a50280a250d802e50883221b08766a06941284aa8fe1fa942a3348bee3288842289a469028d26e50c407b01d942e50c8006849941a1899df20e8832a24d89b20e2942a1ae8e762fb889e02294361948092504407701d807a02880060318e3604440c7849a27227780c60af864e84a94a5031e8be030cdc219a8a8a511872e39d8602462808a427879e25c40a3214953101dc07601ec07a021c086028a8be3179535028c48a51640870de953101ec006189893601e890e3468a8a3849536020c66a321407b54b9526106952901dc00677c83a201cc32a26ca341017c4222f7405b1ba823100dcdf6283800618385da3994033334861900bc0063448d21003c166030855e0e44007001800e00d802e00c805a669894e089821201781060208a120ee827a672869633189d6067816d017c02e00d8006003803201699a6253830d016da3a0ee8a960168e1690f8ef217f84762498345016c3ba2af88ca57080861ae846e111402f00d80320038a960018abe00b8ef202088ca48983a20ca82b601da53900bc05e66983b62848036003802e3be805a01ca27a12386f63318c067a3405b2ab800600380360178a1266983b600b8efa04a81162a5a3d21f887c201e802a040a2f209e86f6123805901ec02a099a40609a856214ea59a2c98b424d58cba1f6406f914a5765e9402f00d800e2af802e163405f00c800e505403700c800e00d83ba9c88ad224e8a0e25e855500dc0320038036020941500dc05e0da803600380323bf8a0e01b816a505405f00c800e001805e0208079017c05e551407b00d800e0018efe51091f20174037003803224d99a65054033003803603a8ef2031807a0da86162af8ef62f49a3a125982623c8032) (ReplayFast.packedGroup 6 0x39da55a1b584ce3e584ee1d44117001800e5ba986201e811609e816698d808a5db8cf25fc41478d48a66921407b00381460e683560e7816e05c8a8250b89fa77b8e762b294a64359b3e01e8e9505cc1460e7816505bc1460e7800e531414700381460eca316059800e05b81370f1945a39d8a821208136529416f059800e05a8482516416b15f815a04483cd059c00e058c006546414700380060f08102045812704983c604aca8239d812a120832243d95a204de2321338f966cfa45904ad55e77b9671049c00e040811600181260929505049d0d66cf90d2867800e04081162a0800639d8eaa1cf8e96325811a8658172587411b5b1a21657b411700196125baa3120258662193857e162976e5fc990a044ce0e181410300198625a495c22a0a6ee39d814e43597a66cfa55e3aa873e3a58a6661b983e3259a71030ca8a42b408b09e867a0bfa27a26a82aa383a76295781129da802a0849f75003dd560039d66001808a00380c20a492ae4aa81024a8964a1998116044c27a95782b219ea76aa2882fd040c00602280c203ac29251440c709ea55e89e8e0e0aa867a1baa3e69da8a1a0bf8d4e18f40c3001968a00180b652f408b00383b201980ea003a3e6001947a1998101020c71215f898a17485c1003dd56003407b0ca84ca00a86f2001a55e38382b20ae83922078396152842e14ca59a88e83fe105400f022846e0019426022846e020800619a800e044873e46390121c480c21608c5651e400f020800e022846e001807a031411311b800653c400f02280820018f0e001846e00380c503ac006031c0c6030d72e52740a71668a9a06580a5022dd560308082001808a0a4955619a80ea340859a044811722b9669044c0064aa92ae95782b21ba80722928a5e29b964a16081120d985d6179872680c411306481622d9408b03080ea209859a0d58082001811255592421db83221b095e6a06893e566a55e0228cb635a411303080ea1668d02020800619aa8be044964a01c966a1af8de61c98529044c66a040c5821b340eb020800603a955658383221b081a6049a81a55e8286444959903ac00619aa8be5b980cb16286cd031e60a40040c302080060f0829202ba38a43a90120308b6a1c186be15d40c302080060f0829202ba38a4359b3e9578e6e0f240af0019451011e3ca3898045029c93e94a823e071a0f60d9828218c40a32a0972a23a9a1501ec32a132802a1bc8e0e0ae881e01e409300281763258a9a677914a6fd8882145851a7929dce1658c8d020dd56019800656e8a0611b968a1db80b660d83560d6808224fa15d022cd0295786ea39f8e8288e842e1c78441020c006019846e5a280b60d683561db983656e8a063c3985e32880825e78d820954083001a22a6128e76a3f8cd20f2821a461893244e877a607407b0ca800695782b23cc83920bb8e7e0d5842e1c6a23a1d28d5d01cc6ea852406700194bd00ed72a2a080373e2a6ed00ccca28aba38900bc5b6221401b02792e1001c08200d800655da29e345801a0eb803200b969261e822e61b402f00c800600b801a0eb83ba12188d28a78cc655da6b63458c2299d81f6640992262e97022a188063298736885895a2114033001802e00683ae0ee848623490e627795768a7a6b63458abe00c8c0600e8092079403b242982a61598722a1829500cc00600b801a0eb83ba12188d28a78cc643989de26c95769ad8d16308803232a803a22a858a089a06d00ec2925aa808a5b5403307d866a00c8496162899500cd6fa62c98fe3f787665df8032444919100dc03a2a58082006800601c8caa01e94c200d88b290a94b22e594c500dce76001802e3318a960068abe0e894420c8843253180362ba806623480a283594b1028cbe247594c24768a8e91b8c3e30694ba1e2a57e2938cd244b8ee9024c76e0c1407b01c8caa00b8cc62a58006308801a01e848622ca42a2348092029942e54985aa2e94093370a0ee176a0a20e1866a506407b01c8006308801a0e8809202980362f88aea234807a028858a02b40a347f80a1029c1125168cc250b40930e88006308802e2af8e160448e3624140735328a96006807290a800622c8c222af953254a94321db945e16a898101cd4ca0e88006308801a01c945e482920e54c952a50c80362ba8ca616286c28858be22348f9e867913a3ff8d3e1bf8cd2198a57e213948501cc3a22af876e517403b0018a96020803a006a42a01c80925318caa001803a12188d22a5a2aa006841252c94ba022cdc21cd8089024ca8e2a5a42a1048c220248aaa0a480c5024ccaa2a58af227789b212188d290aa2aa104809251694e254287360ca9eea201a3a24d740932a58af2277a2aa370a7fa462918242790c6228a8ea51185aa5244073020803a2a5801a90a807251791ee54c4073001807200ec01a104802a00183a20298a0e00d8aea00e8091022ce762018089029c0c22aa80a62a380060068412308891653180c7542942e0c88e76976a215)))) (q (q (q (ReplayFast.packedGroup 6 0x7c01e008915d064c9de015412b00d812a0aa867a2ad827a0038a1e65299ca52883b20d5818711a815316880fb383819e1ba815218f8e6210b80fa312a7462c68b7613c843504ac12a001818604a8036003869609e81925ea98725a5829a0c886d665088fa532a5be60a419304a81921d1819b9889191064c7465a34187619985e5e7968a2a2a7f63aa418328785de06782fd04add6600d41032878e62016cdba015404329e8ca28aba0fd00dc052001803601098621018006010812a5a295ba4d39866014986200d805a0548a8a27b81826179736161986656e981e04094bd04ac03601680e1010c036003840601041272a088b9015ca82049404301089e201540430168036038800e04a936a5d096960c88a7a054804260a818328580fa2bd40430a2987223ea40a43490da437a19e8de913a0db81a2010415319f86ea4268dd2173859203140fb19f86ea42680f9010d87216189fa03788fa2fd80423b887b235198561d88c0504ac00e0388e762a0867e1ba909a27e950643490d6436a19e6cfa37a8968eaa33d8e961cf973a4d6968e36e8dc636f8c9a301828a0c89a3e0db815204a935227e982203785f20b6896e2c487aa613a22a3b740e3003867e3838ab600186ee0ae83928898f3293e832a97b85a20d68356171854a157843693b8a5e2998e822e180e216b895d04aca162bd80fb30a8c1a031c67e04a403701680060038df600d986656e80c65a294be03e8eee05ca1fa2998eee2a2832239d8d02051859a069984a339983503ec0065e7968a5cd8006617858652f98662a2818203e984a3aa9176461a19e68f913a972888e2258c91060d85e161986627b8a8a60781030378bf63288eaa40f9176461984a68f913a34481d220087ae35240c7001803603140a3066836500dc00e37d803657189e20158eee05ca1fa299941656b8d0216681a68d695b1015d5c656f818202895b2505a22a56d4037016800e37d810200d8eee05c89fa06180565d097aa5a5982a0a38191061c00e37d810200d8eee87e8e7e06192f64be965e3c6828a0c8a64634086ba65088d22ac8da1061c00e37d805a04080363bba1fa39f817206180062f683c26be4187340859a06141a72098eee24f819636889420079645061c8263bb814e4a3967e3c6a35a368893e5a0403700d97aa61c96960a383221b594ca65088f623a984288a985500dca8206180364644193848a559061c14e00e968d044ccaa8ed8845040c00e04489fa040417330c824d023c3e20f585e9016c08e016800e04bc67638391121baa24a26c85ce398405b0238676014800601698624d2934e3078c2e88e812b2cc8dce36d405b02386760038c2e30d817204b812a01641731ba909904bc00e3918c3630b8c1e023867604aa23a36d8b3104ad22a4da803a4d6408f0238006619979e2a2812e36e812a33d412f001986601498622a2808a6178eaa04ad176867812a956968904ac006031c46e52f408f031812a5ea4047070832a2a6a3e2065825a09c81b625d804626c89be1cc881a023880904aca7a57189fa2b290d2867a55a5a5811311b94c9031c0c6003403700d9729031ca820319226278812a462a2222b188d204b8dce374888605c95be165811105cc18202895b2505891256d412f37d869287b808a56b88fa56f412b2a0972a33d95be36e8089031ca8227e80c636e812790c8cf5044cc363bb8da1040cdf611b891a16b94c202894b9031c08a27e95064359b3e5ca9192053968e11b94c1022ceee0e0407b8da85d612a40533858051003c07a11b80520039702014800e0c8800661e807a03183b24a8808a5e1980a1608b3d031d62a025a312332857e1608b3a64881125e1407b014800e54c405301480c601e800e001812e04089f660583b24a892c24b1808a79f965659d85821af87022e490065be90c616680a61ce84665ac410304b800660596ed014c0c601e800e040846e4c6956219a89f6049857e16285825be965604496761af87de1c18ffe401900e3f690c6896a2220dc8bba2038052950412704d9561040c0c601e800e11b8101031c126759800e01e812604a80c6160945e521889a2e640c7031879627d96761b0816f29ea181031c006031a3e608896561998a41049c00e50c812a003807a049866a04d85825218c561f194a904dc66a290412b0038006547412701e800e21441030019616a2f96ed01ec10211b8079040c00e00198665a58222294807b532800f0409d66040846e040807a0038e7600186f283e838e27585525468a820028e96462a22254189fa50b411709e92be4aea27a19e8a1a0bf96ae03c81068d6a2de5b1410304a81264a88102045807a003800604d9652160816a02283c505aca82278a18104dc12a04992a204581022a0807a00380061208166160808a5c7412704a8116040800e049412b04a8116040807a0038006031813504ac116040800e51686c2120816a04a410300396920458a8201e800605997a6531808a0404167) (ReplayFast.packedGroup 6 0x5724023008800e123802e01b919a6cf972a87f986d00bd87e5a6931a5334023003802200b919256397ae5caa40645d86ba86c806d00bc03600b987661b8e8a37c885d00bd72a45d918286c90c68d7987e00b974500dc01e39d8a8200d987656f986e1b68df20e692a295c89f63b7a66500dca825ca8ac245da1b28d795ca60b839a95c402f27d9f7d008c02200e9191008c9fa0039506007d0d2435a1b26cfa35e5ca9875003c046001802e007800e4f493d600f915e585803600880535bb9dfa5dc403f00b801e00193d600380525858a1e09e803e00b801e001800e014961647c96ee5fd829a007800600b800e00d805258591f25bb8c8a6434053007800600b8036643858a01180965bb404700b801e001846e547403f682a9620ec83560aa86962878185007c00e00b8036011805200180560088eee37d9986101a64639f86ba017808a287869609e801e9499a3643ea5ce178835602f803e45781aa05092a900fc03e4c4882a961864a363854102fd2e24b98f19022c006555957a0509599017ceee37da6461ae998629984063408006015802239d81b2051859a555957a05c959a57e81a60c88a8a160864a5798a4e89040570088eee37d8006101a6462b786ba0158cfa4cb9451015c0061018ade3bb8df605c99862998d02051859a0698a8a0179dfa5a996d201596bd01cc8066a88e31017e31259240233bb8df61a4a3f60228c3603e90fa17880222098596951405727b80de1cd88d61d988060444053003891a011c00e00b8036011805200180565b9805e06f832239d86ca01c9191017c00658392a2545405739d805e162805601cc67e37d86ea01c86c20c884261c2828616c8ffd01cc6ea19f8df600192ae01c9555017c056001a3e6492924203140570018e1e0479669014c046003802e00d800601480565b99dfa5da40571628e7600180965928ca22a28eda2bf405300180524f196e64f080c633f9191014c056014800616280964aa80c5015c00633292ad014c58a00180963879669011ce76003802e00d800601191f25838ca22a28e96463901204a805256689ca55e40530038006011802e47c8a8a00d960e490924a0318cda56640470118e7600b803600180525da81be03889ee2a2866246486be1c090026cf8e960a7832a00187de09695160e7a3e1014c04600d802e11b86f216880e21628e7601486be193a4e22109e2e8068ffe28b83561748fee4cf8699014c0065c58a8a40b8859011cc5600b8036001805201187d246440470038df600b80362ad800619387064008c126cf80564f193c21cf89ee2a298ca545839e011405700d864e1c18ffe3fb800e1a4832a39d8ab61bc9e6a69383520d6858a2108ca228ba7de82086ae36e8ace16983fa17a40531af846e527402f00d800e014802e01580be1b0832204c805e8fd815245792ea33c8149054da260a188bd017d26249a805e5618cf210195a5050c86a88c413300d877602f40fb3bb8df61a48c3601790fa04c40bf00d800e014802e0158eee37d92c24b189e2017915e59585821019562595899e59d81721af828e5ac86fe037a375017ceee37d86920228c3601740572a08eee37d80fa05082f219181529498dba33d80be01541532a082f21918152120858210187fe55a41530228c3636e8192963414303e815206d85823bb8df6050816906dd53e49f928245741533bb8df61a4a3f60228c364869216017e1fa374a58e33b8ed601740fb2a089fa77b8aca01590d243a8dba8679012022a2162bf840658d4073287827a0aa80fa89e402f01c803600b86c20c8a47a1c2402f00b807206d80520038df600d92c24b195622788a7a287869609ea1821ae86be054967503ec0faa5841b7014800e00d82c627e80964b092c629ea0fe86090ea1af901259d8712031899d01cc02e014800e00da63a16296fa4fb93ea1ff8071054c2aa89ea96203180fb18f83b20d5874203e4073031919100bc036014800e00b807104bd43a96f963d01cc48201c8df62ad812e287869609e816a1ae86be06d82aa288994a18f85ce89ea96239883b20d584ae05441b71d1919104bc746556402f01c857e162858200b947e593957e0ec87fe287a27a464402f04b91928f9869249386ea00b412f04b92a21ff945504bc7fe55640732a089fa77b8aca43490d643aa19e6cf901288580721c486623aa92b64ac919259380c704b8c1e30ba23a03140732a089fa2b290d2867a2164359b3e77b857e3aa85824ac91921ba964e19f802f04ba24a01c8c2e00b4053003891a01481b611b952906dc05200d858a00391f204a81b656989e229e88c106dc9fa11b805200d858a29ea1821af94a9014c03600391f2014812b31580e1014c746464846e77b942900dc036014800604a81b633a986106dc12a00d800e37d8eee87e8a5e37d86963bb90fa00791f28fd8a1e09e8ab699181b21ae87920c2828606d91d645741b720a9292234994d06ccd0209e88260ec859a457a54a184a769)) (q (ReplayFast.packedGroup 6 0x43a8dba8678fee86c9b3e404a2361cf8c96002835a0d583c216680621b183de3ab851613f8cd20289a7224f81763678d9a0009c41018c59a325928e4a4968269c893e20b818a05d841632383f603d8f85002ca8202689fa001801e01595064359b3e88d8c961cf90ea40490d23fba19e39d812636e800e00284ee05d80a22a680923c08dfe19f913e0188d923618af626889a64528d2611740936788091028e61a5a086c62bf8e5202a811a1a996421918dfe169869e2d4409b0158a82007807e87fa61a551955e0f7833a37f867e15f858236e953e023c41e30da6161a785c618e407f1b18bc9015c2b239d8a82007800e001832a0ae805627ea50a1b990660d4835a0d5a5ee00a9506049805e4358dba3c09b3e88d807e142809a728407f32581d62ae807e17484920238176149a5866908a71023dc561469f2501fc1d61b982ba2ae808e025807e966409b1a885061429c821719c1d025c176152a58626e863d01fdc56237851a01f9f25013c4fe37a8dee07786a61e0832601340570ca8aba2a0801e003a50a02c835a59b8056017c2ba1b9a5ee94283560d4832a02c8dfe19f86869d8863e18d842a152842e14c85ce17185b68fc843604f871a4028099015d416666942d011c2822a680a1010c94a0434027341878e921401f001801e009990e003991e39e98661b1858a010805601197f63b9a145015c0060e697fe5bb4047001801e00998660ac80420aa867a09e800e64393d64f4991e672a27a0bf991628680da694831e629919e199a37a5dc86b609f80fe96a98d1010c026001801e619800e64786c639e990e58580425fd864e0c6a145010c026001801e0039866643858a58580965bb991e01799163c18055009c00e001801e0099912010986a162804664680be5bca4061ae8dc227a8a5a97a97f902fc0066059521011c00647c811e5bc404300380060078026644961a3c1986a010991a19a80c9010c00661a99122a28eaa45d918e867901288596f201097fa3428e21010c00661a99120aea4e21aea3ea0114027007800e00180263c180425b9985e02f990aa2f8292031960d02fc0062a2808a58380be031c3b254540bf682888a2639191022c3221b48e721f24043007802632c8006386968900fc29a0c889e61d9904e28f8f9a225a5c9009c01e001802600f91f29018bce642403f009801e47c839a099a50a07a8a8a00187728d797f293797d9009ce72007800e0018f06009985e58386c600f8e52642403f001985e0ca8e72396803e4644027001801e0108026001858a022833e22d906663c408b001858a022961215a97f1022d9ce0c740270ca802602c94bd017c66a0c74043001800e3c1801e3868041015c32a00f40430ca8006009803f1b980b20114027380979e45d86da147401f003801e009803e64a970a62086c20c8a29900fc026007803e9db96f900fc026007803a1b18e6a938403b9db9695009c0060038f06007802664a9882162803a58c839a0998622901403b007800e009988264a858a00e813664b403b27e801e0038026620992a16280063c18a7a86086ba4a586be0119811009c01e00998724fb93ea39e86c600e96220a891f26488de227d8a7a999952a01e81ce2df988500ec32a19c919202c9529009c0060038f06007803a0e6826690181a214e81ea009803d00ec01e39e803a0108056532894616286c658a861e6024057007803a01090665328946162833e640403f12e985500ec01e001800e3c1804200e803e1b9804500fd7aa1b1803d011c32a0ae8dfe19fa50a1a1839618f86360d5878a168854a17184f5010c39e9429a221ae803a00fd7aa569858a27e816d00cc8d2999401f00380062a0801e00c803e3c180460108055011c0060038f06007803e00c8a8201180570158ad687fa61a5bd40570158a8266686c60f7a212056405739c8fba61b40472a08dfe19f80462b580560f7833a36e8e5e8c689de54190d243590ea3fb9b3e404a2361c180562b5a61a556866213f964e2ea86a5015e61a5a3404701186c60f7a50a0e789f1011e816942403f00f8031010c67a1a28dba173833a1ae8a2100fce720104033007800e00187463c1987600f89e20118032589404783f90d243aa19e404a2162bf96fe1a1978100fc00e1d19876007992666796fe00f802297a962500fe2122e7402327d866a00840330168689008e31e541401f003801e0088032464803b8d7803713191a500cc01e00380221b18a82210402300887464649dee58991f21ff96fd008c02246499266018985008c0226e0972a162918e12090125c187021949679008ce762a0802200c980d008c0220a8931654d802f9a58985008ddee1af962e1948de61628755007c02200380063c1801e1bd848e00b8036066968d00dca8200d972a328869645d918a82da1b28888cc62be8cbe8d788a62b08c6e5e6a17e5e4402f12397ae1f99699007c00e00891f200b8036464801e83f40375ca917686c803a135402f61d803a) (ReplayFast.packedGroup 6 0x5a2808e2a2893e0ea405739c8aa600195565d883222a2917642c993a867a1b2200899a0df8eae9218bad012c01e000a212013800e001806e19f8dfe8fc806a005804a2a28e72001808e0228055023d8362479689012c67e37fa3f224f8e72012808701580832a28089015c006015404b0d680063599689005c59a39c8006005804a2a28076022964a5af866201fc5823098f3901dca8a60d968a033984901be8c61b1968901ac00656e955655e85825ff40575a980565924017686819624fa52a08f80ba9c68015015c66201d403f1b78e722a2803d012c92a3e081d2920847e1df813900fc29a37c8aa600f897d00ccc36013859600bc5e29d04023419802a017400b2348be2670400339d800e000800a008839a0ec802e54d822201b402f2a08069008c00e001800a3c08002008804a00b86f600c9b827a6402f0a89316533953600b94ad012c27a39d867a89e82fe2778a1a97a804a015806e0a4953501bcfba5c14057871987d012c27a4a880f204180564c6987e5e28582120402300380060028f0201280221bd80321b19e9900cc00e1bd80063c0848e7a64023012803200380060028f020008e762a0801e099a4061ae853a158806e278889e529a35e1128022466406f2a0806e46691a66cfa22288d8c9636788d29ce404b00c800a2a0804a01ac06a1b1a61a227945901aca829869441012e5ea000403300380060028f020008a8200c974a1bda61a4a8827a0b18a8201f86c6763804a19185d216f85da7d7a07282f806a091a5de3dc8f7a3e38fae9a18b6e1aaa35d012c2fe82180f2258804a192967101fd2a20f940332a0988a986827a19e82fe04180f20aaa5ae9d8a5be4a8811601280321b19a5219986a900cd2928b787f1002c00209e801e00391f200283b20d5803201f94620c894ce6e0a40e52b407f007800209e91f200283b20d5803228786960038dfea58819e51894ce120857e160948a016cc369d040332a0a61a00c943e1b6809900cca1e1a58dfea58807e00c89e20168e5d01fca8298686c60f7833a0218dba30d8af500cca8298689e283f8102435a70a8bd9b3e1cf9681002c00228791f2003a27a00280325188a8205994ad00cc00a000827a67182a600391f21a582fe0078106048805600c857e07f82261138722120807e60b4033003800209e91f267182a600286960bf810600781220158a1e96b92a2060a27a02080e600c808d020c00e000827a47c99c60a9800a1a582fe041801e04880564a88a1e89e8082023d7461ff9725020c00e000827a47c99c60a986960bf8106007a5ae0608a1e89e86f609b802600a8062934407f8d69845015d2ca4b396b68b7a35a5b3400b000869609ea5ae060800e47c8a1e89e86f62a0801e0028056986943d015c27a1a5a5ae2878a821b6a35e4668ff26cf8d0e88d8dba325888a39885ea16986a636284ee12f400b2a0a61a000801e00391f2287a27a1bd859a09e91f21a599c60a992a2012a5ae0608a1e89e805610f8009015d1f209e869627899c60a992a201282fe041a5ae060826e287a27a009802a018805602740633558a2a06b8109015c1062878a820f6997209d810a398823636e88d26858d0d012c2fe041812e49f92828d6a2de59040331d3a79611c40232349b3e012400b68da356179a5ad000c00e000800a00c802201589fa54190d2867a21605397ad015d69a77b9679008c00e000800a00c89fa39d8a82007950604990d24358dba8679b3e1cf8e9632580220c8828a88590f60db98461ae81a25339a72166819605d882e10da8d2323402300389fa54190ea404801e001969a5b38afe59686760138f025c1809219a80220d58bbd013c01e165867637f808d00cc00a0008e762a0801e00395ca5598482667857e16082f258b958a1918c3627887fe04995aa36e8dfe9d0869e1e6400b003801e000800a27e95064359b3e1cf80322a08e763a58c9643a90120ca8aba53392125408afe77b8a9a52294ae19d82ba94286e6017a5ee0d59536075809619a808100cc32a0e780b2072859a94a9b0e611400b003801e000943649e92720e781ca16680a61fb95f6252a35a578400339d8a820078002002a61a00c89fa54190d2435a1b26cfa35e88d873e59796661b18bfe0f78a9a3ab943e15f8cd224f819601540332a0a61a01f809a550400b0008e762a0801e00289fa541812643490d643a8dba3fba1b26cf90128d7a2361cf8b62326803201886c60f7a2a247291c201340630078a8239d800200289fa0498dba54190ea40490d286ca35e4359b3e1cf80325234057325887e366817630d887a105403327e839e4c581ca688859a00ca52a1ae8afe39497ce1a7971100cc1ca688859a113a52a1ae97964cd8df200c87ed002c00239d8a820078062002873e0159412026c9e29b440570e78055018c6c635040570729a22166820e94a86ba564923237c87ee2788031002d1760f49189000ce762a0801e00182b2015809a27ea61a541812643490d6))) (q (ReplayFast.packedGroup 6 0x80125c280161b08322501940258ca21677ea19e5e390d29fa98ee029822264b802a9039811005c00e002800262040130028002003953a003800a00098820ca9406500801e0e7974a58c80b216681ca02998121fb98ee193828e234821629f999683c400b000800a004a76e517401300280160008012007800e00183b24a8801a3c0859a00980b679285825e1402716692a20ec92c24b196565c080a639e86c619989f611990e22fe96b1006d2a20ec827a1a59a0a672a5be6e086f6274859a3e0801a78b85821c3401b59d96b227896de39e8a7a2388449002c0160008012007800e00191f2099a4063c0974a97a89e21ae953252a8e7a29e8652112800a4384017000803a0008e7a00491f2901987a1ae8de227d8a7a99994ca0a880024d9936a001807a0738b7e2369841004c002004801619c801a009a76e59d4027006801600080120098e7a1b18e529db9701009c01a0048002009802b00c801d009ca7a986899e02a401b004801619c80020068e7a1b18e52602a1d219894aa0129721006c32a0048016000821e007800e94280b20d6966e0178e7a1b18e5254c401700080169db9561005c0120008e7a00595a600da145005c32a00080b250c401300095c600497aa27e8a7a86da35d004c00200e80021b982ba8fa94c9000c01600080060038012007801a548827a4f693de0ec859a4a880a65dd8a36635846662a873600897fa5d28d0a19296f21bd82928068696646402319e9b660578f02815401b004800e0018002005961a006866a008a6822174023001a8be5bc832a02c9521006c012001800e000991a5488012001800e000961a00589ee2a293da4f7801e166801a008869217585be5dd9dfa5bc839e07081ca0cd803e1fba3ca63588d2252892a08a8caa62a98f6036873601c4023005800e001801200097fa193801e1668e7600898d600a96f21bda2160c880263e585ee63d402b0008006003801200598d632a801e16693da4f781ca01287ee28d894a80a98aa40280d1008c016003800600480025fe864e3428e764f693de0078196029839e5bc86f6133932e13e9c85006c01e00480060038002586859a00593de01796f277e977630d802e01340170048002003800661a4013001800200380160068012008801e3c081ee1b1951a4f393ca0ec92a25db858216680a6811846663386f6628867a1274023006800e0018016000806e00840130068006005800200a804200483c203a40130078002005800e001801a00a8e7201086c6914919a6cf8f3a4698e3a3fc8de23c0859a01183560769b7a394868e5668646199955655e841e0c88376905a25e07781a20a185a613b84fe13e856e18ea24a73080123818559011c0b64ab92aa02996bd010c0065ba8082584402b00198625a2911a56e401b006a4061ae889e0008016001801a5d29519008ce72001832e618401b0008016001801a008816239c86c63949425008c046006c0060058002007801a008a212673883d008c39e39c80064f293ce88497f28d780a6466a96e633401b0ca8006618800620f80b236040170058002008804200683b20018029006c00e00880421bd8016001800201b801e09e869696b8006015801a00ac0ae0c8a965006c27a1a5a5ae287a54a06799ca0a9826e16692a296f8026041a2fe00a801a1bea085006e5be166a5ae2878006018801a398a2de042827636e8a8a3589b6210397b282997c5015ce722a980064d1979e5a2a35e0c88a8a4668ff26cf80c2077873e3a587ba44f8c62055817e607404337f80161a58a1e09ea9620679a0a0ec80060008022010945200197fe89785a61a08cf9010c0065a2a25e6628a8a169917679787b9008d1f2005c0220058002015804239c80062c540570058047000806500fc32a0118a9a17585be0d983360639201008c016007800200f802201080060209451010c006509403f0008016007800e001934e56e805e2a283c201b968a0c8a5323e58ff26cf81de13b84e9005c01639c8002007800e001859a010804a1bd802600f8056396808259a403f00a859a1a48c3603b800656e968a5e7984a27b803e607909201a80a5012c01e166869230d80ee4c5832a0e781c2072872a0ab869e8f285e6178822a0d984da03d8a461518179010c01e0058002001804201280562b7a31259a964a1608569015d59a90b9555012c01e00080160108e7200195ba01a801e0008006166800e1bd802600a8075010c59a00193160e781c268881ca0a189d20ab86ba113a52a3e0804a01080062b78e720159a6e15a919a1609b3e1cf975d015c0065c5807e5f14043166934a5e79836612a3ca37c84d2010981d012ce7256e959a11595e5005c04a178801e166805a0078002884804a36e8006003806e1788dd237382b219f805616680060058b022528c32035801a17da3ca3668c960108e8e01a9176463998a4048afe5924043252859a01081b9006c3da00640774d280a601d401739c8016021806b0d68006) (ReplayFast.packedGroup 3 0x1800e000800a647801200596ee007801a271401f0019916605951d006c012000800600280165bb986609e800e6479b6600a83b233e97fd005c0120008006003800a647986639e91f297a991607697f5004c002001800e002991e61986c639e93d6007961600480165fd805e00a8051005c006000800a6199616003991e39e8e59004c006619991e3949915002c002003800a54e8002003800a00580125c29406500801e001859a006827a0ec92a2029978e63b846633c858263098121cd8021006c01e003800a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z634:=zu 12 0 [14,28,44] (by decide)
  have Z637:=zu 12 0 [8,28,44] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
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
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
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
  have Z1188:=zu 22 1 [20,30,6] (by decide)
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
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1237:=zu 23 1 [22,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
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
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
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
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2073:=zl 39 0 [38,37,47,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2243:=zu 43 0 [42,41,47] (by decide)
  have Z2244:=zu 43 0 [42,41,35] (by decide)
  have Z2245:=zu 43 0 [42,41,59] (by decide)
  have Z2246:=zu 43 0 [42,41,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2330:=zu 45 0 [44,47,41] (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2335:=zu 45 0 [44,41,61] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3115:=zu 60 0 [61,44,28] (by decide)
  have Z3121:=zu 60 0 [62,44,28] (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  intro h8 h16 h22 h29 h42 h64 h78 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u93 := (R u29 (m.sepC 28 (by decide)) 29)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u96 := (R u94 (R u90 (R u78 (zu 29 1 [31,25,13] (by decide)) 78) 90) 94)
  have u106 := (R u42 (m.sepC 41 (by decide)) 42)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u41 := (R u45 (R u43 (R u42 (zu 40 0 [41,42,44] (by decide)) 42) 43) 45)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34426 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 31 1 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z932 u86 86),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1890,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1890,Z1890⟩,⟨Z2650,(zp false [5,17,23] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z176,(zb 51 1 (by decide)),Z176,Z176⟩,⟨(R u22 Z1101 22),(R (zp true [7,37,62] [] 0 0 (by decide)) u8 8),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R Z2073 u8 8),(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨(R u87 Z2822 87),(zp false [6,18,23] [] 0 0 (by decide)),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z386,(R (zp true [7,59] [16] 1 0 (by decide)) u8 8),Z386,Z386⟩,⟨Z1371,(zp true [11,38,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk43.2.1.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z613,(zp true [26,35] [32] 0 1 (by decide)),Z613,Z613⟩,⟨(R (R Z1647 u30 30) u64 64),(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R (R Z3313 u96 96) u126 126),(zp false [17,18,54] [] 0 0 (by decide)),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 35 3 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z991,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u96 96),Z991,Z991⟩,⟨Z1962,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1962,Z1962⟩,⟨Z2675,(zp false [5,20,30] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨Z193,(zb 55 4 (by decide)),Z193,Z193⟩,⟨(R u87 Z1184 87),(zp true [11,14,26] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2092,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z2092,Z2092⟩,⟨(R Z2864 u64 64),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z406,(zp true [11,47] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1412,(zp true [14,19,37] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [23,63] [40] 1 0 (by decide)) u64 64),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3087,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1754,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3352,(zp false [17,23,57] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 39 1 (by decide)),(zp false [27,30,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1007,(R (zp true [7,19,59] [] 0 0 (by decide)) u8 8),Z1007,Z1007⟩,⟨Z1994,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1994,Z1994⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(zb 61 2 (by decide)),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u22 Z1212 22),(zp true [11,19,59] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨bk43.1.2.2.2.2.2,(zp false [6,17] [46] 0 1 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z2882,(zp false [9,23,39] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [14,19] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1447,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1447,Z1447⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z764,(zp true [35,59] [32] 0 1 (by decide)),Z764,Z764⟩,⟨Z1833,(zp true [19,55,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3433,(zp false [18,20,23] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 44 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1031,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u96 96),Z1031,Z1031⟩,⟨Z2044,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2044,Z2044⟩,⟨(R Z2783 u86 86),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z331,(R (zp true [7,26] [16] 0 0 (by decide)) u8 8),Z331,Z331⟩,⟨(R u90 Z1337 90),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R u42 Z2958 42),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z559,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z559,Z559⟩,⟨(R u29 Z1575 29),(zp true [14,37,55] [] 0 0 (by decide)),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R Z2456 u64 64),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3241,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3241,Z3241⟩⟩,⟨⟨(R Z828 u96 96),(zp true [47,55] [16] 1 0 (by decide)),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1870,(zp true [26,35,62] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.2.2.1,(zp false [5,9,39] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3501,(zp false [18,53,54] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 31 5 (by decide)),(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),(R u1 Z18 1)⟩,⟨(R Z959 u23 23),(R (zp true [7,11,26] [] 0 0 (by decide)) u8 8),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨bk109.1.1.2.1.1,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2654,(zp false [5,17,51] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z181,(zb 51 5 (by decide)),Z181,Z181⟩,⟨(R u22 Z1108 22),(R (zp true [7,38,62] [] 0 0 (by decide)) u8 8),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2079,(zp true [47,55,62] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R u87 Z2833 87),(zp false [6,20,51] [] 0 0 (by decide)),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z392,(R (zp true [7,62] [32] 0 1 (by decide)) u8 8),Z392,Z392⟩,⟨Z1391,(zp true [11,47,59] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.2.1.2.2.1.2,(zp false [18,30] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3047,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩⟩,⟨⟨Z617,(zp true [26,47] [32] 0 1 (by decide)),Z617,Z617⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(zp true [19,26,37] [] 0 0 (by decide)),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3317,(zp false [17,20,30] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 37 0 (by decide)),(zp false [23,33,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨Z995,(R (zp true [7,14,47] [] 0 0 (by decide)) u8 8),Z995,Z995⟩,⟨Z1968,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1968,Z1968⟩,⟨Z2679,(zp false [5,20,54] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 59 0 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨(R u87 Z1190 87),(zp true [11,14,38] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2096,(zp false [5,20] [46] 0 1 (by decide)),Z2096,Z2096⟩,⟨Z2868,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z2868,Z2868⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [11,55] [32] 0 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1420,(zp true [14,19,59] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk109.2.1.1.2.1,(zp false [27,30] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3098,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (zp true [31,55] [16] 0 0 (by decide)) u96 96),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R Z1779 u106 106),(zp true [19,35,47] [] 0 0 (by decide)),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2522,(zp false [3,24,39] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3359,(R (zp false [17,27,63] [] 0 0 (by decide)) u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 1 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1017,(R (zp true [7,26,35] [] 0 0 (by decide)) u8 8),Z1017,Z1017⟩,⟨Z2006,(zp true [35,37,62] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2731,(zp false [5,27,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u78 Z284 78),(zb 62 0 (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u87 Z1233 87),(zp true [11,26,37] [] 0 0 (by decide)),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨bk43.2.1.1.1.2.1,(zp false [6,53] [46] 0 1 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨Z2886,(zp false [9,39,53] [] 0 0 (by decide)),Z2886,Z2886⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u90 Z1454 90),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,5,18] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R (R Z3181 u30 30) u64 64),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z775,(zp true [37,47] [32] 0 1 (by decide)),Z775,Z775⟩,⟨Z1847,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1847,Z1847⟩,⟨bk113.2.1.1.1.1,(zp false [5,6,9] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3460,(zp false [18,23,51] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 0 (by decide)),(zp false [33,53,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1035,(R (zp true [7,35,37] [] 0 0 (by decide)) u8 8),Z1035,Z1035⟩,⟨Z2049,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨Z2787,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z336 87),(R (R (zp true [7,31] [16] 0 0 (by decide)) u8 8) u96 96),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u94 (R u90 Z1344 90) 94),(zp true [11,35,38] [] 0 0 (by decide)),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u90 Z2987 90),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z579,(R (zp true [19,31] [16] 1 0 (by decide)) u96 96),Z579,Z579⟩,⟨Z1582,(zp true [14,38,47] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R (R Z2460 u16 16) u64 64),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3250,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z3250,Z3250⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1877,(R (zp true [26,37,61] [] 0 0 (by decide)) u126 126),Z1877,Z1877⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3555,(zp false [20,23,33] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 33 2 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u87 Z969 87),(R (zp true [7,11,38] [] 0 0 (by decide)) u8 8),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1939,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1939,Z1939⟩,⟨Z2665,(zp false [5,18,20] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z185,(zb 54 2 (by decide)),Z185,Z185⟩,⟨(R u87 Z1176 87),(R (zp true [7,47,62] [] 0 0 (by decide)) u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2083,(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),Z2083,Z2083⟩,⟨Z2843,(zp false [6,23,53] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z397,(zp true [11,26] [32] 0 1 (by decide)),Z397,Z397⟩,⟨Z1397,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1397,Z1397⟩,⟨bk45.1.2.2.2.2.2,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R Z3074 u64 64),(R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [19,26,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3322,(zp false [17,20,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 37 4 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z999,(R (zp true [7,14,62] [] 0 0 (by decide)) u8 8),Z999,Z999⟩,⟨Z1982,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z1982,Z1982⟩,⟨bk49.2.2.1.1.1,(zp false [5,23,30] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 59 3 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u87 Z1194 87),(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2874,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2874,Z2874⟩⟩,⟨⟨(R u42 Z474 42),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1430,(zp true [14,26,35] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [27,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3102,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1784,(zp true [19,37,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3384,(zp false [17,39,51] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 5 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u64 64),bk1.2.1.2.1.2.2⟩,⟨Z1021,(R (zp true [7,26,55] [] 0 0 (by decide)) u8 8),Z1021,Z1021⟩,⟨Z2018,(zp true [35,47,59] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u22 Z2749 22),(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z300,(zb 62 3 (by decide)),Z300,Z300⟩,⟨(R (R Z1253 u86 86) u96 96),(zp true [11,26,59] [] 0 0 (by decide)),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨bk107.1.2.2.2.2.1,(zp false [9,23] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2891,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2891,Z2891⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [14,38] [16] 1 0 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u29 Z1477 29),(zp true [14,35,38] [] 0 0 (by decide)),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3211,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1856,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1856,Z1856⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3465,(zp false [18,27,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 47 4 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R Z162 u8 8)⟩,⟨Z1039,(R (zp true [7,35,59] [] 0 0 (by decide)) u8 8),Z1039,Z1039⟩,⟨Z2054,(zp true [37,55,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R Z2810 u23 23),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z343 87),(R (zp true [7,37] [16] 1 0 (by decide)) u8 8),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u94 (R u90 Z1351 90) 94),(zp true [11,35,62] [] 0 0 (by decide)),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u43 (R u42 Z2243 42) 43),(R (R (zp false [15,63] [46] 0 1 (by decide)) u16 16) u64 64),(R u43 (R u42 Z2243 42) 43),(R u43 (R u42 Z2243 42) 43)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z589,(zp true [19,47] [16] 1 0 (by decide)),Z589,Z589⟩,⟨Z1591,(zp true [14,38,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2480,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2480,Z2480⟩,⟨Z3261,(R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [55,59] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1882,(zp true [26,38,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2628,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩,⟨Z3578,(zp false [20,23,57] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 34 1 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u87 Z981 87),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1950,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1950,Z1950⟩,⟨Z2671,(zp false [5,18,53] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z189,(zb 55 1 (by decide)),Z189,Z189⟩,⟨(R u87 Z1180 87),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2088,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z2088,Z2088⟩,⟨Z2852,(zp false [6,39,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨Z402,(zp true [11,37] [16] 1 0 (by decide)),Z402,Z402⟩,⟨Z1408,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1408,Z1408⟩,⟨bk45.1.2.1.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3078 u64 64),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1731,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3328,(zp false [17,23,39] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 38 2 (by decide)),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.1⟩,⟨Z1003,(R (zp true [7,19,37] [] 0 0 (by decide)) u8 8),Z1003,Z1003⟩,⟨Z1990,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1990,Z1990⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,23,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(m.conC 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u87 Z1198 87),(zp true [11,19,35] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u42 (R Z2176 u41 41) 42),(zp false [5,53] [46] 0 1 (by decide)),(R u42 (R Z2176 u41 41) 42),(R u42 (R Z2176 u41 41) 42)⟩,⟨Z2878,(zp false [9,18,53] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [11,62] [16] 1 0 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1437 u26 26),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2328 109),(zp false [39,53] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z747 u16 16),(zp true [35,37] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1807,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1807,Z1807⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,33,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3412,(zp false [17,53,54] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 42 3 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk1.2.1.1.2.2.1⟩,⟨Z1026,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u96 96),Z1026,Z1026⟩,⟨Z2026,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),Z2026,Z2026⟩,⟨Z2763,(zp false [5,39,53] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(zp true [38] [16,32] 0 1 (by decide)),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u90 Z1283 90),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [14,55] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R (R u29 Z1490 29) u30 30),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,6,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R Z3236 u64 64),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u78 Z814 78),(zp true [38,55] [32] 0 1 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1862,(zp true [26,35,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.1.1.2.2,(zp false [5,6,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,⟨Z3495,(zp false [18,39,51] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z172,(zb 48 2 (by decide)),Z172,Z172⟩,⟨(R (R Z1093 u86 86) u93 93),(R (zp true [7,37,47] [] 0 0 (by decide)) u8 8),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2061,(zp true [38,47,59] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R u87 Z2817 87),(zp false [6,17,23] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z380,(R (zp true [7,47] [32] 0 0 (by decide)) u8 8),Z380,Z380⟩,⟨Z1361,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1361,Z1361⟩,⟨bk43.2.1.2.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z605,(zp true [19,62] [32] 0 1 (by decide)),Z605,Z605⟩,⟨(R u87 Z1618 87),(zp true [14,47,62] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨Z2484,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Z2484,Z2484⟩,⟨Z3296,(zp false [17,18,27] [] 0 0 (by decide)),Z3296,Z3296⟩⟩,⟨⟨(R Z907 u26 26),(zp true [55,62] [16] 1 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1886,(zp true [26,47,59] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2646,(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),Z2646,Z2646⟩,⟨Z3591,(R (zp false [20,27,63] [] 0 0 (by decide)) u64 64),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 31 2 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z936,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z936,Z936⟩,⟨bk45.1.1.2.2.1,(zp true [26,55,62] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2651,(zp false [5,17,27] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z178,(zb 51 2 (by decide)),Z178,Z178⟩,⟨(R u22 Z1102 22),(R (zp true [7,38,47] [] 0 0 (by decide)) u8 8),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2074 u8 8),(zp true [38,59,62] [] 0 0 (by decide)),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R u87 Z2823 87),(zp false [6,18,51] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z387,(R (zp true [7,59] [32] 0 1 (by decide)) u8 8),Z387,Z387⟩,⟨Z1383,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1383,Z1383⟩,⟨bk43.2.2.1.1.1,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z614,(zp true [26,37] [32] 0 1 (by decide)),Z614,Z614⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(zp true [14,59,62] [] 0 0 (by decide)),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R (R Z3314 u96 96) u126 126),(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 4 (by decide)),(R (zp false [23,30,63] [] 0 0 (by decide)) u64 64),(R u65 Z34 65)⟩,⟨Z992,(R (zp true [7,14,35] [] 0 0 (by decide)) u8 8),Z992,Z992⟩,⟨Z1964,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1964,Z1964⟩,⟨Z2676,(zp false [5,20,33] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨Z194,(zb 57 1 (by decide)),Z194,Z194⟩,⟨(R u87 Z1185 87),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2093,(zp false [5,6] [46] 0 1 (by decide)),Z2093,Z2093⟩,⟨(R Z2865 u64 64),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [11,47] [32] 0 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1413,(zp true [14,19,38] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk109.1.2.2.2.1,(R (zp false [23,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3089,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3089,Z3089⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),(R (zp true [31,47] [16] 0 0 (by decide)) u96 96),(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1769,(R (zp true [19,31,62] [] 0 0 (by decide)) u96 96),Z1769,Z1769⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3353,(R (zp false [17,23,63] [] 0 0 (by decide)) u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 39 2 (by decide)),(R (zp false [27,30,63] [] 0 0 (by decide)) u64 64),bk65.1.2.1.2.2.2⟩,⟨Z1008,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u126 126),Z1008,Z1008⟩,⟨Z1995,(zp true [35,37,38] [] 0 0 (by decide)),Z1995,Z1995⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,27,30] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z275 78),(zb 61 3 (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u22 Z1214 22),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,20] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2883,(zp false [9,23,53] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨Z512,(zp true [14,26] [16] 1 0 (by decide)),Z512,Z512⟩,⟨Z1448,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1448,Z1448⟩,⟨(R u45 (R u42 Z2334 42) 45),(zp false [3,5,6] [] 0 0 (by decide)),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨(R (R Z3153 u93 93) u126 126),(R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z772,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z772,Z772⟩,⟨Z1837,(R (zp true [19,59,61] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3434,(zp false [18,20,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 44 2 (by decide)),(zp false [33,39,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1032,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u8 8) u96 96),Z1032,Z1032⟩,⟨Z2046,(zp true [37,38,55] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R (R Z2784 u86 86) u126 126),(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z332 87),(R (zp true [7,26] [16] 1 0 (by decide)) u8 8),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u42 Z2963 42),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u42 Z2963 42),(R u42 Z2963 42)⟩⟩,⟨⟨Z565,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z565,Z565⟩,⟨(R u29 Z1576 29),(zp true [14,37,59] [] 0 0 (by decide)),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R Z2457 u16 16),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3242,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z3242,Z3242⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [47,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1873,(zp true [26,37,47] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3505,(zp false [20,23,24] [] 0 0 (by decide)),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.conC 11 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z960,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u96 96),Z960,Z960⟩,⟨bk109.1.1.2.2.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2659,(zp false [5,17,53] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z182,(zb 53 1 (by decide)),Z182,Z182⟩,⟨(R u22 Z1111 22),(R (zp true [7,47,55] [] 0 0 (by decide)) u8 8),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2080,(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),Z2080,Z2080⟩,⟨Z2834,(zp false [6,23,27] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z394,(zp true [11,14] [16] 1 0 (by decide)),Z394,Z394⟩,⟨Z1393,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1393,Z1393⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3052,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩,⟨⟨Z618,(zp true [26,55] [16] 1 0 (by decide)),Z618,Z618⟩,⟨Z1678,(zp true [19,26,47] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk113.1.1.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3319,(zp false [17,20,39] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 1 (by decide)),(R (zp false [23,33,63] [] 0 0 (by decide)) u64 64),bk1.1.2.1.1.2.2⟩,⟨Z996,(R (zp true [7,14,55] [] 0 0 (by decide)) u8 8),Z996,Z996⟩,⟨Z1969,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1969,Z1969⟩,⟨Z2680,(R (zp false [5,20,63] [] 0 0 (by decide)) u64 64),Z2680,Z2680⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 59 1 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u87 Z1191 87),(zp true [11,14,47] [] 0 0 (by decide)),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2098,(zp false [5,23] [40] 1 0 (by decide)),Z2098,Z2098⟩,⟨Z2871,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z2871,Z2871⟩⟩,⟨⟨Z455,(zp true [11,55] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1421,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1421,Z1421⟩,⟨bk109.2.1.1.2.2.2,(zp false [27,33] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3099,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z3099,Z3099⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1780,(zp true [19,35,55] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,27,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3373,(zp false [17,30,39] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 2 (by decide)),(zp false [27,51,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1018,(R (zp true [7,26,37] [] 0 0 (by decide)) u8 8),Z1018,Z1018⟩,⟨Z2012,(zp true [35,38,55] [] 0 0 (by decide)),Z2012,Z2012⟩,⟨Z2734,(zp false [5,27,54] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z288 78),(m.conC 6 (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u87 Z1234 87),(zp true [11,26,38] [] 0 0 (by decide)),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2887,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),Z2887,Z2887⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [14,35] [16] 1 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R u90 Z1455 90),(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,5,20] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z776,(zp true [37,55] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1849,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1849,Z1849⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3462,(zp false [18,23,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,(zb 47 1 (by decide)),(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z139⟩,⟨Z1036,(R (zp true [7,35,38] [] 0 0 (by decide)) u8 8),Z1036,Z1036⟩,⟨Z2050,(zp true [37,47,62] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2795,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z340 87),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u94 (R u90 Z1345 90) 94),(zp true [11,35,55] [] 0 0 (by decide)),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R Z2993 u106 106) u126 126),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [19,31] [32] 0 1 (by decide)) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1584 29),(zp true [14,38,55] [] 0 0 (by decide)),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2475,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z2475,Z2475⟩,⟨Z3252,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z3252,Z3252⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1878,(zp true [26,37,62] [] 0 0 (by decide)),Z1878,Z1878⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3561,(zp false [20,23,39] [] 0 0 (by decide)),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 3 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z970,(R (zp true [7,11,47] [] 0 0 (by decide)) u8 8),Z970,Z970⟩,⟨Z1943,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1943,Z1943⟩,⟨Z2666,(zp false [5,18,23] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z186,(m.conC 3 (by decide)),Z186,Z186⟩,⟨(R u87 Z1177 87),(R (zp true [7,55,59] [] 0 0 (by decide)) u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2084,(zp true [55,59,62] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨Z2844,(zp false [6,27,51] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z398,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z398,Z398⟩,⟨Z1400,(zp true [11,55,62] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨bk45.1.2.2.2.1,(zp false [23,27] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3075 u64 64),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3323,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 37 5 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z1000,(R (zp true [7,19,26] [] 0 0 (by decide)) u8 8),Z1000,Z1000⟩,⟨Z1984,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),Z1984,Z1984⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,23,33] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 59 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u87 Z1195 87),(zp true [11,14,62] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2875,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2875,Z2875⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [11,61] [32] 0 0 (by decide)) u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1431,(zp true [14,26,37] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk109.1.2.1.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3103,(R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64),Z3103,Z3103⟩⟩,⟨⟨(R u78 Z719 78),(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3385,(zp false [17,39,53] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 0 (by decide)),(zp false [30,33,53] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1022,(R (zp true [7,26,59] [] 0 0 (by decide)) u8 8),Z1022,Z1022⟩,⟨Z2020,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨(R u22 Z2750 22),(zp false [5,33,53] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z318,(zb 62 4 (by decide)),Z318,Z318⟩,⟨Z1254,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1254,Z1254⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R u29 Z1487 29) u30 30),(zp true [14,35,47] [] 0 0 (by decide)),(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨(R Z3232 u64 64),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z808,(zp true [37,62] [16] 1 0 (by decide)),Z808,Z808⟩,⟨Z1858,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1858,Z1858⟩,⟨bk49.2.1.2.1.1,(zp false [5,6,33] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3467,(R (zp false [18,27,63] [] 0 0 (by decide)) u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(m.conC 10 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R Z163 u8 8)⟩,⟨Z1040,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u126 126),Z1040,Z1040⟩,⟨Z2055,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),Z2055,Z2055⟩,⟨(R Z2811 u23 23),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z344,(R (zp true [7,37] [32] 0 1 (by decide)) u8 8),Z344,Z344⟩,⟨(R u94 (R u90 Z1352 90) 94),(zp true [11,37,47] [] 0 0 (by decide)),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u43 (R u42 Z2244 42) 43),(zp false [17,18] [46] 0 1 (by decide)),(R u43 (R u42 Z2244 42) 43),(R u43 (R u42 Z2244 42) 43)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z590 u16 16),(zp true [19,47] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1615 87),(zp true [14,47,55] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2481,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2481,Z2481⟩,⟨Z3262,(R (R (zp false [15,57,63] [] 0 0 (by decide)) u16 16) u64 64),Z3262,Z3262⟩⟩,⟨⟨Z883,(zp true [55,59] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1883,(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),Z1883,Z1883⟩,⟨Z2633,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z2633,Z2633⟩,⟨Z3581,(R (zp false [20,23,63] [] 0 0 (by decide)) u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 35 0 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u64 64),bk65.1.1.2.2.2.1⟩,⟨Z986,(R (zp true [7,11,62] [] 0 0 (by decide)) u8 8),Z986,Z986⟩,⟨Z1955,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z1955,Z1955⟩,⟨Z2672,(zp false [5,18,54] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨Z190,(zb 55 2 (by decide)),Z190,Z190⟩,⟨(R u87 Z1181 87),(R (zp true [7,59,62] [] 0 0 (by decide)) u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2089,(zp false [3,30] [46] 0 1 (by decide)),Z2089,Z2089⟩,⟨Z2853,(zp false [6,51,53] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨Z403,(zp true [11,37] [32] 0 1 (by decide)),Z403,Z403⟩,⟨Z1409,(zp true [14,19,26] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk45.1.2.1.2.1,(zp false [23,51] [46] 0 1 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3080,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z3080,Z3080⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u42 Z1742 42),(R (zp true [19,31,47] [] 0 0 (by decide)) u96 96),(R u42 Z1742 42),(R u42 Z1742 42)⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,20,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3337,(zp false [17,23,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 38 3 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1004,(R (zp true [7,19,38] [] 0 0 (by decide)) u8 8),Z1004,Z1004⟩,⟨Z1991,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z1991,Z1991⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 61 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u87 Z1199 87),(zp true [11,19,38] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u42 (R Z2177 u41 41) 42),(zp false [5,54] [46] 0 1 (by decide)),(R u42 (R Z2177 u41 41) 42),(R u42 (R Z2177 u41 41) 42)⟩,⟨Z2879,(zp false [9,20,23] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z496 78),(zp true [11,62] [32] 0 0 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1441 90),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨Z2329,(zp false [53,57] [46] 0 1 (by decide)),Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),(zp true [35,38] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨bk107.1.1.2.1.2.2,(zp true [19,47,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3413,(zp false [17,53,57] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 42 4 (by decide)),(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),bk1.2.1.1.1.2.2⟩,⟨Z1027,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u96 96),Z1027,Z1027⟩,⟨Z2032,(zp true [35,55,62] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2772,(zp false [5,39,54] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z328,(R (zp true [7,11] [32] 0 1 (by decide)) u8 8),Z328,Z328⟩,⟨(R u90 Z1284 90),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2942,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [14,55] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R u29 Z1491 29) u30 30),(zp true [14,35,62] [] 0 0 (by decide)),(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3237,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u78 Z816 78),(zp true [38,59] [32] 0 1 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1863,(zp true [26,35,55] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3496,(zp false [18,39,53] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z173,(zb 48 4 (by decide)),Z173,Z173⟩,⟨(R u22 Z1096 22),(R (zp true [7,37,55] [] 0 0 (by decide)) u8 8),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2063,(zp true [38,47,62] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2818,(zp false [6,17,30] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z382,(R (zp true [7,47] [32] 0 1 (by decide)) u8 8),Z382,Z382⟩,⟨Z1362,(zp true [11,37,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.2.1.2.2.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z608,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z608,Z608⟩,⟨(R (R Z1621 u93 93) u96 96),(zp true [14,55,59] [] 0 0 (by decide)),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨Z2485,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Z2485,Z2485⟩,⟨Z3298,(zp false [17,18,39] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨(R u90 Z923 90),(zp true [55,62] [32] 0 1 (by decide)),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1887,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),Z1887,Z1887⟩,⟨Z2647,(R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2647,Z2647⟩,⟨Z3595,(zp false [20,30,53] [] 0 0 (by decide)),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 31 3 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨(R Z957 u23 23),(R (zp true [7,11,14] [] 0 0 (by decide)) u8 8),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2652,(zp false [5,17,30] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z179,(zb 51 3 (by decide)),Z179,Z179⟩,⟨(R u22 Z1105 22),(R (zp true [7,38,59] [] 0 0 (by decide)) u8 8),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2076,(zp true [47,55,59] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R u87 Z2828 87),(zp false [6,18,53] [] 0 0 (by decide)),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z389,(R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u126 126),Z389,Z389⟩,⟨Z1385,(zp true [11,38,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.2.2.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z615,(zp true [26,38] [32] 0 1 (by decide)),Z615,Z615⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨bk49.1.1.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨(R Z3315 u96 96),(zp false [17,20,23] [] 0 0 (by decide)),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨Z35,(zb 36 1 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),Z35⟩,⟨Z993,(R (zp true [7,14,37] [] 0 0 (by decide)) u8 8),Z993,Z993⟩,⟨Z1965,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),Z1965,Z1965⟩,⟨Z2677,(zp false [5,20,39] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 57 3 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u87 Z1186 87),(zp true [11,14,35] [] 0 0 (by decide)),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2094,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2094,Z2094⟩,⟨(R Z2866 u64 64),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨bk1.2.2.2.1.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk1.2.2.2.1.2.2,bk1.2.2.2.1.2.2⟩,⟨Z1418,(zp true [14,19,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk109.2.1.1.1.1,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3095,(R (R (zp false [15,23,63] [] 0 0 (by decide)) u16 16) u64 64),Z3095,Z3095⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1776,(zp true [19,35,37] [] 0 0 (by decide)),Z1776,Z1776⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,23,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3355,(zp false [17,27,51] [] 0 0 (by decide)),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 39 5 (by decide)),(zp false [27,33,51] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z1009,(R (zp true [7,19,62] [] 0 0 (by decide)) u8 8),Z1009,Z1009⟩,⟨Z1996,(zp true [35,37,55] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,27,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z277,(zb 61 4 (by decide)),Z277,Z277⟩,⟨(R u22 Z1216 22),(zp true [11,19,62] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨bk43.2.1.1.1.1,(zp false [6,23] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2884,(zp false [9,27,53] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1449,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1449,Z1449⟩,⟨(R u45 (R u42 Z2335 42) 45),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨(R Z3179 u64 64),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z773,(zp true [35,62] [32] 0 1 (by decide)),Z773,Z773⟩,⟨Z1840,(zp true [19,59,62] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.1.2.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3437,(zp false [18,23,27] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 44 4 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1033,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u96 96) u126 126),Z1033,Z1033⟩,⟨Z2047,(zp true [37,47,55] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R (R Z2785 u86 86) u126 126),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z334 87),(R (zp true [7,26] [32] 0 0 (by decide)) u8 8),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z2968 u26 26),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z567,(zp true [14,62] [16] 1 0 (by decide)),Z567,Z567⟩,⟨Z1578,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1578,Z1578⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3244,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z3244,Z3244⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [47,59] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1875,(zp true [26,37,55] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.1,(zp false [5,9,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3506,(zp false [20,23,27] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 0 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z962 u23 23),(R (zp true [7,11,35] [] 0 0 (by decide)) u8 8),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨bk109.1.1.2.1.2,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2662,(zp false [5,17,54] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z183,(zb 54 0 (by decide)),Z183,Z183⟩,⟨(R u22 Z1114 22),(R (zp true [7,47,59] [] 0 0 (by decide)) u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2081,(zp true [47,59,62] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2840,(zp false [6,23,33] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z395,(zp true [11,14] [32] 0 1 (by decide)),Z395,Z395⟩,⟨Z1394,(zp true [11,47,62] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,23] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3067,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [26,55] [32] 0 1 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [19,26,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3320,(zp false [17,20,53] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 37 2 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z997,(R (zp true [7,14,59] [] 0 0 (by decide)) u8 8),Z997,Z997⟩,⟨Z1973,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1973,Z1973⟩,⟨Z2681,(zp false [5,23,24] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 59 2 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u87 Z1192 87),(zp true [11,14,55] [] 0 0 (by decide)),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2099,(zp false [5,23] [46] 0 1 (by decide)),Z2099,Z2099⟩,⟨Z2872,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2872,Z2872⟩⟩,⟨⟨Z459,(zp true [11,59] [32] 0 0 (by decide)),Z459,Z459⟩,⟨Z1422,(zp true [14,19,62] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk109.2.1.1.1.2,(zp false [27,51] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3100,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3100,Z3100⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨(R Z1781 u106 106),(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,27,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3375,(zp false [17,30,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,(zb 41 3 (by decide)),(zp false [27,51,54] [] 0 0 (by decide)),Z87⟩,⟨Z1019,(R (zp true [7,26,38] [] 0 0 (by decide)) u8 8),Z1019,Z1019⟩,⟨Z2015,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z2015,Z2015⟩,⟨(R u22 Z2743 22),(R (zp false [5,27,63] [] 0 0 (by decide)) u64 64),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R u78 Z291 78),(zb 62 1 (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u87 Z1237 87),(zp true [11,26,47] [] 0 0 (by decide)),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2889,(zp false [9,53,54] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1459,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1459,Z1459⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,5,23] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R Z3183 u30 30),(R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u78 Z804 78),(zp true [37,59] [32] 0 1 (by decide)),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1850,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1850,Z1850⟩,⟨bk113.1.2.1.2.1,(zp false [5,6,18] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3463,(R (zp false [18,23,63] [] 0 0 (by decide)) u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,(zb 47 2 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),Z141⟩,⟨Z1037,(R (zp true [7,35,47] [] 0 0 (by decide)) u8 8),Z1037,Z1037⟩,⟨Z2051,(zp true [37,55,59] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2801,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2801,Z2801⟩⟩,⟨⟨Z341,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u96 96),Z341,Z341⟩,⟨(R u94 (R u90 Z1346 90) 94),(zp true [11,35,59] [] 0 0 (by decide)),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u107 Z2241 107),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),(zp true [19,37] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1585 29),(zp true [14,38,59] [] 0 0 (by decide)),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨Z2478,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z2478,Z2478⟩,⟨Z3258,(R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [47,62] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1879,(zp true [26,38,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3572,(zp false [20,23,51] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 4 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u87 Z979 87),(R (zp true [7,11,55] [] 0 0 (by decide)) u8 8),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1944,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1944,Z1944⟩,⟨Z2668,(zp false [5,18,33] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z187,(zb 54 5 (by decide)),Z187,Z187⟩,⟨(R u87 Z1178 87),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2085,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z2085,Z2085⟩,⟨Z2846,(zp false [6,27,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨Z400,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z400,Z400⟩,⟨Z1401,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1401,Z1401⟩,⟨bk45.2.1.1.1.1,(zp false [23,30] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3076,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [26,62] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3325,(zp false [17,23,27] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 38 0 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1001,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u96 96),Z1001,Z1001⟩,⟨Z1985,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z1985,Z1985⟩,⟨bk49.2.2.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 59 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u87 Z1196 87),(zp true [11,19,26] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,39] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2876,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1432,(zp true [14,26,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.1.2.1.1.2,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3104,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z3104,Z3104⟩⟩,⟨⟨Z724,(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),Z724,Z724⟩,⟨bk43.1.1.2.2.1.2,(zp true [19,47,55] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3388,(zp false [17,51,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 42 1 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.1⟩,⟨Z1024,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u126 126),Z1024,Z1024⟩,⟨Z2021,(zp true [35,47,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u22 Z2754 22),(zp false [5,33,54] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(zb 62 5 (by decide)),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u29 Z1266 29),(zp true [11,26,62] [] 0 0 (by decide)),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,47] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R u29 Z1488 29) u30 30),(zp true [14,35,55] [] 0 0 (by decide)),(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,5,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R Z3234 u64 64),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z810,(zp true [37,62] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1859,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1859,Z1859⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,6,51] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3488,(zp false [18,30,39] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 47 5 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),(R Z164 u8 8)⟩,⟨Z1041,(R (zp true [7,35,62] [] 0 0 (by decide)) u8 8),Z1041,Z1041⟩,⟨Z2057,(zp true [37,59,62] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨(R Z2812 u23 23),(zp false [6,17,18] [] 0 0 (by decide)),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u87 Z346 87),(R (zp true [7,38] [32] 0 1 (by decide)) u8 8),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1357 90),(zp true [11,37,55] [] 0 0 (by decide)),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 (R u42 Z2245 42) 43),(zp false [17,20] [46] 0 1 (by decide)),(R u43 (R u42 Z2245 42) 43),(R u43 (R u42 Z2245 42) 43)⟩,⟨bk43.2.2.2.1.1,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u87 Z1616 87),(zp true [14,47,59] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨Z2482,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),Z2482,Z2482⟩,⟨Z3263,(zp false [17,18,20] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u22 Z895 22),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R u22 Z895 22),(R u22 Z895 22)⟩,⟨Z1884,(zp true [26,38,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2639,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),Z2639,Z2639⟩,⟨Z3585,(zp false [20,27,51] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 35 1 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z989,(R (zp true [7,14,19] [] 0 0 (by decide)) u8 8),Z989,Z989⟩,⟨Z1956,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1956,Z1956⟩,⟨Z2673,(zp false [5,20,23] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z191,(zb 55 3 (by decide)),Z191,Z191⟩,⟨(R u87 Z1182 87),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2090,(zp false [3,39] [40] 1 0 (by decide)),Z2090,Z2090⟩,⟨(R Z2861 u64 64),(zp false [6,53,54] [] 0 0 (by decide)),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z404,(zp true [11,38] [32] 0 1 (by decide)),Z404,Z404⟩,⟨Z1410,(R (zp true [14,19,31] [] 0 0 (by decide)) u96 96),Z1410,Z1410⟩,⟨bk45.2.1.1.2.2.2,(zp false [23,53] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3083,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3083,Z3083⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u42 Z1746 42),(R (zp true [19,31,55] [] 0 0 (by decide)) u96 96),(R u42 Z1746 42),(R u42 Z1746 42)⟩,⟨bk113.1.2.1.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3339,(zp false [17,23,53] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 38 4 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1005,(R (zp true [7,19,47] [] 0 0 (by decide)) u8 8),Z1005,Z1005⟩,⟨Z1992,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z1992,Z1992⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,23,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z244,(zb 61 1 (by decide)),Z244,Z244⟩,⟨(R u87 Z1200 87),(zp true [11,19,47] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u42 (R Z2178 u41 41) 42),(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),(R u42 (R Z2178 u41 41) 42),(R u42 (R Z2178 u41 41) 42)⟩,⟨Z2880,(zp false [9,20,53] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [11,62] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1442 90),(zp true [14,26,62] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z749 u16 16),(zp true [35,47] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨bk107.1.1.2.2.1.1,(zp true [19,55,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3417,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 42 5 (by decide)),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk65.2.1.2.1.2.2⟩,⟨Z1028,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u96 96),Z1028,Z1028⟩,⟨Z2041,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z2041,Z2041⟩,⟨(R Z2781 u126 126),(zp false [5,51,54] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z329 87),(R (zp true [7,14] [32] 0 1 (by decide)) u8 8),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1306 u93 93),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2946,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,59] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1572,(zp true [14,37,38] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,6,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3238,(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),Z3238,Z3238⟩⟩,⟨⟨(R u78 Z818 78),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1866,(zp true [26,35,59] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.1.1.1.1,(zp false [5,9,20] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3498,(zp false [18,51,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z174,(zb 48 5 (by decide)),Z174,Z174⟩,⟨(R u22 Z1098 22),(R (zp true [7,37,59] [] 0 0 (by decide)) u8 8),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2066,(zp true [38,55,59] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨(R u87 Z2820 87),(zp false [6,17,51] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z383,(R (zp true [7,55] [16] 1 0 (by decide)) u8 8),Z383,Z383⟩,⟨Z1364,(zp true [11,38,47] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨bk43.2.1.2.2.1.2,(zp false [17,30] [46] 0 1 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [15,18,63] [] 0 0 (by decide)) u16 16) u64 64),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z611,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z611,Z611⟩,⟨Z1630,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1630,Z1630⟩,⟨Z2486,(R (R (zp false [3,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2486,Z2486⟩,⟨Z3307,(zp false [17,18,51] [] 0 0 (by decide)),Z3307,Z3307⟩⟩,⟨⟨(R u90 Z924 90),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1888,(zp true [26,47,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2648,(zp false [5,17,18] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3613,(zp false [20,33,53] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 31 4 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R Z958 u23 23),(R (zp true [7,11,19] [] 0 0 (by decide)) u8 8),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1913,(zp true [26,59,62] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨Z2653,(zp false [5,17,39] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z180,(zb 51 4 (by decide)),Z180,Z180⟩,⟨(R u22 Z1107 22),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u126 126),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2077,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z2077,Z2077⟩,⟨(R u87 Z2831 87),(zp false [6,20,23] [] 0 0 (by decide)),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z391,(R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u126 126),Z391,Z391⟩,⟨Z1388,(zp true [11,47,55] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.2.1.2.2.2.2,(zp false [18,27] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z616,(zp true [26,47] [16] 1 0 (by decide)),Z616,Z616⟩,⟨(R (R Z1650 u16 16) u64 64),(R (zp true [19,26,31] [] 0 0 (by decide)) u96 96),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨bk49.1.1.1.2.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk49.1.1.1.2.2.2,bk49.1.1.1.2.2.2⟩,⟨(R (R Z3316 u96 96) u126 126),(zp false [17,20,27] [] 0 0 (by decide)),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 36 2 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z994,(R (zp true [7,14,38] [] 0 0 (by decide)) u8 8),Z994,Z994⟩,⟨Z1966,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),Z1966,Z1966⟩,⟨Z2678,(zp false [5,20,53] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u87 Z1188 87),(zp true [11,14,37] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2095,(zp false [5,17] [46] 0 1 (by decide)),Z2095,Z2095⟩,⟨Z2867,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2867,Z2867⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [11,55] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1419,(zp true [14,19,55] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk109.1.2.2.1.2,(zp false [27,30] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3096,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),Z3096,Z3096⟩⟩,⟨⟨(R u78 Z708 78),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1778 u106 106),(zp true [19,35,38] [] 0 0 (by decide)),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2521 113),(R (zp false [3,23,63] [] 0 0 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3357,(zp false [17,27,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 41 0 (by decide)),(zp false [27,39,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1016,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u96 96),Z1016,Z1016⟩,⟨Z2000,(zp true [35,37,59] [] 0 0 (by decide)),Z2000,Z2000⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,27,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z282 78),(zb 61 5 (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1219,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1219,Z1219⟩,⟨bk43.1.2.2.2.1.1,(zp false [6,30] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2885,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),Z2885,Z2885⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u90 Z1453 90),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R (R Z3180 u30 30) u64 64),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z774,(zp true [37,38] [32] 0 1 (by decide)),Z774,Z774⟩,⟨Z1841,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,53,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3439,(zp false [18,23,39] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 4 (by decide)),(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.1.2.1⟩,⟨Z1034,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u96 96),Z1034,Z1034⟩,⟨Z2048,(zp true [37,47,59] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [6,9,53] [] 0 0 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z335,(R (zp true [7,26] [32] 0 1 (by decide)) u8 8),Z335,Z335⟩,⟨(R u94 (R u90 Z1340 90) 94),(zp true [11,35,37] [] 0 0 (by decide)),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u90 Z2976 90),(R (R (zp false [15,17,63] [] 0 0 (by decide)) u16 16) u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z568,(zp true [14,62] [32] 0 1 (by decide)),Z568,Z568⟩,⟨Z1579,(zp true [14,37,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R (R Z2459 u16 16) u64 64),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3246,(R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [47,59] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1876,(zp true [26,37,59] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3553,(zp false [20,23,30] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 33 1 (by decide)),(zp false [23,27,33] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u87 Z967 87),(R (zp true [7,11,37] [] 0 0 (by decide)) u8 8),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2663,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z2663,Z2663⟩⟩,⟨⟨Z184,(zb 54 1 (by decide)),Z184,Z184⟩,⟨(R u87 Z1175 87),(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2082,(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),Z2082,Z2082⟩,⟨Z2841,(zp false [6,23,39] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z396,(zp true [11,19] [32] 0 1 (by decide)),Z396,Z396⟩,⟨Z1395,(zp true [11,55,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.2.2.1.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R Z3073 u64 64),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [26,59] [32] 0 1 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,26,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3321,(zp false [17,20,54] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 37 3 (by decide)),(zp false [23,39,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨Z998,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u126 126),Z998,Z998⟩,⟨Z1976,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),Z1976,Z1976⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,23,27] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.conC 8 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u87 Z1193 87),(zp true [11,14,59] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2100,(zp false [5,27] [46] 0 1 (by decide)),Z2100,Z2100⟩,⟨Z2873,(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u42 Z463 42),(zp true [11,59] [32] 0 1 (by decide)),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1423,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1423,Z1423⟩,⟨bk109.1.2.2.1.1,(zp false [27,53] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3101,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3101,Z3101⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R Z1782 u106 106),(zp true [19,37,47] [] 0 0 (by decide)),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3382,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,(zb 41 4 (by decide)),(zp false [27,53,54] [] 0 0 (by decide)),Z88⟩,⟨Z1020,(R (zp true [7,26,47] [] 0 0 (by decide)) u8 8),Z1020,Z1020⟩,⟨Z2017,(zp true [35,38,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2748,(zp false [5,30,53] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨(R Z296 u86 86),(zb 62 2 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1246,(zp true [11,26,55] [] 0 0 (by decide)),Z1246,Z1246⟩,⟨(R u43 (R Z2225 u41 41) 43),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u43 (R Z2225 u41 41) 43),(R u43 (R Z2225 u41 41) 43)⟩,⟨Z2890,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2890,Z2890⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1464 u96 96),(zp true [14,35,37] [] 0 0 (by decide)),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,5,27] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [37,61] [16] 1 0 (by decide)) u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1853,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1853,Z1853⟩,⟨Z2575,(zp false [5,6,20] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3464,(zp false [18,27,51] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z161,(zb 47 3 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),Z161⟩,⟨Z1038,(R (zp true [7,35,55] [] 0 0 (by decide)) u8 8),Z1038,Z1038⟩,⟨Z2052,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z2052,Z2052⟩,⟨(R Z2809 u23 23),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u87 Z342 87),(R (zp true [7,35] [32] 0 1 (by decide)) u8 8),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨Z2242,(R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64),Z2242,Z2242⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R Z588 u16 16),(zp true [19,38] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1588 29),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2479,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,⟨Z3260,(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),Z3260,Z3260⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [47,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1881,(zp true [26,38,55] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2626,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩,⟨Z3575,(zp false [20,23,53] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 33 5 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u87 Z980 87),(R (zp true [7,11,59] [] 0 0 (by decide)) u8 8),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1949,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1949,Z1949⟩,⟨Z2669,(zp false [5,18,39] [] 0 0 (by decide)),Z2669,Z2669⟩⟩,⟨⟨Z188,(zb 55 0 (by decide)),Z188,Z188⟩,⟨(R u87 Z1179 87),(R (zp true [7,55,62] [] 0 0 (by decide)) u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2086,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z2086,Z2086⟩,⟨Z2847,(zp false [6,33,53] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z401,(zp true [11,35] [32] 0 1 (by decide)),Z401,Z401⟩,⟨Z1407,(zp true [11,59,62] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk45.1.2.2.1.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3077 u64 64),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,31,37] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3327,(zp false [17,23,30] [] 0 0 (by decide)),Z3327,Z3327⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 38 1 (by decide)),(R (zp false [23,53,63] [] 0 0 (by decide)) u64 64),bk1.1.2.2.2.1.1⟩,⟨Z1002,(R (zp true [7,19,35] [] 0 0 (by decide)) u8 8),Z1002,Z1002⟩,⟨Z1988,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z1988,Z1988⟩,⟨bk113.2.2.1.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u87 Z1197 87),(R (zp true [11,19,31] [] 0 0 (by decide)) u96 96),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u42 Z2175 42),(zp false [5,51] [46] 0 1 (by decide)),(R u42 Z2175 42),(R u42 Z2175 42)⟩,⟨Z2877,(R (R (zp false [9,15,63] [] 0 0 (by decide)) u16 16) u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u90 Z488 90),(zp true [11,62] [16] 0 0 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1433,(zp true [14,26,55] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk109.2.1.2.1.1,(zp false [33,57] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3105,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨bk43.1.1.2.2.2.1,(zp true [19,47,59] [] 0 0 (by decide)),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3390,(zp false [17,51,54] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 42 2 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1025,(R (zp true [7,26,62] [] 0 0 (by decide)) u8 8),Z1025,Z1025⟩,⟨Z2025,(zp true [35,55,59] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2755,(zp false [5,39,51] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(zp true [14] [16,32] 0 1 (by decide)),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R Z1278 u26 26),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [14,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R u29 Z1489 29) u30 30),(zp true [14,35,59] [] 0 0 (by decide)),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R Z3235 u64 64),(R (R (zp false [15,33,63] [] 0 0 (by decide)) u16 16) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z812,(zp true [38,47] [32] 0 1 (by decide)),Z812,Z812⟩,⟨Z1861,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1861,Z1861⟩,⟨bk49.2.1.1.2.1,(zp false [5,6,53] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩,⟨Z3493,(zp false [18,33,53] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z165,(zb 48 1 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),Z165⟩,⟨Z1042,(R (zp true [7,37,38] [] 0 0 (by decide)) u8 8),Z1042,Z1042⟩,⟨Z2060,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2060,Z2060⟩,⟨Z2815,(zp false [6,17,20] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z348,(R (zp true [7,47] [16] 0 0 (by decide)) u8 8),Z348,Z348⟩,⟨Z1360,(zp true [11,37,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u43 (R u42 Z2246 42) 43),(zp false [17,23] [40] 1 0 (by decide)),(R u43 (R u42 Z2246 42) 43),(R u43 (R u42 Z2246 42) 43)⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨Z599,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z599,Z599⟩,⟨Z1617,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨Z2483,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Z2483,Z2483⟩,⟨Z3295,(zp false [17,18,23] [] 0 0 (by decide)),Z3295,Z3295⟩⟩,⟨⟨(R u22 Z896 22),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨Z1885,(zp true [26,47,55] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2645,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2645,Z2645⟩,⟨Z3589,(zp false [20,27,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 2 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z990,(R (zp true [7,14,26] [] 0 0 (by decide)) u8 8),Z990,Z990⟩,⟨Z1959,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1959,Z1959⟩,⟨Z2674,(zp false [5,20,27] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z192,(m.conC 9 (by decide)),Z192,Z192⟩,⟨(R u87 Z1183 87),(zp true [11,14,19] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2091,(zp false [3,39] [46] 0 1 (by decide)),Z2091,Z2091⟩,⟨Z2863,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2863,Z2863⟩⟩,⟨⟨Z405,(zp true [11,47] [16] 0 0 (by decide)),Z405,Z405⟩,⟨Z1411,(zp true [14,19,35] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u45 (R Z2312 u41 41) 45),(zp false [23,57] [46] 0 1 (by decide)),(R u45 (R Z2312 u41 41) 45),(R u45 (R Z2312 u41 41) 45)⟩,⟨Z3085,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3085,Z3085⟩⟩,⟨⟨(R u78 Z699 78),(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u42 Z1749 42),(R (zp true [19,31,59] [] 0 0 (by decide)) u96 96),(R u42 Z1749 42),(R u42 Z1749 42)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3351,(zp false [17,23,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 39 0 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1006,(R (zp true [7,19,55] [] 0 0 (by decide)) u8 8),Z1006,Z1006⟩,⟨Z1993,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1993,Z1993⟩,⟨bk113.2.2.2.1.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z247,(m.conC 7 (by decide)),Z247,Z247⟩,⟨Z1201,(zp true [11,19,55] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R u42 (R Z2179 u41 41) 42),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u42 (R Z2179 u41 41) 42),(R u42 (R Z2179 u41 41) 42)⟩,⟨Z2881,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u90 Z499 90),(zp true [14,19] [16] 1 0 (by decide)),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1443 90),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.2.2.1.1.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z750,(zp true [35,55] [32] 0 1 (by decide)),Z750,Z750⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3432,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 44 0 (by decide)),(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),bk65.2.1.1.2.2.2⟩,⟨Z1030,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u96 96),Z1030,Z1030⟩,⟨Z2043,(zp true [35,59,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [5,53,54] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z330,(R (zp true [7,19] [32] 0 1 (by decide)) u8 8),Z330,Z330⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨bk107.1.2.2.1.1,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u42 Z2952 42),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u29 Z1573 29),(zp true [14,37,47] [] 0 0 (by decide)),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨Z2435,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,⟨Z3239,(R (R (zp false [15,39,63] [] 0 0 (by decide)) u16 16) u64 64),Z3239,Z3239⟩⟩,⟨⟨Z821,(zp true [38,62] [32] 0 1 (by decide)),Z821,Z821⟩,⟨Z1867,(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),Z1867,Z1867⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,9,23] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3500,(zp false [18,51,54] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z175,(zb 51 0 (by decide)),Z175,Z175⟩,⟨(R u22 Z1099 22),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R Z2072 u8 8),(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2821,(zp false [6,17,53] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨Z385,(R (zp true [7,55] [32] 0 1 (by decide)) u8 8),Z385,Z385⟩,⟨Z1365,(zp true [11,38,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.1.2.2.2,(zp false [17,33] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z612,(zp true [26,35] [16] 1 0 (by decide)),Z612,Z612⟩,⟨(R (R Z1646 u16 16) u30 30),(zp true [14,55,62] [] 0 0 (by decide)),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R (R Z3312 u96 96) u126 126),(zp false [17,18,53] [] 0 0 (by decide)),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨(R u90 Z929 90),(zp true [59,62] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1889,(zp true [26,55,59] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2649,(zp false [5,17,20] [] 0 0 (by decide)),Z2649,Z2649⟩,⟨Z3614,(zp false [20,39,51] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
