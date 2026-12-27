import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s19974 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 139646432968728) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55531042086981) (lf 1080973869248479296) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574799) (lf 828755793951522858) (lf 69826572574799) (lf 69826572574799)) (lf 3252619)) (node (node (lf 1466531) (lf 138546787123230) (lf 1466531) (lf 1466531)) (node (lf 62127843434569) (lf 1144052852273938508) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664461525) (lf 140753461166140) (lf 139104664461525) (lf 139104664461525)) (lf 116561319460894)) (node (node (lf 61026049810447) (lf 837769590141796398) (lf 61026049810447) (lf 61026049810447)) (node (lf 1007691) (lf 14160461872) (lf 1007691) (lf 1007691)) (lf 140754468946164) (lf 5100797987)) (node (node (lf 12416639145) (lf 7600959378354602573878) (lf 12416639145) (lf 12416639145)) (node (lf 16577798375) (lf 101159096745992) (lf 16577798375) (lf 16577798375)) (lf 3326247) (lf 138551552344160))) (node (node (node (lf 13356032135) (lf 1135020364117164056) (lf 13356032135) (lf 13356032135)) (node (lf 1646665) (lf 131948912312384) (lf 1646665) (lf 1646665)) (node (lf 1144046262788374734) (lf 1153051258388316202) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3408255)) (node (node (lf 1035927981061849222) (lf 1117024657037197342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1098997070630109380) (lf 116009885581320) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 16712130791) (lf 109964249595950)) (node (node (lf 63225878470707) (lf 1135009369000722478) (lf 63225878470707) (lf 63225878470707)) (node (lf 778319) (lf 116010825416760) (lf 778319) (lf 778319)) (lf 9445881521099733975230) (lf 138546787123235)) (node (node (lf 68723839311931) (lf 8855392018564662329398) (lf 68723839311931) (lf 68723839311931)) (node (lf 108807751488355205487591464) (lf 93461709930516) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391803) (lf 138546786844696))) (node (node (node (lf 46730922074117) (lf 900812289282998302) (lf 46730922074117) (lf 46730922074117)) (node (lf 127557845983428) (lf 8855365006862502707272) (lf 127557845983428) (lf 127557845983428)) (node (lf 13577312604388730732592) (lf 140750642249776) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 107214866432024)) (node (node (lf 57727649128457) (lf 819747497601056808) (lf 57727649128457) (lf 57727649128457)) (node (lf 1777815) (lf 1004396186398179364) (lf 1777815) (lf 1777815)) (lf 141303956185273) (lf 107214598144054)) (node (node (lf 16376021156) (lf 1135017065582231598) (lf 16376021156) (lf 16376021156)) (node (lf 1925351) (lf 17181696060) (lf 1925351) (lf 1925351)) (lf 3285391) (lf 1080973869248479299)) (node (node (lf 69823216705591) (lf 102261024358458) (lf 69823216705591) (lf 69823216705591)) (node (lf 136904835670185) (lf 1153014974101405732) (lf 136904835670185) (lf 136904835670185)) (lf 3457359) (lf 6442827800))) (node (node (node (lf 10330573028832560988180) (lf 1080963973643681822) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 61028331806735) (lf 9372062992111659581512) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727329415253) (lf 1044936275599687736) (lf 68727329415253) (lf 68727329415253)) (lf 13087014936)) (node (node (lf 7315267627) (lf 1144006672785080360) (lf 7315267627) (lf 7315267627)) (node (lf 6510288969) (lf 122606955397162) (lf 6510288969) (lf 6510288969)) (lf 16980599019) (lf 102265520750650)) (node (node (lf 9076653869361651925158) (lf 7822257256844736544822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778560549) (lf 93461709930504) (lf 6778560549) (lf 6778560549)) (lf 3293461) (lf 954876383787122766)) (node (node (lf 11806208975238779568176) (lf 1144016568389828666) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1941613) (lf 8707908128071660404772) (lf 1941613) (lf 1941613)) (lf 3162467) (lf 102259682131992)))) (node (node (node (node (lf 106663500726406) (lf 109957605818392) (lf 106663500726406) (lf 106663500726406)) (node (lf 116561655931074) (lf 116553870311488) (lf 116561655931074) (lf 116561655931074)) (node (lf 69826438324271) (lf 93463857561642) (lf 69826438324271) (lf 69826438324271)) (lf 3449251)) (node (node (lf 125355601207458) (lf 954873077803057182) (lf 125355601207458) (lf 125355601207458)) (node (lf 62128917192781) (lf 9298239993616737894484) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023543) (lf 1153049061109858372) (lf 2023543) (lf 2023543)) (lf 138549404860446)) (node (node (lf 3288719401) (lf 954863182198259758) (lf 3288719401) (lf 3288719401)) (node (lf 2056415) (lf 122608700391472) (lf 2056415) (lf 2056415)) (lf 2089087) (lf 113262784528448)) (node (node (lf 136351858475176) (lf 9150485880549023481910) (lf 136351858475176) (lf 136351858475176)) (node (lf 16040911047) (lf 127550328635400) (lf 16040911047) (lf 16040911047)) (lf 3162419) (lf 1117024662070427760))) (node (node (node (lf 9740061028098481635332) (lf 131948912312344) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 44535120437257) (lf 1117024657037197376) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856946281) (lf 1062950674377408560) (lf 62129856946281) (lf 62129856946281)) (lf 3539327)) (node (node (lf 57727112241189) (lf 837761893560336424) (lf 57727112241189) (lf 57727112241189)) (node (lf 729159) (lf 14965768200) (lf 729159) (lf 729159)) (lf 17114783975) (lf 13087014958)) (node (node (lf 12282388627) (lf 113254932676654) (lf 12282388627) (lf 12282388627)) (node (lf 2089183) (lf 140751649833016) (lf 2089183) (lf 2089183)) (lf 141304359002361) (lf 139648916504640)) (node (node (lf 35738356244535) (lf 1116992771199860790) (lf 35738356244535) (lf 35738356244535)) (node (lf 132506789404841) (lf 4026925076) (lf 132506789404841) (lf 132506789404841)) (lf 3408193) (lf 92364077334552))) (node (node (node (lf 1237015) (lf 1144006672784883742) (lf 1237015) (lf 1237015)) (node (lf 5167996939) (lf 954873078608461896) (lf 5167996939) (lf 5167996939)) (node (lf 141303419347177) (lf 17180524592) (lf 141303419347177) (lf 141303419347177)) (lf 109962102112280)) (node (node (lf 128105521160357) (lf 9371765736944066543656) (lf 128105521160357) (lf 128105521160357)) (node (lf 1827015) (lf 116009483075620) (lf 1827015) (lf 1827015)) (lf 9187586568371679461560) (lf 1080963973643681827)) (node (node (lf 34638441930791) (lf 131948912148526) (lf 34638441930791) (lf 34638441930791)) (node (lf 1925315) (lf 116011630723140) (lf 1925315) (lf 1925315)) (lf 3547567) (lf 1135017068199903304)) (node (node (lf 34638307647519) (lf 1144016568389730362) (lf 34638307647519) (lf 34638307647519)) (node (lf 9150634525732254580904) (lf 90165322580004) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359063) (lf 837769590141796376))) (node (node (node (lf 3959676955) (lf 102258876825630) (lf 3959676955) (lf 3959676955)) (node (lf 100948774286038799349235726) (lf 1080977167783411788) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329300565) (lf 1062957271447273532) (lf 68727329300565) (lf 68727329300565)) (lf 138551552344088)) (node (node (lf 4094042149) (lf 900812290893873192) (lf 4094042149) (lf 4094042149)) (node (lf 5973286937) (lf 122606955495466) (lf 5973286937) (lf 5973286937)) (lf 17114816699) (lf 102265520914490)) (node (node (lf 1515577) (lf 9297996782744185028662) (lf 1515577) (lf 1515577)) (node (lf 15638241445) (lf 882798990016725000) (lf 15638241445) (lf 15638241445)) (lf 3522841) (lf 1144027568137027662)) (node (node (lf 1441187618913452080) (lf 9298113878533520130106) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8389533805) (lf 91264834306086) (lf 8389533805) (lf 8389533805)) (lf 3211625) (lf 1080966172666970136)))) (node (node (node (node (lf 4630683653) (lf 1144024264971190296) (lf 4630683653) (lf 4630683653)) (node (lf 1630279) (lf 138546787221568) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 7231979454286396899370) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3219847)) (node (node (lf 88858040197222780681601030) (lf 1135017065582231582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1745107) (lf 1135039055815114848) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 140753326932048) (lf 8121147447) (lf 8121147447)) (lf 900827139132686376)) (node (node (lf 62126769446959) (lf 1144014369366392878) (lf 62126769446959) (lf 62126769446959)) (node (lf 137453853360330) (lf 129756532932656) (lf 137453853360330) (lf 137453853360330)) (lf 14093884494345342271550) (lf 6442975267)) (node (node (lf 94905178124557991190806554) (lf 100062001201206) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1908841) (lf 1062957271447273480) (lf 1908841) (lf 1908841)) (lf 3359031) (lf 1135043458626453624))) (node (node (node (lf 43432789794827) (lf 1117024657037197336) (lf 43432789794827) (lf 43432789794827)) (node (lf 99135164195684672269221896) (lf 1144052852273938496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856913457) (lf 127550328635440) (lf 62129856913457) (lf 62129856913457)) (lf 92369915805720)) (node (node (lf 31339370061861) (lf 92365419561000) (lf 31339370061861) (lf 31339370061861)) (node (lf 974919) (lf 122607894986766) (lf 974919) (lf 974919)) (lf 66528306077753) (lf 139651063988270)) (node (node (lf 102816619585683) (lf 138546787123246) (lf 102816619585683) (lf 102816619585683)) (node (lf 1585320401457348688) (lf 14160625724) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304291885304) (lf 927851485340483656)) (node (node (lf 35738356211759) (lf 9298239977124063477814) (lf 35738356211759) (lf 35738356211759)) (node (lf 136905372803301) (lf 129749620490260) (lf 136905372803301) (lf 136905372803301)) (lf 3522881) (lf 1134999473395925016))) (node (node (node (lf 2080563207) (lf 109955994992670) (lf 2080563207) (lf 2080563207)) (node (lf 59928820162629) (lf 1080973869248675912) (lf 59928820162629) (lf 59928820162629)) (node (lf 140753663541484) (lf 1099008059235991600) (lf 140753663541484) (lf 140753663541484)) (lf 5100822552)) (node (node (lf 3959808043) (lf 8855274917277769089064) (lf 3959808043) (lf 3959808043)) (node (lf 1630359) (lf 1062965521542905892) (lf 1630359) (lf 1630359)) (lf 8523849851) (lf 1144014369366392867)) (node (node (lf 93696104730989123407757334) (lf 138546787385390) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8929278100447367282850) (lf 4026646536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260681) (lf 1144024269602144328)) (node (node (lf 12819316918) (lf 900822186498523194) (lf 12819316918) (lf 12819316918)) (node (lf 16846266603) (lf 882795691481989156) (lf 16846266603) (lf 16846266603)) (lf 3318163) (lf 954863182198259736))) (node (node (node (lf 86441664369572064459407374) (lf 1116994970222805022) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 122059683872966) (lf 1135023662652096588) (lf 122059683872966) (lf 122059683872966)) (node (lf 16712114419) (lf 129749620490300) (lf 16712114419) (lf 16712114419)) (lf 100066497314846)) (node (node (lf 1351139265060618276) (lf 927833888658145320) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 16711885001) (lf 122606955659306) (lf 16711885001) (lf 16711885001)) (lf 68727329366077) (lf 1080966172667043898)) (node (node (lf 66524279136281) (lf 927841584031465526) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443547845) (lf 140748897206280) (lf 16443547845) (lf 16443547845)) (lf 3473695) (lf 1135023667417153620)) (node (node (lf 614467) (lf 1144016568389992506) (lf 614467) (lf 614467)) (node (lf 139104396091627) (lf 828755793683021866) (lf 139104396091627) (lf 139104396091627)) (lf 3342703) (lf 109955995140120)))) (node (node (node (node (lf 2617319431) (lf 136347495530520) (lf 2617319431) (lf 2617319431)) (node (lf 15503794375) (lf 1144027563506122816) (lf 15503794375) (lf 15503794375)) (node (lf 140203773485263) (lf 1153029268155433002) (lf 140203773485263) (lf 140203773485263)) (lf 3506557)) (node (node (lf 127005875314855) (lf 138546787221534) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135043605) (lf 9298276037806919712880) (lf 64327135043605) (lf 64327135043605)) (lf 8523800631) (lf 102265520603182)) (node (node (lf 62126769446953) (lf 927843783054671918) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241820749) (lf 17181696048) (lf 6241820749) (lf 6241820749)) (lf 141304358887615) (lf 131948912050211)) (node (node (lf 137451705688242) (lf 1144014369366573110) (lf 137451705688242) (lf 137451705688242)) (node (lf 62129453998121) (lf 1062939679260966926) (lf 62129453998121) (lf 62129453998121)) (lf 3178809) (lf 109955994861592))) (node (node (node (lf 9961593105863866925062) (lf 1144052852273938456) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1044953874296258756) (lf 1080973869248512072) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722499121) (lf 1062953972912341040) (lf 62129722499121) (lf 62129722499121)) (lf 107214597963800)) (node (node (lf 57728185999397) (lf 819747495453573160) (lf 57728185999397) (lf 57728185999397)) (node (lf 1777875) (lf 116009885581332) (lf 1777875) (lf 1777875)) (lf 13872496543862660726840) (lf 100060054945846)) (node (node (lf 16443187365) (lf 954873077803057198) (lf 16443187365) (lf 16443187365)) (node (lf 1892581) (lf 129757338239036) (lf 1892581) (lf 1892581)) (lf 3162371) (lf 954873085252239432)) (node (node (lf 69823350956079) (lf 900822184887844922) (lf 69823350956079) (lf 69823350956079)) (node (lf 128108474212521) (lf 7010528450110397169700) (lf 128108474212521) (lf 128108474212521)) (lf 3342661) (lf 4295344152))) (node (node (node (lf 100065692762246) (lf 100059853537310) (lf 100065692762246) (lf 100065692762246)) (node (lf 12249124504285802504266) (lf 9150666034429723279432) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9224480056519836713138) (lf 140749836877880) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 116553869975576)) (node (node (lf 128655344099490) (lf 92365419708456) (lf 128655344099490) (lf 128655344099490)) (node (lf 6510288981) (lf 122606687060006) (lf 6510288981) (lf 6510288981)) (lf 8523833451) (lf 102265520652346)) (node (node (lf 101717107859607) (lf 1144052852273938478) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258149) (lf 90165322481672) (lf 7047258149) (lf 7047258149)) (lf 3244303) (lf 13087014988)) (node (node (lf 35738356260921) (lf 9371846811632964010042) (lf 35738356260921) (lf 35738356260921)) (node (lf 16040943819) (lf 140748494700580) (lf 16040943819) (lf 16040943819)) (lf 3473761) (lf 1135007169977434136))) (node (node (node (lf 417827) (lf 5100797982) (lf 417827) (lf 417827)) (node (lf 44535523156041) (lf 138546787385420) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104933028053) (lf 140753058463804) (lf 139104933028053) (lf 139104933028053)) (lf 109962102112286)) (node (node (lf 61026184060967) (lf 1134999473396383784) (lf 61026184060967) (lf 61026184060967)) (node (lf 1007709) (lf 1098994318964588586) (lf 1007709) (lf 1007709)) (lf 14020088513050138345532) (lf 1144016568389681187)) (node (node (lf 66524279021593) (lf 1116992771199598646) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047274567) (lf 5369102344) (lf 7047274567) (lf 7047274567)) (lf 3162407) (lf 131954482479200)) (node (node (lf 1613893) (lf 109956263641152) (lf 1613893) (lf 1613893)) (node (lf 138554371817700) (lf 93463857463338) (lf 138554371817700) (lf 138554371817700)) (lf 3178869) (lf 6442975256))))) (node (node (node (node (node (lf 1204359) (lf 109956263641112) (lf 1204359) (lf 1204359)) (node (lf 46734412128261) (lf 1117002666804314176) (lf 46734412128261) (lf 46734412128261)) (node (lf 69826572574767) (lf 8707691958588081111082) (lf 69826572574767) (lf 69826572574767)) (lf 3375481)) (node (node (lf 1351717) (lf 139646432968734) (lf 1351717) (lf 1351717)) (node (lf 62128917192783) (lf 1080977167783559246) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980549861) (lf 1044942872669454404) (lf 16980549861) (lf 16980549861)) (lf 13087014942)) (node (node (lf 34637770711055) (lf 100059853537326) (lf 34637770711055) (lf 34637770711055)) (node (lf 614427) (lf 14965768240) (lf 614427) (lf 614427)) (lf 140754468946156) (lf 10939367488)) (node (node (lf 16711622839) (lf 7822320307239519846454) (lf 16711622839) (lf 16711622839)) (node (lf 15638257863) (lf 1062950674377408520) (lf 15638257863) (lf 15638257863)) (lf 3309867) (lf 139651063988320))) (node (node (node (lf 108862792450183) (lf 1144027563506122776) (lf 108862792450183) (lf 108862792450183)) (node (lf 57729796874311) (lf 136347495694400) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144046262788341966) (lf 101159096746032) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3441023)) (node (node (lf 1384489) (lf 1135039055815114782) (lf 1384489) (lf 1384489)) (node (lf 118761551708356) (lf 14160363528) (lf 118761551708356) (lf 118761551708356)) (lf 16712130743) (lf 13086851118)) (node (node (lf 11289920813158002606098) (lf 1144016568389681198) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1040479) (lf 122607895183416) (lf 1040479) (lf 1040479)) (lf 9445881521099197104318) (lf 138546787147840)) (node (node (lf 8389107771) (lf 9298113876334496874550) (lf 8389107771) (lf 8389107771)) (node (lf 108807751488355205353373736) (lf 93462515236884) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3522875) (lf 819747494782369816))) (node (node (node (lf 1243006692703223812) (lf 92365419511838) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1663051) (lf 9150512912042392404040) (lf 1663051) (lf 1663051)) (node (lf 132507192107241) (lf 127550328799280) (lf 132507192107241) (lf 132507192107241)) (lf 4295254040)) (node (node (lf 101716168335525) (lf 8855256902879259574312) (lf 101716168335525) (lf 101716168335525)) (node (lf 1728711) (lf 116009482977316) (lf 1728711) (lf 1728711)) (lf 9445854497302812360920) (lf 954870335600754742)) (node (node (lf 16376070308) (lf 1144024264971190318) (lf 16376070308) (lf 16376070308)) (node (lf 1990887) (lf 1004410481794383934) (lf 1990887) (lf 1990887)) (lf 3293443) (lf 1080973874818842696)) (node (node (lf 34638576082975) (lf 1080966172667019322) (lf 34638576082975) (lf 34638576082975)) (node (lf 9150666052579048063176) (lf 90163980402724) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3490127) (lf 131948911902744))) (node (node (node (lf 10330573028832560988168) (lf 1116992771199516702) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 61028197556239) (lf 9372081006510169096264) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867109) (lf 1062953972912341052) (lf 68727597867109) (lf 68727597867109)) (lf 131954482479128)) (node (node (lf 4093992997) (lf 900812289551695912) (lf 4093992997) (lf 4093992997)) (node (lf 8120967257) (lf 950357389318963242) (lf 8120967257) (lf 8120967257)) (lf 16980598971) (lf 107214866579514)) (node (node (lf 9076653869361651925142) (lf 837769592691966006) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906709733) (lf 828755793682972680) (lf 15906709733) (lf 15906709733)) (lf 3375385) (lf 113262784675918)) (node (node (lf 1441187619047702584) (lf 7822347331036307374138) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 68726792478797) (lf 1153051257985663012) (lf 68726792478797) (lf 68726792478797)) (lf 3195235) (lf 927843783054671896)))) (node (node (node (node (lf 1409359877) (lf 1080973869248479256) (lf 1409359877) (lf 1409359877)) (node (lf 125357748953282) (lf 6443073600) (lf 125357748953282) (lf 125357748953282)) (node (lf 69826438291535) (lf 1044928579018129450) (lf 69826438291535) (lf 69826438291535)) (lf 3506553)) (node (node (lf 1368103) (lf 109957605818398) (lf 1368103) (lf 1368103)) (node (lf 62128917192777) (lf 9372026969911710318676) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147507) (lf 1062977062656868432) (lf 8121147507) (lf 8121147507)) (lf 138551552344094)) (node (node (lf 4362477615) (lf 100062001020974) (lf 4362477615) (lf 4362477615)) (node (lf 1728715) (lf 14160625712) (lf 1728715) (lf 1728715)) (lf 14093884496544902529118) (lf 116553870213155)) (node (node (lf 1531963) (lf 9298059833138968330294) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 129749620326408) (lf 16040911015) (lf 16040911015)) (lf 3195187) (lf 1135039060579942512))) (node (node (node (lf 9740205152082650513412) (lf 136347495694360) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 57729259970569) (lf 1135039055815114816) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856946257) (lf 104457765879856) (lf 62129856946257) (lf 62129856946257)) (lf 107213658325027)) (node (node (lf 26940786663433) (lf 92363272077352) (lf 26940786663433) (lf 26940786663433)) (node (lf 974937) (lf 127558314950664) (lf 974937) (lf 974937)) (lf 17114783927) (lf 131954482479150)) (node (node (lf 16308953267) (lf 116553870213166) (lf 16308953267) (lf 16308953267)) (node (lf 12986944728738600517712) (lf 140752455139384) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002353) (lf 139646432993344)) (node (node (lf 35738356244527) (lf 1135007169977778230) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904835915977) (lf 129749620228116) (lf 136904835915977) (lf 136904835915977)) (lf 3440961) (lf 954855485616750616))) (node (node (node (lf 2080579607) (lf 100059182383134) (lf 2080579607) (lf 2080579607)) (node (lf 15772278987) (lf 8855392028460266979400) (lf 15772278987) (lf 15772278987)) (node (lf 1153054011731837160) (lf 1062977062656868400) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 109964249595928)) (node (node (lf 1044936279962468516) (lf 837761893963087912) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 2023647) (lf 122606552842276) (lf 2023647) (lf 2023647)) (lf 9445854497302006923448) (lf 1080963973643788342)) (node (node (lf 93694038668630720082395158) (lf 138546787221550) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925283) (lf 129756532932688) (lf 1925283) (lf 1925283)) (lf 3178761) (lf 1135017070347386952)) (node (node (lf 69823216672799) (lf 900822185156345914) (lf 69823216672799) (lf 69823216672799)) (node (lf 7449976939) (lf 1044925280483147812) (lf 7449976939) (lf 7449976939)) (lf 3424599) (lf 100059853537304))) (node (node (node (lf 10551960982613777399830) (lf 900822184887795742) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100949364644900102929465358) (lf 116554675683404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13724918087124272316500) (lf 1071964470836232252) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 139651063988248)) (node (node (lf 7315267621) (lf 9150485872852442087464) (lf 7315267621) (lf 7315267621)) (node (lf 8120901657) (lf 1004407181917274154) (lf 8120901657) (lf 8120901657)) (lf 16846315707) (lf 102261024383034)) (node (node (lf 35737953558569) (lf 9371783759039157452854) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443613413) (lf 93463857414152) (lf 16443613413) (lf 16443613413)) (lf 3359007) (lf 116561319559252)) (node (node (lf 1597507) (lf 9371900854828492554298) (lf 1597507) (lf 1597507)) (node (lf 7584194637) (lf 1062940778772791334) (lf 7584194637) (lf 7584194637)) (lf 3309929) (lf 1116994970222805016)))) (node (node (node (node (lf 4630814725) (lf 116553870311448) (lf 4630814725) (lf 4630814725)) (node (lf 5302198343) (lf 139646433067072) (lf 5302198343) (lf 5302198343)) (node (lf 140203907735787) (lf 8707718980185845383210) (lf 140203907735787) (lf 140203907735787)) (lf 3375485)) (node (node (lf 88859811084653856798556166) (lf 1144024264971190302) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 1144046255204073568) (lf 1728707) (lf 1728707)) (node (lf 8523800691) (lf 140753863868496) (lf 8523800691) (lf 8523800691)) (lf 107213658619944)) (node (node (lf 4362477609) (lf 102258876825646) (lf 4362477609) (lf 4362477609)) (node (lf 6510321749) (lf 129757338239024) (lf 6510321749) (lf 6510321749)) (lf 115457101795695841518534718) (lf 10939531328)) (node (node (lf 105015911276715) (lf 1080963973643862070) (lf 105015911276715) (lf 105015911276715)) (node (lf 66527500755017) (lf 127550328799240) (lf 66527500755017) (lf 66527500755017)) (lf 3408183) (lf 100059182252056))) (node (node (node (lf 25840603750407) (lf 1135039055815114776) (lf 25840603750407) (lf 25840603750407)) (node (lf 99135754527527676485877768) (lf 927851479636213832) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129856716849) (lf 129749620326448) (lf 62129856716849) (lf 62129856716849)) (lf 107213658325016)) (node (node (lf 26940786647049) (lf 1080956277062221864) (lf 26940786647049) (lf 26940786647049)) (node (lf 581655) (lf 14965768206) (lf 581655) (lf 581655)) (lf 13872496543863466164312) (lf 837769597188259894)) (node (node (lf 12416606373) (lf 139646432968750) (lf 12416606373) (lf 12416606373)) (node (lf 1585320401457315920) (lf 14965932092) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304291885296) (lf 927851487487967304)) (node (node (lf 35738356211743) (lf 9372026953419035902006) (lf 35738356211743) (lf 35738356211743)) (node (lf 132506789388489) (lf 747687703466000420) (lf 132506789388489) (lf 132506789388489)) (lf 3547567) (lf 1144006672784883736))) (node (node (node (lf 3691241495) (lf 131948911902750) (lf 3691241495) (lf 3691241495)) (node (lf 100344827939109294114947140) (lf 1117002666804510792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140753663541480) (lf 140753326932016) (lf 140753663541480) (lf 140753663541480)) (lf 13086851096)) (node (node (lf 90068884532267569981440010) (lf 9297996775047603634216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 2023575) (lf 1062972118612672548) (lf 2023575) (lf 2023575)) (lf 8389615731) (lf 1144014369366499382)) (node (node (lf 105015777091763) (lf 139646433230894) (lf 105015777091763) (lf 105015777091763)) (node (lf 7315726437) (lf 765702099425329160) (lf 7315726437) (lf 7315726437)) (lf 3293449) (lf 113262784528460)) (node (node (lf 139650796044470) (lf 8855337977568157040698) (lf 139650796044470) (lf 139650796044470)) (node (lf 15906726091) (lf 90165322678308) (lf 15906726091) (lf 15906726091)) (lf 3375457) (lf 100062001020952))) (node (node (node (lf 303139) (lf 1135009369000722462) (lf 303139) (lf 303139)) (node (lf 130856783569098) (lf 1144030862041055308) (lf 130856783569098) (lf 130856783569098)) (node (lf 139104664576213) (lf 130849266335804) (lf 139104664576213) (lf 139104664576213)) (lf 107214597963806)) (node (node (lf 1351139265865973802) (lf 8855364989270316662824) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 136354006204616) (lf 1044951123436044330) (lf 136354006204616) (lf 136354006204616)) (lf 14020088513050675347548) (lf 1080971125435793466)) (node (node (lf 35737953443865) (lf 954863182198341686) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443547813) (lf 101158828245000) (lf 16443547813) (lf 16443547813)) (lf 3490079) (lf 1144030866671910996)) (node (node (lf 1614019) (lf 9298239979323086733370) (lf 1614019) (lf 1614019)) (node (lf 139104396091621) (lf 93462515286058) (lf 139104396091621) (lf 139104396091621)) (lf 3457393) (lf 5100797976)))) (node (node (node (node (lf 4764803079) (lf 138546787221528) (lf 4764803079) (lf 4764803079)) (node (lf 13490512007) (lf 116554675683392) (lf 13490512007) (lf 13490512007)) (node (lf 140203773452495) (lf 1044928579018293290) (lf 140203773452495) (lf 140203773452495)) (lf 3539325)) (node (node (lf 1035927981128999074) (lf 1080980466318344222) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 102762974726248130400632900) (lf 9372063014101892137072) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986798647) (lf 107214866432046)) (node (node (lf 11216124835161333678120) (lf 954865381221548078) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8389369941) (lf 122607895019576) (lf 8389369941) (lf 8389369941)) (lf 140204578824383) (lf 131948912074816)) (node (node (lf 137451705688234) (lf 927841585239539766) (lf 137451705688234) (lf 137451705688234)) (node (lf 66527500509225) (lf 1062942977795899406) (lf 66527500509225) (lf 66527500509225)) (lf 3277113) (lf 5100519448))) (node (node (node (lf 3422724115) (lf 819747494782369822) (lf 3422724115) (lf 3422724115)) (node (lf 118760746303684) (lf 1117002666804346952) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129454063665) (lf 107757508788272) (lf 62129454063665) (lf 62129454063665)) (lf 102258473984024)) (node (node (lf 57727112224777) (lf 819747496258879528) (lf 57727112224777) (lf 57727112224777)) (node (lf 1827033) (lf 14965768212) (lf 1827033) (lf 1827033)) (lf 13872496542763149099064) (lf 107214598045750)) (node (node (lf 12349489316) (lf 109957605818414) (lf 12349489316) (lf 12349489316)) (node (lf 1925349) (lf 130856849883196) (lf 1925349) (lf 1925349)) (lf 3195139) (lf 109962102308936)) (node (node (lf 69823350956063) (lf 102259682181178) (lf 69823350956063) (lf 69823350956063)) (node (lf 136905372803273) (lf 765702101975515172) (lf 136905372803273) (lf 136905372803273)) (lf 3424585) (lf 109955994992664))) (node (node (node (lf 13745439023113) (lf 900819985864507422) (lf 13745439023113) (lf 13745439023113)) (node (lf 12249124504285601153092) (lf 9298239987019668127816) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2007157) (lf 1153025970560024632) (lf 2007157) (lf 2007157)) (lf 116553870237720)) (node (node (lf 128655344099490) (lf 1080956277062369320) (lf 128655344099490) (lf 128655344099490)) (node (lf 5973385289) (lf 1044957720237375526) (lf 5973385289) (lf 5973385289)) (lf 8523833403) (lf 107214866481210)) (node (node (lf 135802102669479) (lf 837769590544482358) (lf 135802102669479) (lf 135802102669479)) (node (lf 7852630117) (lf 1062939679260966920) (lf 7852630117) (lf 7852630117)) (lf 3293455) (lf 131954482479180)) (node (node (lf 35738356260913) (lf 954865381221695546) (lf 35738356260913) (lf 35738356260913)) (node (lf 16040943787) (lf 8707745998485074772004) (lf 16040943787) (lf 16040943787)) (lf 3490145) (lf 1144014369366392856))) (node (node (node (lf 1351843) (lf 6442975262) (lf 1351843) (lf 1351843)) (node (lf 53331750412365) (lf 1117024657037197388) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980582645) (lf 1071986461069115452) (lf 16980582645) (lf 16980582645)) (lf 109964249595934)) (node (node (lf 34637904994319) (lf 1144006672785342504) (lf 34637904994319) (lf 34637904994319)) (node (lf 761883) (lf 140751649718314) (lf 761883) (lf 761883)) (lf 14020088509751603462204) (lf 1144016568389754938)) (node (node (lf 11511056563710617518104) (lf 1135007169977516086) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7047274535) (lf 127550328537096) (lf 7047274535) (lf 7047274535)) (lf 3211559) (lf 136352529055840)) (node (node (lf 46734412161093) (lf 927851479636181056) (lf 46734412161093) (lf 46734412161093)) (node (lf 138554573168868) (lf 1044928579018031146) (lf 138554573168868) (lf 138554573168868)) (lf 3195253) (lf 131948912050200))))) (node (node (node (node (node (lf 1597575) (lf 927851479636181016) (lf 1597575) (lf 1597575)) (node (lf 97926681079912863791333380) (lf 1135017065582231616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856700463) (lf 855777391849996330) (lf 62129856700463) (lf 62129856700463)) (lf 3408249)) (node (node (lf 10773348921001831055364) (lf 109956263641118) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 53331750395977) (lf 1135020364117311566) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549845) (lf 1062957271447371844) (lf 16980549845) (lf 16980549845)) (lf 131954482479134)) (node (node (lf 61026049777679) (lf 900819985864507438) (lf 61026049777679) (lf 61026049777679)) (node (lf 1007643) (lf 122608297689136) (lf 1007643) (lf 1007643)) (lf 139105000128748) (lf 13086851136)) (node (node (lf 136901614297257) (lf 900819987475267638) (lf 136901614297257) (lf 136901614297257)) (node (lf 15638257831) (lf 107756703416328) (lf 15638257831) (lf 15638257831)) (lf 3391789) (lf 1117024657037197347))) (node (node (node (lf 40133852209157) (lf 1080980466318344216) (lf 40133852209157) (lf 40133852209157)) (node (lf 57729259986953) (lf 138546787385408) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144045712696983758) (lf 101160438923312) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3473791)) (node (node (lf 26940786663461) (lf 1144046255204073502) (lf 26940786663461) (lf 26940786663461)) (node (lf 134154915848402) (lf 14965669896) (lf 134154915848402) (lf 134154915848402)) (lf 17114783987) (lf 113262784528430)) (node (node (lf 11289920815357025861650) (lf 109955995140142) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 778271) (lf 1044957721445335096) (lf 778271) (lf 778271)) (lf 9445881518900173848766) (lf 138551552344128)) (node (node (lf 8389140541) (lf 9371900852629469298742) (lf 8389140541) (lf 8389140541)) (node (lf 136905372803303) (lf 855777391849848852) (lf 136905372803303) (lf 136905372803303)) (lf 3350935) (lf 837761893560287256))) (node (node (node (lf 1243039678052057092) (lf 1080956277062172702) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 5302231115) (lf 9298086864632337252424) (lf 5302231115) (lf 5302231115)) (node (lf 141303419363565) (lf 129749620490288) (lf 141303419363565) (lf 141303419363565)) (lf 4496818200)) (node (node (lf 128104447402149) (lf 9150404808059149271080) (lf 128104447402149) (lf 128104447402149)) (node (lf 2023635) (lf 122606552743972) (lf 2023635) (lf 2023635)) (lf 9445854497302812360888) (lf 100066497658934)) (node (node (lf 1499191) (lf 116553870311470) (lf 1499191) (lf 1499191)) (node (lf 1892547) (lf 1062972120357503038) (lf 1892547) (lf 1892547)) (lf 3318163) (lf 1117002669690388552)) (node (node (lf 69823216705583) (lf 1116994970222854202) (lf 69823216705583) (lf 69823216705583)) (node (lf 9150666052579048063144) (lf 855774093315014692) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375445) (lf 138546786975768))) (node (node (node (lf 2080595987) (lf 1135007169977434142) (lf 2080595987) (lf 2080595987)) (node (lf 61028197523471) (lf 954876376337989708) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727597867093) (lf 107757508788284) (lf 68727597867093) (lf 68727597867093)) (lf 136352529055768)) (node (node (lf 7315218469) (lf 7600959370658021179432) (lf 7315218469) (lf 7315218469)) (node (lf 6510288921) (lf 950360687853895722) (lf 6510288921) (lf 6510288921)) (lf 17114816755) (lf 927848738104918074)) (node (node (lf 9076626847213796245654) (lf 8855274924974350483510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443580645) (lf 93462515236872) (lf 16443580645) (lf 16443580645)) (lf 3424537) (lf 1117005970372755534)) (node (node (lf 1441187619047702576) (lf 927843784262795322) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 62129722662989) (lf 140748628820006) (lf 62129722662989) (lf 62129722662989)) (lf 3309923) (lf 954865381221548056)))) (node (node (node (node (lf 2483101701) (lf 1117002666804314136) (lf 2483101701) (lf 2483101701)) (node (lf 1026937276696404162) (lf 131948912148544) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 69826438291503) (lf 1062942977796046890) (lf 69826438291503) (lf 69826438291503)) (lf 3539321)) (node (node (lf 30239724216359) (lf 1080973869248479262) (lf 30239724216359) (lf 30239724216359)) (node (lf 696403) (lf 9298276022413756923988) (lf 696403) (lf 696403)) (node (lf 8523817079) (lf 1071984262045827152) (lf 8523817079) (lf 8523817079)) (lf 139651063988254)) (node (node (lf 7583703087) (lf 1080963973643681838) (lf 7583703087) (lf 7583703087)) (node (lf 2056403) (lf 14965932080) (lf 2056403) (lf 2056403)) (lf 14093884496544902398014) (lf 116559171977280)) (node (node (lf 94905178124558541550665754) (lf 9371846809433940754486) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 130849266171912) (lf 15503777959) (lf 15503777959)) (lf 3277107) (lf 1144046255204073539))) (node (node (node (lf 2885804043) (lf 138546787385368) (lf 2885804043) (lf 2885804043)) (node (lf 57729796874249) (lf 1144046255204073536) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946225) (lf 107756703416368) (lf 62129856946225) (lf 62129856946225)) (lf 13086605347)) (node (node (lf 57727649128487) (lf 900812289283047464) (lf 57727649128487) (lf 57727649128487)) (node (lf 729111) (lf 17181696008) (lf 729111) (lf 729111)) (lf 2039929) (lf 136352529055790)) (node (node (lf 12550824083) (lf 6442975278) (lf 12550824083) (lf 12550824083)) (node (lf 12986944728738600517712) (lf 122608297689148) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358969585) (lf 139651063988288)) (node (node (lf 35738356244511) (lf 1144014369366736950) (lf 35738356244511) (lf 35738356244511)) (node (lf 136904835915945) (lf 129749620326420) (lf 136904835915945) (lf 136904835915945)) (lf 3473729) (lf 92365419511832))) (node (node (node (lf 3691192343) (lf 102258474074142) (lf 3691192343) (lf 3691192343)) (node (lf 128656686538946) (lf 9298113886230101524552) (lf 128656686538946) (lf 128656686538946)) (node (lf 1153054011731837160) (lf 1071984262045827120) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 5100560408)) (node (node (lf 127555698237606) (lf 837761894768394280) (lf 127555698237606) (lf 127555698237606)) (node (lf 1826967) (lf 1004407181514620964) (lf 1826967) (lf 1826967)) (lf 9445854496202495295672) (lf 1116992774085738550)) (node (node (lf 93696104730989123407855654) (lf 139646433067054) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990851) (lf 140753327874156) (lf 1990851) (lf 1990851)) (lf 3211529) (lf 1144024264971190307)) (node (node (lf 69823216607263) (lf 7600959380553625829434) (lf 69823216607263) (lf 69823216607263)) (node (lf 7449960491) (lf 1062939679261065252) (lf 7449960491) (lf 7449960491)) (lf 3359067) (lf 900819985864507416))) (node (node (node (lf 10551960982613777399822) (lf 954865381221548062) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100949364644900102929432590) (lf 1080980466318344268) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13724936101522781798484) (lf 140750642249788) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 107213658325022)) (node (node (lf 7315365937) (lf 927833887450169384) (lf 7315365937) (lf 7315365937)) (node (lf 14564368585) (lf 950367284923760682) (lf 14564368585) (lf 14564368585)) (lf 16846250171) (lf 107214866743354)) (node (node (lf 35737953558553) (lf 900819985864589366) (lf 35737953558553) (lf 35737953558553)) (node (lf 15906676933) (lf 1044928579017981960) (lf 15906676933) (lf 15906676933)) (lf 3408159) (lf 1080980471888609364)) (node (node (lf 565315) (lf 1080966172667281466) (lf 565315) (lf 565315)) (node (lf 68726792429645) (lf 140748628918310) (lf 68726792429645) (lf 68726792429645)) (lf 3342697) (lf 1135009369000722456)))) (node (node (node (node (lf 1105927) (lf 6443073560) (lf 1105927) (lf 1105927)) (node (lf 6912860231) (lf 113256140750912) (lf 6912860231) (lf 6912860231)) (node (lf 140203907735783) (lf 882798990822244394) (lf 140203907735783) (lf 140203907735783)) (lf 3391869)) (node (node (lf 88859811120682653817520134) (lf 116553870311454) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1990867) (lf 1135043453861691488) (lf 1990867) (lf 1990867)) (node (lf 7986896951) (lf 8781713156148537688168) (lf 7986896951) (lf 7986896951)) (lf 107213658783784)) (node (node (lf 7583703081) (lf 900822184887795758) (lf 7583703081) (lf 7583703081)) (node (lf 6510321741) (lf 130856849883184) (lf 6510321741) (lf 6510321741)) (lf 141304358985967) (lf 6442999872)) (node (node (lf 138001528610987) (lf 1116992771199696950) (lf 138001528610987) (lf 138001528610987)) (node (lf 66528037642313) (lf 129749620490248) (lf 66528037642313) (lf 66528037642313)) (lf 3424567) (lf 102258473943064))) (node (node (node (lf 43432789794823) (lf 1144046255204073496) (lf 43432789794823) (lf 43432789794823)) (node (lf 128106595147973) (lf 954873077803089992) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722695761) (lf 130849266171952) (lf 62129722695761) (lf 62129722695761)) (lf 13086605336)) (node (node (lf 57727649128485) (lf 1134999473395974184) (lf 57727649128485) (lf 57727649128485)) (node (lf 974871) (lf 122608297689102) (lf 974871) (lf 974871)) (lf 13872496543863466164280) (lf 878304194132918326)) (node (node (lf 16443187379) (lf 109956263641134) (lf 16443187379) (lf 16443187379)) (node (lf 843877) (lf 127558314950716) (lf 843877) (lf 843877)) (lf 141304291852528) (lf 954873077803057187)) (node (node (lf 69823350956087) (lf 9298276005921082507318) (lf 69823350956087) (lf 69823350956087)) (node (lf 132506789388457) (lf 765702099828031524) (lf 132506789388457) (lf 132506789388457)) (lf 3195205) (lf 100059182383128))) (node (node (node (lf 12282159251) (lf 139646432821278) (lf 12282159251) (lf 12282159251)) (node (lf 12249052440094493458500) (lf 1135017065582428232) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 140753663525096) (lf 1062947375842558002) (lf 140753663525096) (lf 140753663525096)) (lf 113260637044760)) (node (node (lf 12483649698) (lf 9371783751342576058408) (lf 12483649698) (lf 12483649698)) (node (lf 9076798002143725928598) (lf 140752454975524) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8389615675) (lf 1144021519950659638)) (node (node (lf 101717107957927) (lf 1135039055815114798) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852597349) (lf 90163174998024) (lf 7852597349) (lf 7852597349)) (lf 3326217) (lf 116559171977292)) (node (node (lf 17047216314) (lf 9150485882748046737466) (lf 17047216314) (lf 17047216314)) (node (lf 15906726059) (lf 1044925280483246116) (lf 15906726059) (lf 15906726059)) (lf 3408225) (lf 1080963973643681816))) (node (node (node (lf 319523) (lf 1144016568389681182) (lf 319523) (lf 319523)) (node (lf 130856783569094) (lf 131948912312396) (lf 130856783569094) (lf 130856783569094)) (node (lf 16980549875) (lf 17180524604) (lf 16980549875) (lf 16980549875)) (lf 107214866432030)) (node (node (lf 26941189349391) (lf 9298113868637915480104) (lf 26941189349391) (lf 26941189349391)) (node (lf 761939) (lf 1062965521945559082) (lf 761939) (lf 761939)) (lf 14020088513050675347516) (lf 1135009369000722467)) (node (node (lf 66524816023593) (lf 100062001102902) (lf 66524816023593) (lf 66524816023593)) (node (lf 15369543845) (lf 4026925064) (lf 15369543845) (lf 15369543845)) (lf 3522847) (lf 131948912312355)) (node (node (lf 1630403) (lf 9372026955618059157562) (lf 1630403) (lf 1630403)) (node (lf 131957302051044) (lf 855777391849898026) (lf 131957302051044) (lf 131957302051044)) (lf 3482023) (lf 113254932676632)))) (node (node (node (node (lf 2617368583) (lf 139646433067032) (lf 2617368583) (lf 2617368583)) (node (lf 15503843527) (lf 1080980466318344256) (lf 15503843527) (lf 15503843527)) (node (lf 1144046262788374758) (lf 1062942977796210730) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3359103)) (node (node (lf 1035920284480454790) (lf 131948912312350) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 102762089264516544363790356) (lf 9372081028500401651824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16712130803) (lf 13086752814)) (node (node (lf 1466419) (lf 102261024309294) (lf 1466419) (lf 1466419)) (node (lf 8389369933) (lf 950363987328352312) (lf 8389369933) (lf 8389369933)) (lf 140204310388927) (lf 131954482479168)) (node (node (lf 137451504287914) (lf 9298086854736732602422) (lf 137451504287914) (lf 137451504287914)) (node (lf 108807751488355205487820840) (lf 129749620326414) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309881) (lf 6442696728))) (node (node (node (lf 115460667523219) (lf 837761893560287262) (lf 115460667523219) (lf 115460667523219)) (node (lf 127556839325892) (lf 1144024264971223112) (lf 127556839325892) (lf 127556839325892)) (node (lf 13577312605488510795824) (lf 1044942872669356080) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 102265520603160)) (node (node (lf 31339370061833) (lf 7600878305864728363048) (lf 31339370061833) (lf 31339370061833)) (node (lf 1777863) (lf 1004393987374891044) (lf 1777863) (lf 1777863)) (lf 141303956283625) (lf 900819991971561526)) (node (node (lf 134152768077988) (lf 1080973869248479278) (lf 134152768077988) (lf 134152768077988)) (node (lf 1876163) (lf 134155384815676) (lf 1876163) (lf 1876163)) (lf 3227907) (lf 109964249792584)) (node (node (lf 34638576148527) (lf 927843783054721082) (lf 34638576148527) (lf 34638576148527)) (node (lf 136905372803241) (lf 8560054952304818077732) (lf 136905372803241) (lf 136905372803241)) (lf 3391821) (lf 5100650520))) (node (node (node (lf 31337759285257) (lf 954863182198259742) (lf 31337759285257) (lf 31337759285257)) (node (lf 12249124504285802504260) (lf 9372026963314640552008) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 68727597867123) (lf 882806687403638840) (lf 68727597867123) (lf 68727597867123)) (lf 116561319460888)) (node (node (lf 3288686629) (lf 1116985074618204200) (lf 3288686629) (lf 3288686629)) (node (lf 8120901717) (lf 140752454991910) (lf 8120901717) (lf 8120901717)) (lf 17114833147) (lf 900822190994817082)) (node (node (lf 105015642841255) (lf 7379535399074901999670) (lf 105015642841255) (lf 105015642841255)) (node (lf 7315693637) (lf 91263491948552) (lf 7315693637) (lf 7315693637)) (lf 3178773) (lf 136352529055820)) (node (node (lf 35738356228145) (lf 1080966172667117626) (lf 35738356228145) (lf 35738356228145)) (node (lf 16846250155) (lf 1044925280483409956) (lf 16846250155) (lf 16846250155)) (lf 3514795) (lf 102258876825624))) (node (node (node (lf 1368227) (lf 131948912050206) (lf 1368227) (lf 1368227)) (node (lf 62127843434573) (lf 1135039055815114828) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712114405) (lf 1099008059235991612) (lf 16712114405) (lf 16712114405)) (lf 13086851102)) (node (node (lf 61027123601455) (lf 9372026945722454507560) (lf 61027123601455) (lf 61027123601455)) (node (lf 680011) (lf 140752455024682) (lf 680011) (lf 680011)) (lf 141304224719085) (lf 109962102112320)) (node (node (lf 11511308765289750265880) (lf 1144014369366474806) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 7449927719) (lf 129749620228104) (lf 7449927719) (lf 7449927719)) (lf 3260711) (lf 138546787385379)) (node (node (lf 55530505183301) (lf 954873077803057216) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 1062942977795948586) (lf 1957999) (lf 1957999)) (lf 3277173) (lf 136347495432216))))) (node (node (node (node (node (lf 1597587) (lf 954873077803057176) (lf 1597587) (lf 1597587)) (node (lf 97926681115941660810297348) (lf 1144024264971190336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438324303) (lf 882798990016872490) (lf 69826438324303) (lf 69826438324303)) (lf 3424633)) (node (node (lf 15369314469) (lf 927851479636181022) (lf 15369314469) (lf 15369314469)) (node (lf 62127843418185) (lf 1135023662652194900) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298276040563618513108) (lf 8707908145663846449220) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 136352529055774)) (node (node (lf 61027123585039) (lf 100060658843694) (lf 61027123585039) (lf 61027123585039)) (node (lf 104576584825608356753915930) (lf 116011630624816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 140754468897004) (lf 113260637044800)) (node (node (lf 16711622825) (lf 8855337975369133785142) (lf 16711622825) (lf 16711622825)) (node (lf 16577847527) (lf 5369200648) (lf 16577847527) (lf 16577847527)) (lf 3244337) (lf 1117024657037197379))) (node (node (node (lf 40134926082057) (lf 1144030862041055256) (lf 40134926082057) (lf 40134926082057)) (node (lf 57729796874309) (lf 139646433230912) (lf 57729796874309) (lf 57729796874309)) (node (lf 1974385) (lf 1044936275599491120) (lf 1974385) (lf 1974385)) (lf 3506559)) (node (node (lf 22542605918217) (lf 819747494782418984) (lf 22542605918217) (lf 22542605918217)) (node (lf 134154714497220) (lf 122607894986760) (lf 134154714497220) (lf 134154714497220)) (lf 16577880247) (lf 116561319460910)) (node (node (lf 12550856883) (lf 5100797998) (lf 12550856883) (lf 12550856883)) (node (lf 1827023) (lf 1071979319209607224) (lf 1827023) (lf 1827023)) (lf 9408965512754617893054) (lf 139646432968739)) (node (node (lf 1564735) (lf 1080963973644025910) (lf 1564735) (lf 1564735)) (node (lf 132506789404873) (lf 1062942977795899412) (lf 132506789404873) (lf 132506789404873)) (lf 3375425) (lf 900812289282998296))) (node (node (node (lf 1243039678253408260) (lf 1134999473395925022) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 7181279307) (lf 9371873840927309676616) (lf 7181279307) (lf 7181279307)) (node (lf 141303419363561) (lf 130849266335792) (lf 141303419363561) (lf 141303419363561)) (lf 13086752792)) (node (node (lf 128105521160359) (lf 9297978760649094119464) (lf 128105521160359) (lf 128105521160359)) (node (lf 1728663) (lf 1004403882979688484) (lf 1728663) (lf 1728663)) (lf 9445854497302812229816) (lf 107214598307894)) (node (node (lf 31339772796967) (lf 6443073582) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990891) (lf 1071979319612260414) (lf 1990891) (lf 1990891)) (lf 3514795) (lf 1117002671837872200)) (node (node (lf 69823216705567) (lf 1135009369000771642) (lf 69823216705567) (lf 69823216705567)) (node (lf 8855486620552901755048) (lf 882795691481890852) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3391829) (lf 139646432821272))) (node (node (node (lf 2080595979) (lf 1144014369366392862) (lf 2080595979) (lf 2080595979)) (node (lf 100949364644900102929465414) (lf 113256140750924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66528306045013) (lf 1044942872669356092) (lf 66528306045013) (lf 66528306045013)) (lf 138549404860440)) (node (node (lf 7315365931) (lf 7822320299542938452008) (lf 7315365931) (lf 7315365931)) (node (lf 8120901705) (lf 116009885728810) (lf 8120901705) (lf 8120901705)) (lf 17114816747) (lf 102261024309283)) (node (node (lf 9076653869361651826838) (lf 9150422830154240180278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638241477) (lf 855777391849848840) (lf 15638241477) (lf 15638241477)) (lf 3490073) (lf 1135020368882270286)) (node (node (lf 1441187619047669808) (lf 8855392020763685584954) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 68727060930637) (lf 882796790993616934) (lf 68727060930637) (lf 68727060930637)) (lf 3178857) (lf 102261024309272)))) (node (node (node (node (lf 4630585349) (lf 1135017065582231576) (lf 4630585349) (lf 4630585349)) (node (lf 125358554259650) (lf 136347495530560) (lf 125358554259650) (lf 125358554259650)) (node (lf 69826438094895) (lf 140748897353770) (lf 69826438094895) (lf 69826438094895)) (lf 3187075)) (node (node (lf 30239724199943) (lf 1117002666804314142) (lf 30239724199943) (lf 30239724199943)) (node (lf 679955) (lf 1117024657037197408) (lf 679955) (lf 679955)) (node (lf 8121147495) (lf 1071986461069115472) (lf 8121147495) (lf 8121147495)) (lf 819747502097350696)) (node (node (lf 35737416622121) (lf 1135007169977434158) (lf 35737416622121) (lf 35737416622121)) (node (lf 2056395) (lf 127558314950704) (lf 2056395) (lf 2056395)) (lf 14093884496544365527102) (lf 116561319460928)) (node (node (lf 94905178124558541550600218) (lf 954863182198439990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076870068535266164902) (lf 17180360712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309875) (lf 1144046259834699888))) (node (node (node (lf 25840603750411) (lf 139646433230872) (lf 25840603750411) (lf 25840603750411)) (node (lf 99135754527527676485877828) (lf 1135043453861691456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856913489) (lf 5369200688) (lf 62129856913489) (lf 62129856913489)) (lf 13086474264)) (node (node (lf 57727112241161) (lf 927833887449923624) (lf 57727112241161) (lf 57727112241161)) (node (lf 778263) (lf 14965669902) (lf 778263) (lf 778263)) (lf 66528440393833) (lf 138551552344110)) (node (node (lf 16308986035) (lf 131948912050222) (lf 16308986035) (lf 16308986035)) (node (lf 1585320401457348696) (lf 122608700391484) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304224751857) (lf 109964249628744)) (node (node (lf 69823350956091) (lf 9150666024534118629430) (lf 69823350956091) (lf 69823350956091)) (node (lf 128108608430249) (lf 17180360724) (lf 128108608430249) (lf 128108608430249)) (lf 3506497) (lf 1080956277062172696))) (node (node (node (lf 2080563219) (lf 4295344158) (lf 2080563219) (lf 2080563219)) (node (lf 59928551710789) (lf 9371900862525073948744) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507124990184) (lf 1071986461069115440) (lf 132507124990184) (lf 132507124990184)) (lf 10939367448)) (node (node (lf 127555698237604) (lf 837761896110571560) (lf 127555698237604) (lf 127555698237604)) (node (lf 2023623) (lf 1044957720103157796) (lf 2023623) (lf 2023623)) (lf 2056315) (lf 1135014320695902262)) (node (node (lf 93696104730989123407855638) (lf 131948912312366) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990819) (lf 140753864745076) (lf 1990819) (lf 1990819)) (lf 3227913) (lf 1144024264971190339)) (node (node (lf 140200551866551) (lf 7822320309438543102010) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040960235) (lf 140748494602276) (lf 16040960235) (lf 16040960235)) (lf 3391835) (lf 100060658843672))) (node (node (node (lf 10551960982613777367054) (lf 1080966172666970142) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100949364644899552838074382) (lf 1117009263874179148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104933028083) (lf 127550328799292) (lf 139104933028083) (lf 139104933028083)) (lf 13086605342)) (node (node (lf 7315365925) (lf 1080956277062467624) (lf 7315365925) (lf 7315365925)) (node (lf 16711885013) (lf 116009885892650) (lf 16711885013) (lf 16711885013)) (lf 2072701) (lf 1080966172666970147)) (node (node (lf 66524816023607) (lf 100060658925622) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906676901) (lf 1062942977795899400) (lf 15906676901) (lf 15906676901)) (lf 3440927) (lf 1117009268907638868)) (node (node (lf 581699) (lf 1135009369001033786) (lf 581699) (lf 581699)) (node (lf 8389501005) (lf 1044926379995037734) (lf 8389501005) (lf 8389501005)) (lf 3285391) (lf 1144016568389681176)))) (node (node (node (node (lf 1006706695) (lf 131948912148504) (lf 1006706695) (lf 1006706695)) (node (lf 13893181639) (lf 1080977167783411776) (lf 13893181639) (lf 13893181639)) (node (lf 140203907735759) (lf 8560172049193664806954) (lf 140203907735759) (lf 140203907735759)) (lf 3416479)) (node (node (lf 100616656707719) (lf 131948912148510) (lf 100616656707719) (lf 100616656707719)) (node (lf 1728659) (lf 1144052852273938528) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 1153055660595642472) (lf 8523800679) (lf 8523800679)) (lf 1144021519011135528)) (node (node (lf 7583834161) (lf 102259682132014) (lf 7583834161) (lf 7583834161)) (node (lf 8389402717) (lf 17181597744) (lf 8389402717) (lf 8389402717)) (lf 141304358953199) (lf 13087014976)) (node (node (lf 104466155454634) (lf 1135007169977614390) (lf 104466155454634) (lf 104466155454634)) (node (lf 66528037642281) (lf 1062977062656868360) (lf 66528037642281) (lf 66528037642281)) (lf 3506487) (lf 4295213080))) (node (node (node (lf 43433863667727) (lf 1135043453861691416) (lf 43433863667727) (lf 43433863667727)) (node (lf 128107668906181) (lf 109957605851208) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722695729) (lf 17180360752) (lf 62129722695729) (lf 62129722695729)) (lf 100066497314840)) (node (node (lf 31338833158153) (lf 6863008542915004121128) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038938879508502) (lf 130856849883150) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13872496543863466033208) (lf 100059853537315)) (node (node (lf 16443138213) (lf 927851479636181038) (lf 16443138213) (lf 16443138213)) (node (lf 106994141370981130044981282) (lf 129756532932668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304157634800) (lf 954873077803057219)) (node (node (lf 35738356146207) (lf 9372062982216054931510) (lf 35738356146207) (lf 35738356146207)) (node (lf 136904835899561) (lf 765702100633337892) (lf 136904835899561) (lf 136904835899561)) (lf 3260741) (lf 102258474074136))) (node (node (node (lf 12282159239) (lf 837769590141796382) (lf 12282159239) (lf 12282159239)) (node (lf 12249124497688531386436) (lf 1144024264971386952) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7852679219) (lf 1062950674377441336) (lf 7852679219) (lf 7852679219)) (lf 113262784528408)) (node (node (lf 15704875170) (lf 954855485616947240) (lf 15704875170) (lf 15704875170)) (node (lf 1777753) (lf 122606686961702) (lf 1777753) (lf 1777753)) (lf 8523833459) (lf 102258876825635)) (node (node (lf 105015777091751) (lf 1144050653250650158) (lf 105015777091751) (lf 105015777091751)) (node (lf 7047258181) (lf 90163980304392) (lf 7047258181) (lf 7047258181)) (lf 3211535) (lf 116561319460940)) (node (node (lf 17047216310) (lf 9298059835337991585850) (lf 17047216310) (lf 17047216310)) (node (lf 16846282987) (lf 1062939679261163556) (lf 16846282987) (lf 16846282987)) (lf 3440993) (lf 1116992771199516696))) (node (node (node (lf 352291) (lf 109955995140126) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 136347495694412) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028069) (lf 1062977062656868412) (lf 139104933028069) (lf 139104933028069)) (lf 13086752798)) (node (node (lf 26941189316623) (lf 1080956277062631464) (lf 26941189316623) (lf 26941189316623)) (node (lf 761931) (lf 1062972119015325738) (lf 761931) (lf 761931)) (lf 14020088513050675216444) (lf 1135009369000796218)) (node (node (lf 66524816023577) (lf 1080963973643763766) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449944167) (lf 107756703318024) (lf 7449944167) (lf 7449944167)) (lf 3309861) (lf 131948912312387)) (node (node (lf 1663171) (lf 9298276008120105762874) (lf 1663171) (lf 1663171)) (node (lf 138554573168874) (lf 882798990016774186) (lf 138554573168874) (lf 138554573168874)) (lf 3506545) (lf 116553870213144)))) (node (node (node (node (lf 11208417415) (lf 113256140750872) (lf 11208417415) (lf 11208417415)) (node (lf 13893165191) (lf 1144030862041055296) (lf 13893165191) (lf 13893165191)) (node (lf 1080995317913796814) (lf 140748897517610) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3383707)) (node (node (lf 8486322021408760414342) (lf 138546787385374) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102762974726248130400632852) (lf 122606552645640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17114800375) (lf 109955995164718)) (node (node (lf 32439284424723) (lf 1080966172666970158) (lf 32439284424723) (lf 32439284424723)) (node (lf 794719) (lf 1004407182856798264) (lf 794719) (lf 794719)) (lf 9445881521099734106334) (lf 136352529055808)) (node (node (lf 4362575931) (lf 954863183003811894) (lf 4362575931) (lf 4362575931)) (node (lf 108807456308923179341512744) (lf 17180360718) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3359035) (lf 131948911771672))) (node (node (node (lf 46730922074131) (lf 92363272028190) (lf 46730922074131) (lf 46730922074131)) (node (lf 127557845983430) (lf 927851480844189768) (lf 127557845983430) (lf 127557845983430)) (node (lf 13577312605488242360368) (lf 1062957271447273520) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 102259078152216)) (node (node (lf 57728186064937) (lf 7822239234749645635624) (lf 57728186064937) (lf 57728186064937)) (node (lf 2023641) (lf 950352990869733412) (lf 2023641) (lf 2023641)) (lf 141303956283577) (lf 100066497495094)) (node (node (lf 16376070322) (lf 1117002666804314158) (lf 16376070322) (lf 16376070322)) (node (lf 1876131) (lf 17181597756) (lf 1876131) (lf 1876131)) (lf 3260675) (lf 1080973869248479267)) (node (node (lf 34638576148511) (lf 954865381221597242) (lf 34638576148511) (lf 34638576148511)) (node (lf 132506789159081) (lf 8707628904894762926116) (lf 132506789159081) (lf 132506789159081)) (lf 3359055) (lf 116553870065688))) (node (node (node (lf 10330573011789929414664) (lf 100062001020958) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1695823) (lf 9298276015816687157320) (lf 1695823) (lf 1695823)) (node (lf 66528306159701) (lf 8560172056890246201400) (lf 66528306159701) (lf 66528306159701)) (lf 10939531288)) (node (node (lf 4094042155) (lf 1134999473396121640) (lf 4094042155) (lf 4094042155)) (node (lf 5973385241) (lf 116009885630506) (lf 5973385241) (lf 5973385241)) (lf 16980599027) (lf 900827140340645946)) (node (node (lf 7010591510958326464662) (lf 837769591349788726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564549) (lf 91264834125832) (lf 7852564549) (lf 7852564549)) (lf 3277077) (lf 139651063988300)) (node (node (lf 35738222010417) (lf 1135009369000869946) (lf 35738222010417) (lf 35738222010417)) (node (lf 15772246187) (lf 1062939679261327396) (lf 15772246187) (lf 15772246187)) (lf 3539297) (lf 900822184887795736))) (node (node (node (lf 1400995) (lf 136347495432222) (lf 1400995) (lf 1400995)) (node (lf 53331750412361) (lf 1135043453861691468) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114389) (lf 140753326932028) (lf 16712114389) (lf 16712114389)) (lf 113262784528414)) (node (node (lf 61026184060943) (lf 9372080988917983051816) (lf 61026184060943) (lf 61026184060943)) (node (lf 679963) (lf 122607894986800) (lf 679963) (lf 679963)) (lf 1153060609606975724) (lf 109964249595968)) (node (node (lf 11511308769138242289688) (lf 900819986133090358) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16040927463) (lf 17180262408) (lf 16040927463) (lf 16040927463)) (lf 3309863) (lf 138546787385411)) (node (node (lf 42336097181701) (lf 109957605818432) (lf 42336097181701) (lf 42336097181701)) (node (lf 62129856929839) (lf 140748897255466) (lf 62129856929839) (lf 62129856929839)) (lf 3309941) (lf 138546787123224))))))
set_option maxRecDepth 524288 in
private def p19974 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x222050c07d0141035603f80d4813b01f404e409b80fa026a153c291054d0a8e14882a2849b07dc126420983e60822105c1f3041509c6193827081b301fc06c40d780fe035a139c32704e509d6193827484ef0c9c13b45278652149a28fc3290a3d148e19485228ad315a45ac452186521482292c3290a49359e26e8d6681b701fc06d4cbd80fe32f26cec4e709ca10546738d13098913fe23d84ff09890a9617782910549366e10b823e9b33091412942a588fe0a9264cc2e5063e018c69b8c989b2f0b9464e85498a92177a6cac3bb0985364e2ed85dd0a05355623a8d1099f30a446aa45dd87e2351a2edc3f30906141a2b2c31f19f2176c2eb85dd0c12182c2b28d8585d605e4013839b1b090cbe18f832e9b230c94025806a9ae709fc6b94d8f99b2079a6c6c5a703c9362e27084df06a116ee30485ba9b070fcc6c14d8985d2018a6c3c5ab03c536166bb80629b070fc41a8461d8c3e0c8c30e850c9b03337c25c4d0b9a1635fe15682ab194d35f619484170a3e148c25581d09af70b8c26d81c71a1535e624884b8853b0a3414e4d51864a35426bbc2b5097135d60ba81e69ae7084c119413d80f604f266ec1fb045d0e361948529071915ae0dd848d02ea0c9402582eb19ba15aa6b8c58f0a8700042e885429a730c9469c43fb80fe0fea6b7c04b00c135b6224850499370c940e58c9a9ad70ca41c64d69864a072464d45bf8c3e16fa2fac4e308f614022c6c07f0b1917ce2ef85b103d1131e2fa85f285a70b0416984c6894312841d284c29acf0ca4294849f0a41359608781b903cd16460a885910c3e358e2d381e699bb187c2d386030ac6079c25c80c100c518561928cdc82c3058430a4cdb835a012c0f18cdb19e135860e38ca78646329a6acc2eb1ab133de1918cf69abf13a468a4d5d84860c426adc4e31a29054e0a981409a7f0c7c18b84d11a7d15ae2b5861d00d60c142864d5980c2159c25b41618c2e18120afc15f05a60582653cca700d5355e1468465053d355624282a49aa706840f1438d839e0e326a8c06b19b6079a6a7ccd903c935361d0860499d30c7c171831719d133061488cc08b43185c2d04d4b851a07ec14d4d498c3e16422e4c61f0b920ada6a3c4a509520d426a2c11d029d33ee1828cfa8b6316cc2d84d058bb606846824d438c4a17062fa85c09a8312142804d3f8a1a340c1974d3d85ce34ee1ca84b89a1f0c8c0e68d0e86570b84145832a89ff0e9427f84df0a0113fe1d8835107e2138427f4d1b8b4e16bc30f85dd0ad6176c68d806a9a7333e402585df00d615d62d985748b2b18242ca4d378bae34d630485649a67128424e835099d7187c6754cdd99ba01aa682cd0503c534c630b861509f134be27185009a5b04740cc4d2b8b4e16bc30f85dd0ad6176c03582fb065d336666c861c9a1b34342b54d2989ce13941a845738ae634140f24d2785220a92692c317063e169c2e9861303ca0cc421c84f885430a441504d238bba176a690cca900c1347e0258cf099cf0ec46734d1d82da079a68dc2ad065d344e238847d06a111de08881e688df14b424f832908de11dc26e8d129a33049c0cb4d1789aa068427b4d15824e0662689c51f1a23104c20a83509a1f100c2874d0b8646342a686c61f0ba533ae1918cea9a170cbc2e9861f19d715ac30e8cea99db0c8c6764d09993a078c683c5db1a0b17742d74d038ba6340630f861c99ff0c8c24c81b50a1933f62e98c9c99f70c8c24c81cb0a1933e6172832e99ef143430e861f0b4e078a676c31719ae33b430a82ab0c2e17541974cf5995e13da679c6170c2933c619281ad00d201aa677c3a3193933b619184d119ae143430a86170c4133ae03582b50a1933a627b832f195f32bc30a4ce7893e0ca41d2835109ce104c28f4ce588de11dc1a84ce38bba15ca670c4b719bf176c2ee860a99bb078c66dc56b19b3187c2d34cd789a213da66ac17705d6018a2bcc02b0af2183c2a5438d89d212ac290409f80fa0e3404f45678c1617742b34cd386c60f12668c2f105a9333e2518ccd85e20f042644b5f81522d7a665c21b0011081e0f68299040d33265bc856916b203a45c344cd85da0b5204fc021013d131626282bf09990d1e1a3841c8a7314e4000453b8a7600022b4cb7900f62e1c06f80ed16d616345ca420f83e6083c1fc84850ad1331e1ee83108bf717ec30885e88ad307cc1078cc10b15152603185490ad117fe23680450a8a17fa2fec1f3041d16de2db85ef0bf93316307857899870f442ccc3d30621059e02b81668b1b0f5406b45418a8216322c4c5890c1e16622c5c1f306ea082a2b0c5190a6915162a285608af715ec308858a99830bb41524cbf80f60dd40444cbd87be03621fdc3db01ad0fde1fb833b07f532ee30f856a997305d40b781770f4532de00c837b0125036e1ea80da996b079c30386090b5532b61938cac99670f7406b4cb1833a13b627684eb06a1090610c821b014108f612082bd0479171e1ec83d706210e8e2ea83a18c2e171a19ac3a3066a0e82657c6170ba9170e12282548a8f151c2e142af856a0abc2864cad842e09d2655c4e30a09108e1ed80da8843108c1a08420995315ac30f8562994f1434652c5730bba189a651c0d707ba0f7c1884ca185d605c425b4c9f8366326a64ec31f05b20c4c1974c9b80a601aa64cc2e50655) (ReplayFast.packedGroup 6 0xf6c0a6454f8612153a2c3c2d91c29153e093819c829b0e2c21240bf8a9e161a05cc0b9164a2bfc05a8ac6817302fc58780b9158902fe05880bf159d052e0a682b5029516e601585b90aa93a26207850e9d0b084c13f826894d33a1451c827f14d13a1e1448e86850309f41408a369d0f0a0c1458a329d0b09ec1428a409d070bbc23c82a09d030d8c1b584c29cff0b8413f832c9cbb0b8472e4e7d85c20cca73dc2a905660cb4686806a84cf0a0c20086250a160aac158832d1bc6099a312c6250c4e1704691826705520cb273cc3d51ccb0dbc1fa4dab85c60ccc73285d898170db41b8850697f70a146d54bbd977a302c5ea80dd18612ef65fd80df01d22ef25fdcbcb01c62fea6a3c6b30d6a351a73bc4dd0a0539d63bd83950e792f165fa8bc501c630aa739c36f011139c67388e730e860a243974e7385160a143ad4e718ef21cf414087629c470b647114d8185c60e5c6c0832e9cdf09ac17b832c9cdb148c29284a91a5139ae1df8d9a9cd30c541964e67862a0a241964e29868a0d2420f4e1b80a6124417181cb1b8738a46cfce1b065d07be0058d9100de0bfc0338065002e0adc02281ef1b3d34ee2e88dc29a570b8c1458d2b1a753996263843c9cc738ec2ea4e6187260a3a72fc2ed1b35397618b832c9cb70bac0304dc39b86328272cc3bf047d35c66b881249caf0bb411f4e5581ae0f6c1ea84509ca70d041e14e519a8e14921f1c4d509ed0bf6172832e851f0a1418b82e5063e3264030800b044a08ac2e482fd051e094c1f185cd0a8a01126d5c1fb0626170c2de8daa999f38446674e4f843e09c22a0c5410249393624c8d3e99c333841974e4b873e00ac2f5c5530bd53926122826a9c5701347154d2180a634846674e4787de13e2722c3bf0479390e06e80eb01d23032720c0e301ca30ca71fc04b1a42364271ec2f9065d0a7e18c829e87030e0c1c082d49c7716f412c4e3981c603a45ff4e37809a018271acb4d09e22d3a719c1fb053938c617585d11a6a12e415a8060832f06645ac81969c5f138c2818e2d8b1a0672715c04b10c538a617d82f9194d389e0d980530bda078a712c3a50989388e6868e149c430bc41dd82389b3b127c2908d9d0a49387e20185109c3b327470dccfb0ba535566aa851e9c3307dc1884e179af6337c64e4e1586260cb2709c41704ed38466868c9c9c1f329428843b7876e1312706cd290a3d382e1ef80d69c1332ec6b44c9b8b2e165467186231935381e03481c709b6342a702c33b01ad380e27481989c0305e41cb84ba9bff0c0c12c4dd980d237626fec3bd098936961b6820a8c37014c6d245a38b46186a6fdc5750c1937e6691832e9bef13a42934df5859e08fa6f9c21704ed17761f985dc9be30dc41064def8426328a6d6c31305b20a140fd8dac9bdb14b424f84ca9bd714a426e8de9893e147a6f3c3b706a137961ba85fc9bc717042ec4de184f6328a6efc1bf00d2333a6eec3910965376e1e783f49bb3071c6c84dd784b20c042794dd589c637326d2c0691b49374e27485209ba3148428f81a707fa01bc1358dcf8b8215c26e6c5030a020c441b583d307e9372e201850e894f0ad425b412b894e04ac22c4dc9860a0c8a67dccbb1a02326e67d8c9a8253015409445679b72159c6504dc789b6371624683229b87116c6934d7982e235e26e0c21704e136fe1768cf8894312846decd8b0a0136ee0fd8dae9b7301340b880628bd3123469f45cb873a172c2f445ef80ae17ba6dbc3e1089d36d6671806e9b6717f41b683710a0936c622d85049b5f0c4c2328c9d07470e8c14d4d039a060cba6d6c29d074236ae2ea832c8bef151c2fb4da9891a369e2688322825304a401e4d4d9a9a0a6a6d2c4db037e329a6d1c24504d102861c580a08c1f183c1534d1b8a8617320b3c09702cd32de2e88cb71a3636860fc845b054d367e29c855c9af711946504d2b99be0cca68dc3950975339e2e98332996f16ec2e88395045e0ac425c4ca3848a099a30fc12702bd185e1e0823c8c23021c2fe460f8b16050a304c00b007e181e01586018a7615322f8c45b09e517be02a800889ff14bc27f45ed863e34aa2f2c31f1a35178e03f8ca28bc301a46bd45b38a5a339a286c0af196d01b6192806c812301d40484333863e0cca091c0790245049603c8124812701d404940d380ee034a102c1ed040909a61908268853f0a3414f429b851a0a6a198c31f06610c8e191850c80e30c94038406f864a01ba287c3230a1d142e191850a8a270c8c289426f864209ba136c32104d9099e190826684d70c84135408580e602122d1c5b30b4514f6300853c8a9f18042a745cb8c22172a29dc6110a7516d630885b4856f182415b45d18c12181a29fc6170a7d16f630b85bc8b0b185c2c243078c3e0c1a2cfc61f0b3d16962d285f08b9f16942f645b98b4a16e22adc5d10ab5154e2e885528b3717bc2cd455f8bde157a19bc60f066d14e63078538866f178419b45cd8bca0cda2e5c5e3066d0c1e2e683068a7f173c18342b78b960ada000c53f000114f629e80009ac3123426d80691ac1025603a809486570c7c1954ccf80a601ae192806a99670b94196c31f065914461918510994312446504c9f864a327a0c2c185199d090603e824096b301fc659442380fe108a106c1f30419116614a8458807b0a5c01e408980f6)) (q (ReplayFast.packedGroup 6 0x2d0a210c0090e5a1c5c33b86bb1c361c7a1b9c0e500f602d43d880090692035a0c9c309033a2c9416582cd02c63a6c41e40e581ca03f6702808881cb0394044836f06e60da457f836f154d03961848133033a03f458a80e481fb0aec65f82a3061204e4099819d0652074c0ab818301fa064c75a853083270c2428080a515ba2d3c46e88d708ca237a07ec309065214d42808ea315fa037c5a040e5965a0c240cd8b44817300dc2078ab681630c2419481d70b1a066a052c0a5032621242608b2b064e0b2415d8b23155e098405888f1084208fc05c844911e60a2447640b989820b2415d80a516562c8c5578193109209840588421047e3acc07e85771d220392058c0b11d6602e2210c32711e2239414288ec8327029407e8b2b0aee2b3c2108b1b03262bfc09b80e4898313041a485770612143406b819c8a1b029407e857706522aaa072cb4d01ca2b1c0ef8ac48983143405280fd0aee130400487b185920ca41668023012e075a286c0b50aed130618484bf810201fc0ce40e5897e2ba40728b38897f038c0778af687e701d4286439d8076002c0edc4570bfd02d6166812d007902962bb80a50302061c184832903ae06640cd81350266163428285310739029647480b5116a05a40c184c10f6214bc25f80a507e6022c2bb8843023a21140d281db16052116194884711fe231c0dd8c9b0295076e15d8d270592076c11f8b35167a2aec5998aa9041208b4597829911cd02d61f980b511d221142608b18816b23a41f988f715aa130405a48f7816621142608aac91d302942bb8843024e0622422c0b51d49210e18483291d5e06621f9c577061204cc0448e0503390e7658c8ad501d22d02052c3f3073a2b741f9839d030615dc1848329098202940998e9c873b060c0b488b5098212fc3d8852f07391ec619487b1022e230c3d788f7108a23f402682e5037612646e147b1864e0ca43d888e9118223c442188fb0376126420088f583ce336428848e9864e0b2415d8b0d047e3a1a3d8c32911861ebc47b884511fa013417281bb0bcd0e761948533084e0e7458181a5108e23fc47c87b103760b9402585e78bda079a1cec4ad0652042c1ce81a5108e23fc47c87b1118e0a9417288f50626367a1cecad9166a2cf403a837b06aa0e742f38cc50a1a2aa245ac5770bea22d21f9ceb707e623a445acb191682042c0d288b491d33adc1f985770612140409a8e2e87e70ca429a85311d6a2ac41f98b4d01da03a456943f3864e0b2415d844909fa0fcc0ed8b35166633e42fe88e9165d076e2bb81db01be03a45608acd03260502558c32705920aec5818ab108920fcc5868b0f19f217f458488e98472089c4744eb78652044c56e85350a622c0c75a8ab10892029275ac13302723ad256ecadd163202ac5564577865207542bb4eb5861214140a083f3011138d606e8aca969b2ce458180eb15952c8e5868b3303be2c8a58dc2cb06520aec2228b1a954f2d0457e80e7169902e605c808906de0dcc57f4577954e15dc0518b15168b38d45a280db15d6038c7398acc9c6b039c0778aeb159a036419d808895630c24589850501de38d2553c57702262c0a2bbc0fd0aee20f65968b0501da037c55845779d36060441e40fd81fa2a9a042c57701093ace1b480888be717cc64e4eb1837606b43f74ab380460022558cb4501b62baa557cab11566077c5574eaf82ae075a756c38501353aae22b81249d3b075c0cc4bfb80d2364259dc3290a620ef42994b2785ce2fea58dc5351676132257fc30905960ca415d85051d392b3e184819d029a2c9a555c12703ad2a9e5828b1f03be2cb22bbc5530aed2a7e1a083f4816b02d455580b3159d02d605a8b1a84cf09142688266816f112466940b1954e02c456280b7154902c605e80b1153d2a9e57f8ac701662a9a749c3290db61cb438b8677107e1c3a210c421088e3a4a752cac5154a02ec5874ea3865214c458c4b2b96562d0274dc3291d4a3a6c0e08e9f9d3e220a74dcea5065221644be8d15838e256a58dc0c1153d2c561948b151a2a3a6c58d4e958716026a71ac1391589345668a8b159d2a2c5268ac329163621a45a3c1cd13912c6e19489331d462b6c58d884f036a212a58dc1bb0396240a58ac329162a248c0dd884c962b0ca40d681af10a92b6e1848d1495af0e1404e4abd9c6a2d02052cad7014a2af405a8ada814b02b40528ace95af2b1458780a915ad2ad600b802a8c37126430d4107857604dc69340fd96362c0c0ec8afe81f703ec55a80fd020d2ad655a8b0481f72adc5a380fb16293aa617089fc9d4b3a94753c1bb036a06bc42b4ea586523a5442a81b312212cae59581df16312cee19484fd0a652c9e18482cb06520b340cc816503ad212659d8b1503be2c9a41fc3131c0d20f6194883d0652212441f81c711c1212619481ad035e21220e0c1cb038221a2751c3291226213c0e389329d4307540b14e158032385274fc1bf1391041e0838aae956b03fc55a4e9d899214c274dc1c3038a220a74cc38b01393a5e19481d49d2b0ca40dc81b7035621d2749c309065214cc29a847b0a093a460c9813a9637076c0ee8b1a9d1f10c41bb839e9d1b00740828e14964b0ca459281d6907b232c41e8e8b8376235270ac37d01251086193832908861082592c54f03a923a647488e504f6238a0a6c3270652) (q (ReplayFast.packedGroup 6 0x180c68083ff1b5139ae22d846514362d040a045a3944a27040348e3b125a135418e85a29a5b1f4c029882f03ae34b464d4e698366158c69a8cbb1a9216ac037815101ee079a6e7c1a50216308a589c1b70366242a306c60d0a0a116c25a8391089d18360dd848d0c06183465d8d010b6214446e281e701fe2c4a56dc17700960bac192848d03761344191848b0c46189c301856319c612dc66a806108ca07ba247c1b712a5122e65d8d0115b5111624684e307fa144431185d1096e116c69784450a090ffe0e6892c87cb0f9469e8dcf091e122c1ff85cc9b9f0e54143843e960709f401b8b02843f17bc04b821f004501c613e803700e2373c5814e63809635845134e418ff206b43f34e3b9c7606dc0d6891c9c7727040e1892c9c6b23643d68cdb119d38ce0bb85f69c470e2c0664e21867a0d141e1424f864a01a426a824e963f34042884b1d87d6110217bcb1d163e0bda64dcc9b0396053a702ce0b062138060a7811d0339064603b807903210bde2f1819a84bb086c266425784ae0bdc12e4dfb994237ec6ef4de7890a183a6d8c4fd1a8f36c46a34d5785ba355a6e3c2bf0582058a6acc04b1ab1370e6ae825890931344424437186e217f25f1c0e917c536ee09c8b40909321246d44db9865232f418884e701b136c61b5836d054d0b9e16e82e714911896122827b081e18942884daf85da39aa6c9c27b1cd105860b084b69af3358454b4b4199822d026afc171092217442ca8ca1029e116c08e813e9783303c5ff80e91781353626a831d034632a4309859f1a89351e660820b054d35160c780d10f8134ee2ca8d449a4f07e411e4ce183862fea2d1cca9034603442d14ca989aa32a22d1c5a3031d334e2468dc51b522c9426d87ec998b071c6e34ca98346391a60ecdff1b212f1e20b84dd1b26147a5ccce7b045d2cb61f784f28bc3288443e87fb173228ac59689771646174c6808cbb062a2f1c24685e1164a270c0d38d5a965b1fec5cc8a2b10fa288459185d71a6a17442ea85bd05c60c544798ca111ee367c22d8391145a137428283e1165a280411e80b105da34ea596c315050a2cb25fecdbf016208f25ccc87d144212b42778537062a2c8c2eb85d319762e644bb8d0117fa2f1e5e38a2c97fb36a40e6892e978f23b45cdc9c317f6070c4974b999a6a174402582e3063e1c64248817111e6385c6508d9f1bbe35bc0f78a1d08b628b44e181a71a4e0afc6e9424f99e60e8418e82dd08ca0a6c12784ba969f0fbc46b43a3850a07ec1d1832c969b12346704b4587de064a307c60f1a4d093e12784f2968705c46b7460f85da183a5a0c58b054d2cf603d813a966b39e428284e101b12cbe068818e965b08ac12e4b2b890a183a592c10706452c8e18a82fc963735bc58ccd3705f92c561f08db096270c140364b0f898e16b241ccab710712c260d981ad12d52c167538aaf10e917de0d08cda887b101458185f7087923d6088848d080606e447a4b03880a392257fcdcf04d12b7665d8d0115b92bf60cf8cda95ef01a40d68d5095d7116c0a0461d891a06ec0f38d510b4e0c1430e4ae983ce35442d482fb15c30c0c71d4add83762b6e6e283051b212b660d6804b17f632a466a4ad59976340403683051b8905860b084f295a72f3447e8bfc959f1244246897c959b2e745cc80e317352b2e0fa829305a92b1e30880ce953f334c1b18a9e958b30b45e380ef187d2b06040807d02c92abe0d68aae957b08fc11d853f86ce17f225dc28d063214fa1f2c28707ca07f412944b5896a0aac25d4abb86320b741ca81fb1a9a12ea339c6710ce60022344c6890d16002255bc8ed0fb12ac618c8e32955f06a40d78866955b12ac6a3456785d6159a554c2e11b752a9e1758e00841f0db41074a6987aa0fd20e0c1b5038123fe7438a6885030a0c14048fd81ba390247dc2d91b5d23de1758d7891e70bac6dc48f189a233fa476c1cf1abd23a626d81af1b8912a613a821f00110cae195828b0bb2131c22044a5895212946948d110a45133614884cc85a30b441608e58854707cc15148e7848a3a1246fc1f303ea0bb411d48dd88f6141a46bcc1d188a037c63848b585ca0b7c3b548498c4233cc279484788ca325a422cc8b188610b464648438cca0e54325483d9cea1de23d8c1c70ea70c8c399c2b500d51aee27185028aef07dc149854f89c60c42286c42109f713ec13d82850e6513ee3a9827f0e5d13d618a827b048a398c2c344c183ee07d4709442183e607d471043739c4601aa1b2c1771cb50b362968de885970eb46f3419389ea0be427d414d806e01b2083c2f9060a34e207dc0fb020e2ba40748ac0820f037c71a40fb96062b140718ae081cb0d9425e83c8816b2d3405a80e901de2c4a05acac501da2b4a058c36d0bf9021e04380b116062b1407180ef15c2163458940b1810e02c456580df01da2b042c68ad28163021c07480dd169a16345744087814a0b2419482cd00f603940438181030e04cc061803d00461082043c3090652021c058854f03ae066a058c0e5010e064c0838e9701623a6c5968aeb01be2c12058c07b014a0b2c0b381291d260022043c0d501ca021c03d80a506120b2416682bb016a0dcc0cc8adb026e041c2fe823b09820024011814d0162031407d850515fe2af449844c186521cb433b86bb0e1e1c1437f81cb03f6) (ReplayFast.packedGroup 6 0x7d466542f7824e0bda247c1b70216079a222c1a516890f962de8cf31bad0bde0c0813e853f138c0938e2c83db137450b87070e1204d20ccc5ab03cd04760dd81b7124503ce0db891e81cb12ac28f4077838624ca039c1c31255018606e8bd88087134426a89c88037006c3fc806100e620b402187d300a606cc0b7849109c6029432f86610f8234b4085813503ce20a42d385ab1a9216fc2e8814f160634f408e881f101206746e0830b1c09010e27180a50cbe1984093819d008605a40ba87ad1c0a0b1c162829702ca025c004404391da20bc3e0810b09c6049c0ce8d5b034e23d430e8829055a11142c6860c800300042af804280e70c74030801b0ff206941f780730fa605bc0d98053043d01ce09388ed105e12340dd84d1109233dc22d8169027d01c6248816f096d018600d87e71c820184038882d0cc2197c26e813510520fac3fc86610cbe137409a8829022e1f9c0cf8e410f8203440f285a90b0a03ca038c0691a99018600d87f90fce20bc47486210b42136c0348e41033e3512022c31d1951006e0388061008a006c27184bf014a15dc0c58b1302ee012c25680e503ae04d40a98d5103ce019403385a70b5632ec6a485d11a6a01bc1b28cd5002e002c0cc807301460e5c5538189184e116c54f8caa80e7079c2d38cbb00de005c2d485bd0b0a3544033806506060bec1f58ae904b60a1c0f6802b0a9614e4039807701e106663ba89a70eee150c248814f1942163c7554153822e042c4a741358a56140c2ee859281cb138c0cc819b0b1a0bdc09a8caa80372c4c0bb804b05d60c94090891d12c61bac373810b092235440f38e6905fe019403385a70b560d9466a82b7197635242e8800b003607bc0a78ca10002117c2a0404580e2018402280a5095a138c093819d00fe15dc4768d5b0252054c2f7858d07f638bc06b85e3001232ac29a834105720b0c011844f157a025c07240459c7601c4030817700960a7c2558afd123a1bac37686e70dd2042c2c98d5103ce27b417d830300ca019c2d385a90b5616b41f58cbb0b7a174469a84c700de0d9466a80330016000429d85430abe15341f2804504b60a64553802a853f05dc0258afd123a27c4085861c825b044c0f4407180c201c45898177009612b414f8189025a26ac4a888f90922043c0468590853f028c0308071162605dc02582eb064a0a7c3bf877d13562544248810b1cd235440f3836519aa0bfc03385a70b5632ec2e485d103de006c47b82250c110a7e0308b1302ee012c10fc31d034a123a096cb1302ee012c6e781771216357c0d28d8680e3018403888ed053e05dc025812d0ad6187408588b0825b04b40bb804b152e087c18e848f87de078c30a83ff8b520c14698429f895a23b429881770302316410fc1770096069454b861d02162542096c1bb091d01c60308177009638ec038812d043e1bac37389ef123a233c0878d5103ce019403385a70b5632ec2e88d3500de0d9466a8d85006e00cc00589d113ca14e410b855d04ea011420b8465154e27b210fc04b0bee2bdc4a8810f11f104b60c08177024227bc6e7891c824305dc57e40719c7605dc02584ad0a62075462d818100e2048437389ef15b627c2090c1a11af101c60bb8cdb1c6a15ac4f84061824201840b8897502d201c44768a27024e356c0d3848d09c6067417584ad027e38bc2c6845b09160fec29a86031bba113a038c92d024201840b889750e2e1c4c02589c11c7601a409684ab0b2617840388a1517f615b42b883a1098e1c4c38b817112ea12ac2c985e109ba2704496816905d6379c50d821f07fe0fac086805d053e116c25885010882146469d43ff8252034408684a908462d8210fc4dd0a4e106406c821f01a201745d2421f81b203445b34161843e0022096ce6313810486030817112ea28942d1812711da289c1ff8e6b063a0fbc424406180c20584496812111da25d4248804b0ace32ac697852b0bc224b447689750392138c38b87130b1a06740cd811d025a14640a784a90b2e28542a38b028acf072424887150e22012c175832508b6121465085671ab2286c3018605051a0c6465d8d490b920e846b4815100360a6c033808d03f61822090c92d09c60bac513848d039a122c30184b708b632ac2c6811f833a2aac0cd406185d6058471d89c100d213bc02584ad125a01844ba81d10922186c6ef8dfb1a42289c2b7845b09ba174469a85950a02357c47b88f3029e14ac0c483550016047408f8121028217fc6dd8611166a0a640688c1080c324b417581611c76270403487170e26012c6b08bfb144e15b42b78571095616f41d085d11a6a131c2c980610bc201c450a84dd0e261c5c2558593125a270406885e1021a326c0a98a1b06320fac1758abb08b60a6428085191a7611041298395048637cc4ff4d3b850e32b44ff4abb86322aec14d84b513fe07e41c8823c82a712146f38b4102a5326e255852708462fd22c9c4dd0a56176c6aa850082c324b45128e7512ea39e469d89c1063a012c1f78c9b144e13a40b084650b26286a0b0c49105d632840b08603060a38222c9c08709220a4418882430bc6067408e814f0b2635242de860304b636846504c9b8922212464d811d1cd539e673a8975039224b269dc1bf0922012c6ef8dfb0ade34ec7354e75944a0bac2d1812711da289c2468e6b096e)))) (q (q (ReplayFast.packedGroup 6 0x13cc23289730e16124447981ef83de2d0a162c4e90652066c70283fb058a37da1bbc31705220c44702824303360fbc12d81a703f2041c2f882a686d734d417183250e02249c4b787f300a62a9a147c31705c638bc2ea8cf30b7a174c6808cbb0bae0dac147845d161e070c7038932851f34041b58377062e0a3c0938463024e062c18b83ef032e069c6d481070c0611942794463810e0a441f785e3023e133c30784f31b762baa1bbc9270fe62b74509428f9a6a174471f8377051d1176669880117f627221bbce1b0922014c400872b0e4e05c465088f71c2e116c231845d143e33047308e34851f1f2c69a85d1051e05a4734428f959e25f468084d10a16012c35b86b905c612e425b837708b6118c232845d12e60a3c6608e349cd325f426883170c1e39042328e688c1f183c22d8b2c9a2b05d468a4e69862e2cb2731c5e503cd0e9e1d383509c8f0b8c3ba891d0ba625ac680855c9c8325cc70d8a1e9c7f284c70d896e9c770fbc12c4e3592da386c5034e2f8eea0cbc18a8a109c5b35640d685d319762fec2ef85b10f8638260cf8e089c331f944f3891b02ee2e92708c2931c312bde025817715ed382608581e48bf316bc2f68d2300961dd42fc4dfb83c607940bb810b0f6d37e60858d7c9b0b0c5c27c4d7d834a079258fcb1f0ba5182e171882d0c16373a50cc7f500962862662c7f100963612394c729198a1b6266bc31719ad2cf650f8cc5137d2b1e20b85368c17141422d829a8c0726fc4768a1e8b47020459e4595862e15ee6798ac68adf12b4284848d0a6a168a236c317158d0de66be8bfa815b02b40b782e300a606cc17ac5ed0447045c0f340ad85c6180c0b781b30c16115c02985ed03ce247424883250af60cbc64e833305f60bd464f856f0ba2165415b84b902a2088c1aa8379015a11b22bdc16f0366079c24880530ba6175c65d8d490ba2377c64f806f02a212e4032801d01ee044c1bd857a9bdf343469e439d993a0e721b2c04b06c937762ef85b1035a356214dc313053523e60d688f8958f13541f48ac69baf012c1b28d6f02e225ea370c6e30dc204d2553c49102e2385c47981c903de2a9a65bc2e31a7a0a2c65b85d6904f1f4470d88269b9f1f9466288269b4732ec2458bfb12d52f1e3db87e116061f8a48cc39117f91a6648c86990d362f1a135c51f0a420ff40d38bdd00da0bec181832d1bc609aa5f7c2fb06592f762b88cbb0b82174c7374b93890a351c28348d5874e08f2098ccbb09162fec46a403d826200f2053cb9317ba029c5f74da1872a0caa312c3150c49361e4b88b031205168e2d185009ac3256c0e18902943328646b089bc8c2b137430a44a5894a14826c2ca071ac226e26bec9b9038624926bcc28b051227e2386c4dd0e1e1c3409a45e18bc228326bbc115163923864008e1b0f9505e6025817911c235844654d75836e24326afcb23003522c608b83eb116135660cf8d57822e07926aac00f005e180630080289a9b045c08587c2923f06b40db8117123d35162f281e49a7b0a2c1994b199c7e35bc17d8b188b4b16942c04d3b835a3a2a69cc2131cfa174c2df8de09a63174c2eb8cbb0ba235dc0354d2d835a047266dcdf90b5d18ce087890c8c630a2c66d8e7c8b2705d40bb8cb90c6218cc255859295b3009c56c45fb85c617ea690c053036601ba2fdc5a70b5e340469185fa91f306cc47c4d15821e079a584c1bb1611336e66d85d89a0f06b40dd89d899b7131c1cb4ccb877e14d265ac0ab1c2910fe0d9882e872f0e5c08c843e9937340465d8cf10fde06ec6e2830500d5309e476898e982306b448a4ba5836e11da5b3c1110f752d1636f86dd0c7227622a3c1b712290dae2a3880085430db41b582a0966b005c3044b1b859e0afc72c4b0f92262b744e44ae9940e07344924add891a07345924adb84f600dc72449f193e226ea563c1a309f12aee1df8ac71c892aae18b8d38954f0c5c58d4a9f809626ec6b08a1293e3070c49345fb9c7a37122fcc8390fd90cde19b85f888db11b42fd839e93cb38445fd494f8636119468b491d91c60b8c3ba85df0b62175c2e885d31a9232ec248816f0366014c3058603193e054425c81e700de1174032801d06f602b407b857b824a15ec04943938726346a47cc1b71201238e17187750bbe16c42ea8cf30ba6167c18b8069035a068426a818f03ca233e07084f89163079c58784408ae715cc035484984f237ba417c1b70f6920b617181bb091a012c56e81070eef174c3bb8ca6903f0b8c3ba47e78636355a3e0c31b1a2d1eb63d68a39073623ba3d6c397072a238a3bfc11103c91df668387748c171244029814f0b2e348c671877c894f078c2d584a70bd9180e03886030c1632ec691877d993e1dde17d832e8eeb0c5c1974715836e06cc4874711836e04446a844a7855a129a383c1b70f6d1bae13d8da28dd30b8c0b78e268dcf105c31b465f8396345216ec2dd06320a6a31cc4dd0269159e2b383108003080c00046378956073c6fb420d86da08320f0c11303c118562958d7c8c231374295860d83a21482302c1191ae917fe18e81a51c8d11d6241847506a1177626e86370c7204d22d6c45b0969168e22d84b28b2332d425b454b8376152a2b3c4e90336157e1ef824c8abb06ec6d444a78ba2129a2a5c1b70f8d151e6d481cd0f7115061c888f68a73) (ReplayFast.packedGroup 6 0x16f42d884c7032604c4127823d0722095414482c5034e22c40bb8d4d163909563ea8177091e2432127c315130e0fac08b82891616370a0c9c31513420fac08b82891b42311422089191305023e47680ad131e32742ef85b1011d055e00084e3010e064c0ab811e844b204c4168a7282af049c6ad812909c612fc2bb85ef1c0a002406b82c300460cec0ab8097011204ea0c9c2e300e602b40bc8315065e175c2e885d50b7a00042718087095a01146d981930262089411e8391049e391429a856f1baa2c5c08b89b2849f0e442568eb3031232e42d6814282630c540984225931a20b43e64193934a20b44134179933220b43e74073800205e40398193044907b61bc89b883270b8c18a832f0baa16f426e80870326093c2f0852b0c2a1c3428181ed07c213d2127c31505120fac12c824306222cc45a58b0b01be036c5774225800205e426e807313761c1438187f3026a08946df824e844b17844dd82e313f2089469e424f94123274112c5d3197627c45fd41ef85ba31742588c82832f0c5414283a303f6116c28283e104ad05e603982e303de0c5419785d31a021ca42ea85bd00020c940bc84cf061e138426f80d9032e2cf414682251b82286413d824509ea170c18383eb03f201a42f0823d0db60ecc1d3422585c607bc18a832f0ba6340459e85d50b7a3314104828503f6095c63280e71829065e17181ef062a0cbc2ea85bd1b7e33e42428cc5057a0a9c142827103f2170c50c417985c607bc18a832f0ba6340439485d70ba2065c0948087095a064c6d98b3d1c2200241128cc5047a14e455e82b902f214d46e64179872239140bc845b1ada14020bcc4b3096a12340bc8800844b0b8c18a832f0baa16f41428b2703f6286412a82431c9d07be54f87f2832f38fc4708b230ba632ec0cb865f0915065e4e48ddf12f9064e5c984851b621412098c28503f609545a48d5c80e7000427184bf010e15dc0228db300e623b409a85e1058a069c09887cb0fe61fdc029831505120fac64e837315c21752098c131062a0a241f58b230ba6175465d85bd183904c64b78a09092205c464e8d2b0bae27e42e88541047901ce2718db3097e021c2bb84ad00e60a7c09485ef0a0a140c08f8009090614d41fd8e0501ae113c15c82c3068208ec0118097079101ce7208c9d0ba63404470807302e2240c56e897c80e70c941468c9d0ba62b3c171804b0b92175c2e88d9709720e44112823d1c6901165c984851b6232aa000c07300020114098881b0fda1f1418a8069035a17947044131809605dc0988d5f0ba6177c65d85b119e2123c490413182ee2bf44ef411d836e01ba039c04500020b8c05680730cd2199c40d8839156e152c3e287d9062a12343128129065e20842e98d010a22033e1fe84a880e7062c1718177105a033c476871500e6243a067c82d02ee062c1718959036e01ce2fc848e808b011417187750bbe16c400088e3023a01cc06787b7036e06946fd40cf85c61dd42ef85b111c6012c0bb8131043e238c17187750bbe16c40bb81310baa33cc0db81a7095606942ff844503d2133c22d8465123e044c2908527123622a42238b410302033a098c48f122d01ce17187750bbe16c4471891d0f9201cc480411d85c61dd42e98d010aba177c2d888e3095a14c472387ef02ee04740ea892318b634540c08130808b0b8c3ba85df0b62000448e804511da023c0c987b5087e37e20c9c8ed09d224740258177032e119410f80a5034e06dc0cd890905223812047c7cf00e6241a022c00105c61dd42e98d010aba177c2d885d519e612b4298808f008a064c3e3854b1a2a1ecc17b845b0889064e022812705c61dd42ef85b10ba634042ae808f009605dc0c9419785c61dd42ea8cf30889064e0cb81a7043d011648e82e30eea177c2d885d31a02157404785d71a6a17546798cbb0fb6244436886d3008a012c1b281b7134a335468a8d9100de2aa403380330c11023e4a6881d00e705dc2474045933206941f7819318fe116c6a3400185c638bc2e985d71976352468085d11a6a00043ff893115ba28c467089c700961c84391818b11da25ec6eb849102e2328447981c9029e05446b4800b08ae00ec04780671ae1000618b82e31c5e175467983a10b7a174c6a48cbb0bae0a3c194800103de12ac02280730fe632a43ee40738bae174c65d81ef02520c5c2ea8cf30096041c5fd806f122626ec01b89bd00e626fc2328b2c80e71b6c36c85ef0012058412e88cb0aca26e2022c28f05c638bc2eb85d3197635242ea85bd074233cc00081ef09560c5c2df84ad034e27c40228073137e119412784cf1659093e29085270a6e0ff420b836a80e7093c039404585c638bc2eb85d3197635242ea85bd074233cc147800113e2069c0f784ab02520c5c2df84ad05220ddc267830f1b7201141f789130db21b6c279800908b6393c5a08d4706d62b4c07f8acc86ef0c5c29085270a6e0ff420b8ca906d7244c56d89bc83df0dac0f787cb1bbe1f720f7cd3505c60c940258bfb12b61b5c24888f31c2e07ba1b5cd611bbe072448941c38386256a000c329062e23b4274836b06ee1f2c32286430f72014c2488d6903920c14033806500de00cc22e87f711f600043f3445d8522183c70281691c010dde476836b09d20ca41bb804b11da0c5c69a82e3064a0fbc16281a7020e)) (q (ReplayFast.packedGroup 6 0x34046918e3d055d08ce1cc832a844b134427c41ff839a07fa111c1a51aad08360b581e6840711ec2948d2e840314b46b5411d806e04720ffc4d11d12072c31382ad03e3348c3ba41cb83963a220f7c2e502da389a0e5c627006e36d20c9c4d10a1d04d62b18d351976175c09a41919bc609a20bcc31706262a320b0c1cd0806041c28786270283348c671813585fa0bec6c8413185ca012c0e584991b3e041c17d8ca682430eec11e405f804a010402f40f3839a3a22047c04b00dd01ce172877480a3041c02582e3091a122c3bb4049800201cc0478131009203cc02881ad00d236fc1718121062a0cbc2f28e2c824306b403481211bba3274409804b02ee1c444a2412194da279440b4051835a01246df84dd05c614ac280845b00a2164c0cf84a680a32c6c028861081e70004039808f026201246df82e3024204d418a832f0bbe16c4079814102c2088c30287a482c31fa4468817702af044c0f34141815a36fc09a814102520b8c18a832f0bbe16c42eb8d350ba616fc65d82210146055c11186410c7a05845e3415785c61fa437886ef13ce012c0bb8d6f19aa36440378067166903ce098800100e6023c05680491b7e048426e8135028212ac1718315065e176426381a7036e149c1fe815701e60a24106415780e600040478131015a01246df8121026a05040d384ab0302059c0db81290b461a6c004414185c60c5419785df0b621f244b28177174a240209ac7e113ba276c0bb8c9d0bbe16c45d28916824301246df80ad09ba0b8c29582010a0614042ed831507e2116c1978aad0ba6175c2ef86110a3e16fc2e885b107fa01442c984b705623784247869880a3060455d4049815a1374171819102ae01a40d6804902420c5419785d30baa175c65d859f0b7a0e842dd8cf117f601b415982b500a2013c09a82850282064c0bc87af03e21eaa0c9c0a303022cac412865b0cb21efc1ca802f045e08cc0ff8600826b0b8c056819102420c5419785d3197606b45fd80690bca35644054121835a01a41718121026a1eb40c98d311a7a205c56c88ee832705dc0ba87a8826b04841718181165604d464e8d3d14d904d605181ad00d20b8c2e985d7197616ec6788bfb00da0acc028804f0ca2193440b828b072a1ef41178d55046504864018a3915ee044449a404982ae06b405681910956137404382e3095a14ac30a8b930a3e0bcc1fe8121062a0cbc2e98cbb0b7e33c45fd804905662b2c6f086550269048609084dd0c9e194c09a4157815a064425582e303de080c1128315065e177c2d8824702ae05a40c081e7022e1fa42b288d082af0a141718315065e177c2d885d70b7617541d085bd0ba632ec26e8b2b04920e5470c81fb02ae064a124c285062a1fa44f38d9103f60c0c0c942478fbe274c111c1770445089617187e113ba012c0bb82f484071374284852b0c2a2d145c985010a3e116c1fe8201062a0a1469c83a313c5080626e86e083df02b40c884ab09ba0b8c0d381b70a4e14841fe852b03de080418a832f0bb2131c101828501e608361cb88a8840706dc60842019396233431889dc83df02b40c884ab09ba069c290852b0a4e06dc17181811656245c18a891512360e8c22d8505079e39940a1419189ba0b8c0c88069035a07bc18a832f0ba617542eb8cbb0b3e16f41d085bb19e22fec15982b500a2013c2ee87cd02821f543e881f19a5605a459541ef89ba25fc35f86c10f9e04d45fd8def1325064626e82e30f9225744af86b30d6a05dc5918285026a175c4b285bb072a34ac65b82b119ba25820bcc175073634c20a0c285062a0b8c0fd83a30326117c18081f1048e09240c8814082af0c0c5cc4155833e078a0a0c31305c60a6c14e8231045e119c0058392826304c4047807300020b8c192814102aa0c5419785d30bae177c65d8d011a6a16c40ab82211a5a05e414681ef099e3714100806917f6083418341ef80e6023c000813102820b8c0aa8315065e174c65d8d0102ae34b40bc82210bbe16c42eb8d3503de08045fd8202841b090c1228dc11045080e70487c684031fbc37d86f9009605dc1b28d911b2e01bc0f38067002e044c30441ef85c60c5419785d5074216f42e98d01105a12347038dc50a222b5426b84d9193618ec31f830107fa01440278cad0fc609ec0c982030402065e018840b1a35064e16e8b1504a5055e1718073011e0004098814102aa0c5419785d50b7a174c6808cbb02ae133c0c981791b8a07bc14281fb0412095c63280ed1875064e0008073011e04c40a08155062a06b40dd8eb11a0e27ac0bb8565050a07ec69d8209030231720abc2e302aa0c5419785d50b7a174c6808cbb02ae05e40c9819703df20445fd89d883270b8c18a832f0ba632ec68081790baa0e842de882d1c0e37143ef8301050a07ec12983e10c1505e66e7882d17f627aa0abc2e302aa0c5419785d5074212b40d681bb1d62341c4f5828503f60e8c2b2845b1a76140428281810a6a083422481ee82ab08941898c9d0ba632ec0aa815713c22fec40e4157905a381c3f04155835a06ec4f04141825236fc67c848516560af41608b41054e05040f9808102aa2aca098c08f00e62c2417180ad02f20c5419785d31a02368c3e488e90fb5023e00084e3097e021c2bb8157026a23b403980ad008a0b8c6d9808f062a0cbc2ea85df0bb2) (q (ReplayFast.packedGroup 6 0xb9402884210e3a0a0c2ba8725062e0cb42cac5950ba915d67148dea88c701b423186768a1b174c6c9446380da191c38b81c700d20b945558d91197615d42e9862900a2184464e83330a1a16da173c1f3000e00143408e830d1101b603684630cc1063e2b685a119e6233c0c7406d88c6014431782e7062e01b473f8625066101b603481ad0ba632ec03680370c690b9e231862f035a01440f986690c363a0c173865d0cd60b6424f852909ba093c31a46258c960a0c21086628c370144141850d0cc516de0f9876d1d061e2a231c5b700a2118c30d81af09aa1894025806903962aac354462589aa06bc34182e50c4a1dd230dc68d035a01a4555878288c7118c345861b035e136c231805103e63a0c3408683193a18962e98d011d1219ba300c21304fe1804031823106ae05cc2e5461b88c616dc346446380a216dc0d68d1f197615d42e98629054a118c3088783193a1dca308c4db0802143a231c5b7035a347c65d85d3054a118c45a8611193a0ccc286876c8c231e043bc847b030614bc6fe86950c0b05cc57e446380d2181430d84630d8518163c18773199e1b522dbc60509aa0684308804b035a347c03485b70ada2aac2d08cf3031e0a943b5831b119d1846302868305ca1dd42ef85b10c2118760d5866e8c23144c337460f80d2333a302c53b0d16012c6788cbb0ba60a943b88c9d0f01118e64e86c6814b118c35340518cfe1a943028769014a1d9c38486570ec60b943ba85d30376095402887610bf2177c2d880ff1af9014630287690cae1c243b1867f037601441528764814b029437287630c0a1da430787610626381c33f460f8e1218143b480a50dca06bc26d865703e63a0c3b2860b833e1102052c709014a15da302c60b0eca18143b1460b8ec6182c37284e906523842305c67f0cae1c2403481ad155614ec3b3460999e61f02302c0490cfd180e186830905a918061708d728bfb06b44fa42ef85de07cc74143c98eea0aac6d342ef85de0f221b9c16d06e5178608885e0832b06540ce41998332018a2fcc5c319f917c60da8cfb02da358a2f4c29d1b1917866a7850e86cb003c1b24059800a001c02c8aca894307241d94479804e3622221c4431bb50f7617883bb1b350f267418479181612821b3cd3707910cd600b822b005617ac19a410180ba002c01440d386ce082a016c02d020209841ee80d2812b00641bd80af01291776194853483b7082c66085fc80770a64008803b03b5000627780008bb7067c59745c3837609222dbc069034215ca2d6c4db0a1d164e0d0877d03c9162624f8dd28b070f042a54557839a01b2123c861134e091c2c1849f0aad160e4d98247091225dc43081bb134e160c4d782a5134232742e98d01164a1f522c1c049134d15960dc8624848f091c430453b88f613742948500848f15944d8853b0b06268412389b309ba3502123c9a70faa25dc4168247135d160e29d89a7009226bc1898565136217d423d89650a02137470389b28a77269c2b289b10a7626cc2948557809226ba29dc5090a6a1f54123c9770376269c2b289b105ca041c0a082470c4e143c152847b1342327418985d30baa381c68582550b7a2594181806500ce32ac1f0853b02d205cc4618ccd130e269c4c9828504b114ee4d3813500960b944bb86cb0d9235bc03181e70082005c07f853b1326155c27a80388adf012c0bb861c8acb269c2b288c310c201244d781870faa25dc4c982e50eea175467984ef07ee0fbc0d285ff18ae041c0ee8c328acf0f6412645658faa21844bb8d75009625dc0b989a705ca17b431981e6833334d40cc455d80d22aaa2adc2cf0475152e178823e8a83020403e815e86cb0d5c1b240bb81762ecc05780a68177020c05d80a68a7330541158b6a8907100c2418ba48a3f012400d444b88ce112a289c1ab1c11144623d850b830e37f227fc1b3035a259a27cc1131165138647c84d910ae06ac42544d9835206c442644d78b8e12de1268310878f244c42781bf120506560ca8e04878b0f1c1e284a319a105f60be8e4311fa2fca0becbc317ae03845db412382fa162409144b581f21042259c2e51a7d129e144833083e307c430c448f89a2372a246c2e30bd111ae66d81e4866f0cdc235448b834206ac0f144838492169a233c5b309ca0b32195c31705ca336c1954463822206ac0f2445f830613fa22ec2e31a0623a222bc5a7048e179468082ab1b91111629785f4888312340bb8cf685cf0b9c14e85d2887f11f41b184c4840b09441148204840f0a6410385b708d5048e22b812287bb00e42ad8582865705b419543c982da38da1d9c037074f014c037439b806e06dc0368e7b15fd0e665c7822b18d90e5e27483290acd0e4e1ee80d8828f315c0a38c5486f3105c26e82cc86ef06e470f4373836211da15ac06f00da0acc15a8303060a09bc6a1851286d713a428f436584560812195c1a91aa5058e02b8162860f01a40d6806c84ab06ec12a42f583a2359a173c06909b635fc19942559a0232ec12a42dd80de01b41568bee84db15c45ee85c1055209b2162cb0916090a6e16c829a85830b8c17342af85b62ac214fc52d1b390a760348d011976136c3d8428f83761004124426b854a2a22134c1bb19d50956036806f060a0aba127c03704d5092665d8d010a1e14441828732848f06ec2d385af0bda) (ReplayFast.packedGroup 6 0x3692028c35f040d00d60dc848e804b13742958522800f07340e54005800e00140aa8024800f00140248024800b0144012805b0cea1a0c31781790d160c5c171814d065a175c2e8867d0ba616fc256834d000e0cf400280350d02121c2328d7b192619cc4768530806b07dc14982a305760bb4188867b09d200d44244025804a07cc02d80510dda02e43c18197039e1aa434186c700a600dc38b84e9093e1d64122811d0ae2170458187790a5a374413c84210e79065e012805b0dda07cc05c8783093e0d241a285891bee14b420f40b9804a1c5c28480250d06016c376805106920d140cb8781017215da0cbc1bb09a212ec33040b98d52109405c405984f60c5415582b1065a378c651402583e6009402c81970d4601443ad828300b61b8c20282a71c521d7c01b849f0c6e37dc36081a70425065e0f9802500b2016c028831504f607ac0cb83310ba616fc581869a832f07cc01281eb032e01642ba849f00a209ec71486371bee069c0fe86af0d9e00dc202821384da0eca0fec27b062a0cc42e985df0b7e16c458182230d3907ae0cb805104f60c5402c805b0de61c7419885d3197638a43558637006e3484123419780a209ec02c81970f1e0a9c355419780a2016413d83150662174c2df8b03032e0a3c358419784f60c5419885d30b7e2c0c34e4059800e00140cb86730d0a19f402881eb0d1a0164202866e83d71a1413d8267042501660cb80510cfa0ca424f827b1a7219ec1788058832f0d241a2868500a219f402d86750cee107c13d86370d1a099c20082e70b0e174c2df8de105621594337402583e6016c028842109f60e8c12780250cea0dac01ac3210d1900c626885fe804b014402d81f3084213ec1d1824f05c20dac210842703d60d4c172804b073600c40518463054e102c20381bb020e0ccc0a081350ba617542eb862704aa09a42de85bb164a00d4132826305f6019424986a10c5a1a8c3008307004a08bc0fe819688c71d7c6c985d3197604743584031809600c43af87510d2e0c540138173193100c602582e503d60a9c20584070376041c1998141026a174c2ea85d70c4e095413485bd0b762c9401a803104ca098c17d80650926118c34986910c560c1c30080251a3607f4117446382e6018c01386a087371cb4153869c86a70dac33582a70c690b8621086e30dbe0b846c985d30b7e239c01b869a849f10841cd846308ee0b8469c8353049d11de210836b0ea20a9c35044638842118a1d1c42109f6016c02883fd07360e8c231c67d1a7219ea1d1c42107461cbc17084fb00a20d241a2824f0a121092127c75f093e13a4351852d049d0e8e21084fb00a20a9421383a30b7e174c6c9858705c2118a1d1c3fd0842212456d86a087371b8c36f839585c221242df850c86d7127c296836a86a70a9c3514321881e19ba183c5cb06ae0d4c12942c183623472153c037081e073413682b484cf0c541334231806e155a109c4990cee1a1417381b508022c7c2c341f38eba01443bd866505ca364c38f86870ba6012c65d811d0d5905e60438576829b09ec33e406d98122fe40748bba80b7184403682e30b6e016c024862f02ee1a1433e8e670bbe16c433781ab08ed016e036805b0b6e014430881f31c8a0124317867d05c6364c30e85df0b62174c65d81771a3e079c336810f0cdd01b603685b70ef6016c33288df0ede32742e98cbb1a3e1a1a052c1a90c1d016e052814d00b5055600d8758829b07cc24282a680b7053473885b702aa0b040368e2100a20c840f981790e861de43b6875b04260a342c383131b5a07ec1d185d30bae320c25785bb0b9208c402d866282f3053473885b702aa01b4710805102f2101435081f3072a320c35181fb0d4d05e60368e711c4205e41ca8e29191905e6738873d0e721cbc2c385d30b7e01443508b030cf5055603680510ef61e243b782830b0e174c65d8687060e00dc35640a580da05342db80510a6e055427b80a50ef61d1c0bc879105060e6c72e40a5869a0cf403685b7029a14dc0aa84871c42029441e8781108e1daa052c34d067a014403685b7029a14dc0aa84f7090e38840f98283014a1d2c3b883950b0e322464b85d7053219a40bb8e30814b014403685b7029a14dc0aa84f705060b040d08317065a17542ef8cf30b62345c23280a489ef1d0c3c487790f161db413f858708ca18242ea415580da01440aa87430f121de43c5827f1cba177c2d8866302ee122c355415580da01440aa877b0e8e1e4414185951cb90e6e2bd85d482ab05540368e21108619a40d08c7882ab01b471081f3073613540d082a708b60554674883c873705dc3c08cb70e9505560cf8c78829b01b40a687470e7a012433d414d8c2205340288315048a09fc2db806d02aa1a1c034839b0d5905561708d930ba6340447485bf10920ff42ef85b10baa33cc28f868d0c5e05dc27b868b09ba14ac29181a702a913de18a84d5034213dc554845b03e60a9c340414d80a216dc0a686108c37303c61b80e118fd053613f82e10d46339c0d58cbb0cfa01a40a646118c221d622edc1ab0bb51846036877b00361a0a2dbc71700da1c7c02486768977012c0e586a888c71db4210873880db118c036872d0a7601b438b8705062a014412285b70dfe09fc32383210e4a135433b80691966175425d82a50e1d16de03686470e2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1166633822d1709113611382291711110e15f855a883f2cc418841658bde05921ccc4e909ce34a4728809903a10e3e6dd8de487170af415f838f1c1904161e5810486fb03ac63b43218abe0c42151c37d05463852107c07f09da0e4a0fecbd901d631fa080c10103f9021600b8085005504065c78b3f066e0404190823d17fa083c1fb83cf08a50c8663a8b8f020231e41168c37087639cc051836f00f6162c636800f06ae0d7c5f680c318b20e641e78ddb07160fe420883210e8e192c0bb86fe873330dc63c8c8107322e7a080ce7301460dbc61b834d018a31645f680190886320416d857f0aa604045d74399971e31b41cc800f06ae0b5655a85eb1d1d056e0ad82d483fb12145c78c3703fa028c0608eb318f107f65c78c7f0c3607f4241844d08aa08f46f2841f1b7611645d7444d98fe31e461b84370c36162c1cc83fb089a28e41f78a5a83fb186c63f834d1d6631640628bed003231d40fe83bf175e017420f84838d76036a0fec58b090631b400785b903f9014616d85a500a1121663f8bd901d630da241c22d045231e40698c6c88ef2ba443b408d92ea24b404688d888df105c1b54281850228fc1438a6688c7282c00d8a22812f01a404b445980ba316222bc45908ae17f4516445990fa22940d7886e88af06ec0e389c2889732f4663443d887a2a441f58a78888320543ce801b105510f61f483ef14e910860e68231081e383a20fc41f10660fbc40b441f87d20fac40d441d883a0fa41f58a10883b28ac1f78a0c83d3042c0f44377892205bc2c8434786ee336420e40b9835a02e2153c52d054d01461be84b480230044028417982f218e20fac1f509510cce297834682eb05d4199412f89d604ba0fec00f03f9001620a8413082e00141a843799bd6104c20a8379000a3392153c1f5089504161308105054d025e0d6857280af015c04b8164883b06e43bf43a5874a0952177c21705dd07de0da81f6882314bc288440b882e0b3202cc40f00b21592096c1730259101e0db810b08d510160dd85e8880306e40d7884c879b043c48843c988f6049c09f43c7821e1ed21d9c1b50376217a1d8c1731ac90e9607f85c2874706e43e1439b880606e42f0420d8362043c10643538a4a0d4c293412b830614b426283a5076216cc694812a86b733d43ba40cb80fa01ec065435389ba14da170c2e109490cf60d781a1044901c666f80708393042c0e443378b1a0182136c1cd080609220ffc2f919b5033e50488951026033c5368a6b04da29cc0dd8141020e189c6878944819f0cdc4c78a6b0eae1d540678a7108be012453740cf866e263c0948a6b04da29cc3ab8755128a07fc532833d0eea174c06785c2867b0b94409433794d609b45398131102509b61368a7114d6012429d8a6e84db29ac1368a6d128a06dc08880b913b6309c5358945036e09b453683370b5e0504409433786e6204a136c81314d61d5c3aa804905ca29bc19b8cbb0ba61dd4538833d04da28d219bca6b009229bc0258d1f13b60dac4a28417023a2992136ca6b009229bc0258deb06f20ff45328945006e09fc136811c844b1344220831705ca33b43ba8d3f0ba6175424984971a0233cc287822506b60f2c19b41f799fe05b46c7406d80da0d4c07181f686a70d4c5e9435f80320dec725435d96ea038c5b04335801e0cd21a9c06d01be2f220fbcc0901ba30ba030cbc103ee018461b41f79c72037c5e741f583ea07dc13b800482fb05f41a9835d01be03b45df435d979a039c5da435382fa390c0778ad2869b032475940db81b60e4c28143199c1609c2141c319050500b61e6802c868f11ec7124343850e07ec12b409b8136057a0b1c61f0c6e049c04dc38b013502761a183468137026c04e84ab02c50d2624f8520825f04bc22c43459ace244219ec46f0659081e26e85290a05072608b84f88387340469183c8835313fc43181a910e106f62708207038606f40e488688387070c42c433382e605ac3eb433180d206b42f281e2865b0bc424f852d1b290c8623a8dbc860f0c1c0dc81bb10a10c1e4a181b711250bbe178823a85cf00641f9822d001615e2170c4e509ce3444728415d99c22492099c0271b2d040e65784f281430a44058404782ba028201dcae70076069401d8ab915ce2b7c0818abf061a0a4407681a315ea02c45768047026604e40ce8af9053226fa023cae70076040c55f81a315720c345728aa100ba011c3ee819d026e2be201dcae715be0b8455c8103157e0a440588aed05ce04cc09c8ae300762be2173cab905ce2b9c56f8ae503be2a8402e87ff09fa2bea173cae715be2b940ef829101622bb455c8af905ce0a643fb42e795ca0174550404782062afc57384f115ea0a440588aed0532004473980a315f613bc02385450b3a05fc25883f708922bca170c0ed15e902a61ac80a906f60e7a16dc0f91969040e57380e915bd024600e810301210a9e1be8e8d05471694208429386720cec20e428f85220c42141c2db1a9509a6167851d04ed099e0e880e503a9099629a8533097a1412131c1bb0905093e00281f703ea09c2117c22b1729084e0dd8456840f13841e342058a5e0bba01dc35f007507f61ae820483e706cc26c41eb898200120e5c27d0879065e18e8e3a80bf0b7c02f415585ca2c620a6c1bb0cbd02e603483170342351202dc0b11cae) (ReplayFast.packedGroup 6 0xacc0c84333862a129a097c34f025d020604084bc83ef003c1ab417983ee05e20a9c47b0a5e141c199808102a50016091800484470694111426984d212a2079c037081e03ca24ac4df092907860cf81e0867f0cfc03d834b07f205f2212c3a308490d761ae8b548047008c00444f781ae05f2077c0ef15862b440768ac881df13dc07480ef162113de59b80eb160104be1ff812e8633178c161831889e313c462244ed89ee13e42768b5489f303ac0768b5689ef2df45ad80e9171513c60778bc889db03bc5ba44eb803215e416d44e7954a2a8c188412d834a04b2272c9c51382012443442a99976174c2b885c11b260aa4375426780d206b428985a704ce179226cccc306da0fe21a4c52d069111c61718470896b138c0cd40db81b612c461c80df182512c607684b481b7318c60280e1185502ee06d80bb086e12c221ec44f08a20ef429843a38752388a1abc357045602ba150c2a107f10a6e677829a858b1e7c16288330ff606941d1843d10490e8e04b82d90ff60b141d1443d812e0b144198001054a20c21d1c833062e10f2162c2c5106a14ec26c42c5858a0e8c272879f06b613621d1c7e90f3e0a742e983a3193a025a162c2470f3e33ec2e987fb012e02b416244e58f3e20cc26887fb0376025c0e185ff102d0b1641882a50589138623d8caa89b320c4260c049012d0e8e04b84c107462092264ca990092228a1d1c833054a20c43fd83a3091913062848825087f2e4c1528534887b101c3e14153887e11ec2178500812f288404b8a91034a28840a983f7087a30ca04bc0971442054c260824706b628840a984c1048e23b4549889d151e15bc41444c1913a28842608a8f04062a4c2f888288983006c53a4097913a28844f6819f02a6025c41444bf91da091a25ec49b099110160cf8404897721dc0cf886a81c700ec07180df01ba2b22071cb0101c62b0a25ac0e717e9093e6388bd301d630ba10ec24f043904ae127812a800b093c00242cb849e0b2a134c24f04d112a61278e6c841f093c1074165849e059224dc24f1a6512561278d8288eb093c23a4467849e119a22fc24f08bd1216127863888ef093c2f7429f849e0a7a217c24f1b150ffe1278d1286fb093c2d94371849e34a21a8c24f09d90c1e1278cb085c3093c1a84009849e0022167c58d16d90b061608bd506fa30c2160c2c101d203bc62542c197c203b45e542ad81be2d4a0e0c0e717ed026e74c844e80ef070403b88828133057c04c809a851b0c1c23b427387fe228c1f58898842b0c5c1118117055a11aa068c0d1033e303a0ffc4e9097d07de27184be832b0b9416081ff03ed05c666785d300ce32ec09ac0171a41018e172804b036605b409a806282a301340b882e0829706e46d4412581de2f3a049c42f0c362ffc0738c5280f301e442689230376244a03cc079036e2d1a03cc875037221a203ac1ad095101c61718071103d01062748329032a380a01fcd050ee900e603a80790295005e00b803f00163524146804d0082150c2ac858f007203dc1398150807315fc00b8d49007204942e48151042a024a092c58f0afe125424d81250296024e055809284e7052c24a8124828737941b88142826705cc099410385b20c4c081421d84e609d412582cf043a344c16541238a5a142c1b58123090910d60d0809686630c5c0d083308597061c16542b5958e14c2079c0f3194a0ad205dc0bb096110be30d80df01da308206dc0db1886312c2158c4c81b7036c21a842f189d036e06d8c44896321142198439192902ee218843b191d029e05d80a716be15a224bc8790092283a238c4d10301112e18b84d1038613ca020c041007e14f21c5c38b050510a6024886482070f9c0818e6681b3112c06c4401886a30c21f1c45b027d0f2618a8313019d0ede44f801b14f10e7644f8a7900362a521ccc3131b0104f6172804b0a920bf2040c0810279036e2148c4680c3036c030438b88b6050a13bc277092d0d7e14b831086b7060c1e440af815e0d7a173c0af05cd0b2e09782cb09910b4e0dd82d2804b14ac26e802485f7136c6ec80690ada16842ed42138376084a170ce5b073a23ca0e1c613038618620e0c1af03810b4e0f282138b4e084c65d8d0105f60be43a942c5993a20920c6c2fb05f2176a091c18708fa0eda002c52d093e061c002838b077a183423e8ded05c2146c162404f831a0ab4027812302c500161de800485332eac61f829918a107c60868115115507ae16c8ea883030c5c1ad4163862e07c2095c52d030612ac09582d31581032e0e78162800b0604296850b019637b4238847d03d600141628de883e307c41f1438b8a5a142a133c2fb05f2167c2ed402584ce0092162c39907150536162814c87ff0fa41f78896838f06ec20041c58676394a0a6c14d1d3e25f20e0c1c7038905360a681c110b1088e1f48117044615cc17d83fe895306ac42a444d8216252204bc04b012d07160e2884e867308b41158c5c85031134140415b867212a20acc15902b512be1b783f889530d041fc448f891e0a1413d89fa894b0af41678e80892f23fc5288a7504f22a0a140cc6f170e08ac63242779d0e0a02134c27704d20874706448f93fe09e450a43c5818a0da41c2cead070a2b5c01083c4890f03e41e5827f0545116602e8bac878b007c1e2444d889a1162242c4710009)) (q (ReplayFast.packedGroup 6 0x17542de8315051204541f58d7704660e4412b8d2712d902a6054804912f102a604d808b031201240ba80a9136e259c0bc8247132a04641448c24815306ec109817502ad026e04580a9013601240558e07062a2652055c0a90116026c70382a5079102a60c582f5011601244bc86cd031606a40348485048e04644bc87d702ea38ac6a8409b813601244db409b815225f45578069013502a61e6897c813725f415289a50fb60c4c0b98e6281172304054883b0092231445382470116231c3d18161013502a646080a9118a012441d40a99182022c463868f0a5e09a410288c9117e0c4c2fa883b1c0e22da04dc53b1191025610981e68117230445388b910760004462809501161e8c03985d31976023c3478037117a064404883a51191025645c883b062e091c45d88a706660f9c14481b70ba6175465d85bd183a1e8a048c8b9062e0b9441d8417011722e40db88a6810b06dc0dd8953035a06dc0dd8923036e06ec0d981a712ae24440008d5b12b100a619b808503fa00a45f14085986e00a46294047808e000c5d180e1175101f660080e11845014602884df16f9014607380ed16c1011e2788436805726dc0248866803f007c07380df185100a60768124803f2fc40768c02803b12440a740198092290a00ac101002a00641148b7101be2dfa00ccc4101be306200acc4901be307a009c42f06e214c2007c0e116c9003663983cb170e31cc5f48051185d000e59b8b390042000c00c8bea8007000c00680c318ae0074009400d9716000c0518b9d1866003c63d8bd7001a005463b8359010a0b5200ac01d0006031c00a401d9866003c00e8c7a80072e74619800f18f603fc001801f18ee10c445980c11715007e00f8beb17162e74619800f18f603fc00180ab003a22ca00fc003166e2ce41c283c5067613da00ccc33001e31ec00c801d886631c2007c003166e2ce40078beb08f20f1423c800f17d630cc63b8b8b01822e7400183fb181a31c407a843b1166030c00a400f88f230cc5c580ab001e2e7400e8003069a315c00c811718fe007c5d6805d001600a42a8859b02fe12b429a401f98662e2c055851918c60524048857d0b3611640bd4019801e0d3400acc5700272e2c00184590589003e63b8b8b18662e7407b8c7105ce2eb2001c0030032004c56b809a800730cc5c5800318d231c41148b9d002a003c0098427166e2ce400f802b0a9a16d40238c77047a0cd41b2851f1081011e75980218bc605f200fc0c1016631dc7598bd68007000c00c80130136000c00c8021003e2ce4045858b1bca0afc26640038032004c56b8c7f1866111c63d80d3046a08dc6388b8b003201f4009800303ea2e7407f8261166e2ce475688af02b202f462b401997d62e2c00c80ab1865006606680190442011c63480d318ee02161168c70808f08a463840198032109c01585550b9e011c63b80a9015e02545eb835518fa04e409b8146808f30cc275811a8027028c0238bd7017e31dc1da83bf041631c4634836100262e2c1148085173902fe1c88047011712040be40479716011c05f8c68808f011c16d84270b1608842278b9d1866028c1fd8c0d011603360058bac817f003c16d8c770456011c61980a3084e113c1fd8c0d173a022e07a80be808f0b6c63b8c330146109c59c810b01162fac0618c5703ba31fc6318b9d18e2113c11683fb008e31a4722833502ee1eea023c44f0a32030c6f2858b1cbe0afc1768e5905a2109412e824107ae011c0ce8ea0811731dc051808b06f607dc1f980cd18d216042c585cf044204e41cf835518f90b6e61980a3077e03140698b8b17d631a400c800f18fe111c63d8c7105b608a42bc411b98f6111c63f40bf823602fc55a427785920c9c599858304ed0a5614a80e300fe0f5417041f1978a037c1a741c9839207c4497810911b50d2e1e983cf069637cc1ea83d1010e125c16180e286970f4c1e783f107a20d2c043835f09f2107c1a583f1079e0f441e9808706be13e41ea837889f307d413b448187f6113a10ac1a504290afe15f8df4872b0e547248925006e21da19fc07f067d11ce239848105c113c607680e71741137e06f8b6e886f2e9c06f8baa880310dc21c8400886f31bc21b8c2e886330cc63b843118f50e4e2748392897b05f405ac0ef016a178a021c50f0b5a010c4e34095803215e404a444188822064024879a89730f0466544af8216045c4aa44a9808236e2253c07b00fe05f2127c24f09e203b40748bde81e7073407944a589c60e4a24bccc3096d125624b8a0a88532204517804914490ece21489b4837f0ecc4d641a9892a06a443f81bf12f112560d489c488f305f423c80d684df1704137447987b60f3c0be4417834a11aa0a7c17705c606c40a742c38586102e1488de487c3031475942c385860ae411d42ad86ba03a41568b5486f30ddc6618b0d01be2bc21bbc03b01be2c2a1b3ccc307e90b1e5cb8b8901ce2db2011c2c705860a5c011435787aa12ba1a7c0e917710b7613d8d9882a3140424a8506829f01340f383770b4e16ac2d78d490ba234d4691814f09721dd41aa8150856706d40f385a70b5e34046918e3d19fd0aa6172836700e50a9e0b9847884d314b426e83790a01070e1fe83e11b5500c60e180308323102c187852d082e384c15384a504d101be122827b036e00dc154806f05ba) (q (ReplayFast.packedGroup 6 0xff44a080f303ea0062059c1a5044902460c1812707c6014e03985d519e6069466b401794c6293c449831705b206942038942800f01c40268091000e005c44880c308de224a00bc2a503160c7c0d98053079202cc0ff849f06d614b40c88413082a00641ff812f06fa130c26282d702d20cbc2f681e70ba632ec6a48c9f074e128401c806712821eec49c869f00c6005c15440b383660c7c408874d0e9e298c52782e500e6018c0b682a9013e2aac2e980671976005c1d34007931a1af409180068123013403882a501ee262c3e68983120a216c03985d30bf20ff410984d10d7a03cc1d883a5003202cc04840f7893206d408780f71c99043e4488131101d03de25982d9100d02ce13a82bd043901c602c8179088a03d202cc4ad00b201ae2568179019a0134448807100d6216c428810b003a1e6202cc0f5009a03dc02680f500b20c9c02480b31122138c18c811e80b303d4026805901ef01244494059809a0064024888500b2214207aca61111e06ec026880d01ea04c44c4817311d605a40a08627164a1224093805702521d1400440f5809a025451d8b230ba60e9449f40c7833e1b7413489d4809b222c02680c680d735ac3738536809b27fc07a89d1009a01ac445404d81ea27444ff893b01ee295447689851012222c51b804d02da06c410f40f781ea080c4e840f581ea295c07b8a55021e14ec529410f819a222a07bc88b13fe03dc5298e33101103de4ff81a109aa222c03481ad054a2924404831b1a3e063c21a40f5911627fc40482fb127501ae03580c7818e294a035c8090096295c0dd806b012e045c11185f114aa0d6c4c2406b94ae28dc00d8a5303762024025806b01ea06942228a5481eb0794085893a80d7006c52981bb0e76169c2d48cbb19f633cc0358985060a117c2ff8a54819b0124063c01b146d030e038888f0f32222c05ec0730ba6340447888930bbe16c433c885106e608344468005108101c605e888908ca222c0598893103e01c42ea885b19e6253c060c8ed10d502f644580bd034e0a440598893072e02fe055886a817b222c3cc817700e6177c2d881a503c502ce2468509051902be232848d05c60c5c23881d9169902ae0d5885081530fbc0014019947e221c05589cd003202a452240198156273400c8a471c0e0c5451940198a760062055c9fb100a02ac523882d0262290c4c080af06b62912057c937100a27ec0558a4700e6174c12a81bb020e0504313850f01fe069416940ab803220144fd80ab036e24da055c04b05ca02ac52085ed13f623b44c08373126d02ae274873113f608041a489371302001440281a7013e043c47240a980d227ec0d68aab1009029e0b682b2813f014c172816d0bcd026e0d283f70005022e224802a80db30bc5ba8229185901160368bbd045a0ab4140402b98da2e3c1148c74800f022c015804502d20624152809b0152012c003897b13460b7c04f8247023225ec4d587150bcd027e045802b008a062404d80a9000e25ec15289a3009626ac099898b05e20eec0908d9b0a96267404f89971bca09ec0534007811600ac0228189013602a40b48007062e0bf409e85d30bbe176401385bf0b62131c0558247025a25b44b782f1051235dc1c88d9b1b0d02ae045802b008a062404d80a9000e0c5c17e85df0b6217542de8169027a009c096896f12da0fbc17883bb0242366c0fc82dd12e1001e02582a502d225d4362899f05be02ac003899b032206fc485810f0332009c1ee8984800f25d40b485f712c6012c0038985054e158c65d811d1215001e36280af135a1344003890a815f0dac196841508260ffa055c24712ea012c589822281531f4c15287d10fb21f2c0b482d90eea177c2d880af078e079a022c045013700ac432879310be216403980a90115011604d808b0fa600ac02287d105b2012405587d6815f20bc3e540ab8f9e1f2c3ec87750baa33cc18b8113034a17fc1f7800305a611ac26783f70fb6069c1a4409b81360124022802b0116050c1e480ab12f625cc4bc896f07de13d405782ef12e102be172832f0baa16f44b783ef12da07ec14282568157044c0b982e500960cbc2f385df0b6204b438a409b8056022c4d580af12e9011604d885912ea0124022409b815602cc3e98049013502ce015808b054a02bc1d989aa815f05cc08981a5184502ae015808b10ca217c3c980730153177c2d8812c81370a943eb4045854a25e2015c0a90136022c05580b310be218c0228857015e00ac0a685fb03c102be3388485048e02bc42e8cb71b7e216a057c119033e17ca022c86309c6011442e8c9d0bbe16c4057886702f2091c08c839903ce12240d3852707f612d2059c09b10be02ac054808b0a760a94433885d193a177c2d880af9aca212a055c0a90136022c0b987928153216404dc09b12ea026c04580a912c618143e940a9813602a410189a900362642054c09b011626b405489a90ad61f4a054c09b0116111412387d3135a05cc131890a813702ac054809b011602bc08980b3017a02fc172804b0bce069c0db8344817f14ec3ed40bd811605cc10187da8167022c05480ab022606ec10981e702d205cc15281530fa2091c2fc84030f6902be3e482f5029a05cc172804b12d617b46b28900812b06ec04a40ab8136256c054808b0156111412340ab92de1f2c59185d9098e) (ReplayFast.packedGroup 6 0x2fe61681c1187d00960e88024817b08f4140800681731ffc0d187dc81573434591403982da06cc16f8325199e327404f81410552018c03385d30b2e32ec01c81348153134c2308102814f085c003409b86723182040cc07181208a45b2407184f62d3a035c1a503d101a624f8419083601861ff82ca80b30d741568b5701ba2d92029c449066d013e2538309061a014c0278455089e004c2e38389070e180c23b85150a62035c271802e809f129c1d4820f009d014e25383bd030e113c2e3808108fe0ffc6f883891cb1013e1d48013012501360c28006808b011401ac23d000d00be0a681d301b500960de80da803b113c27e8452803303cc182803701e608c421083010ae20ac4137401788ea0542005c183053d001e00c80170016001c061886b004a00744484025802e1e64003886b0032002c06181a1009a0b94195816310b6116c095888f002e1e64061804d00e6177c2d8800710d605dc2458850803b14ac012842301a2214200cc017003a223200bc017003a001c4e980c30032296c0d6804d0aba0b1200cc04d003a005c005853b0092296200bc0c3009a002c003802f0dba012400b89d513ae0a940c887df006a006402585d31976047448a402f802e00bc03480c3035a01340058049009e297c40782a500c22934667898a809f030c0d6804d001602e42ae880d000a044c3d3402f818606b402687490aba192200bc00b000e185429584dd0186013419480491cee031c1f88b3f096d002e02680171286005c00580c3000e099c4ec400b802e224a003c04d0016030c038802f062e069402c8007111e013c203893e809f002c00380c300b20134172880c807f0fdc0d280a8805f030c02c800714bd002e061803f009a007400b8a5d0e7e1d04446893d147206dc59185d31976023c6c8802f006601940248a590a76296c25f804b05ca06dc2f68063055208340058606807f0074162803f018601ac4068007800e030a01fc017003a29740618059000e298200ec01d0186013401f80530f32013c05e8890803b014c3cc804d00a6223c061803f022e0074428403f807e216c029c04d018600fc02980491312013c4c58905036e0852029c0c3009a02b4029880d01860134029804f03660854407404f8a76013a029c04d018606cc08b809e809f013400b8893002e204400b80c3007e26340d98053013d00fe2138017018600fc0278a63147a0f9c04d40538222250a027c017007e013c4ec8893019a0d6c530404f802e00fc44980c3009a06b401f8017102205042d78d58807f014c027803f0002013201fc0c10f32014c061804f02ee0bac02680ab007d013e0278799009e014c02680730baa33cc23680c0809f014c0a280c3009a013c47680c30a8e030c026821500a5013e05c81ad00d2068426a8331023215746928cbb0b3e013c678405391da030c0268053009202fc061804d05c60124428886b02221e640bb81e70b4e16bc2cf8d23031a0cba029c0a700a614a406180e50099014e053804d00a6030c29d80e5911e24fc13389d480a7029c061804d00922144088805305122212053c80f11220186061804d0092297c47689d71a3e32ec2e982a5193a2932029c4dd1cee070c0724035993a01cc40340178186005c053800700c200d402940618a5e104446e8e7300c100d60268c9d020e03d401a81130185041e06180a7002e001c152804d020e224207ac0a70ba6030c00b8007006a03d443583a5122903d626885d519e6174c68080c3014e013400b81af053a16b40d0884107fa36141de8db680a7030c0538017000e0a940268053139e1cdc39a833d1499029e00b82a50186013401a80a7111a292c64e85d3074a24f2053c0c3022e00d204ac1a10201014e01a805301862d9c1624053802e030c02682a5000e1e643ef883f100d00d600b80f5006a029c026835b018621443dd8941012a014c0b9845b05ee22b2053c0c3006a029c01a87ba814f013417280a7120900d607a8017018600d408780070589043e01a80c3009a100c00b82a5100e17e43cc4035809a005c06181b901ea001c0ca8035048e0d6c51c803114b500d60618017054a0584444885b193a174c680803506b62242083c9d7107e293207ac017018603d40268107080a0b4c04a81a502d2054c4eb4107818603d402680170cf212ec3cc886b05ca06bc2c9846b11220c4c102888881eb030c02680f5111a12ec083885081eb030c026840513a61f7c0b08914802f030c00b888f0186142407a89d5009a381c18a8a3a820f06e41a3839b02220aac17c846a81ef0fb4234844a818721dc061828d124a03dc503804d0dfa0a943f889fd03d60c4c1978d9f020e174c4b680f3049204a400c83fd03e903de02680491405030e02688770092280c29d82a5140a27f418b8c9d0ba6175465d85bd0186280407b89b911da27e46bc896d07ce24946ff8d6881ef01340248a03054a27f464e85d3197605743f840c3809a21dc0248a03054a27f464e85d319761fc40f6804d10ee012450186fd0322006415289fd193a174c2df836b13f20ff424783948123068c0014017809a01243cc804d105a05dc048886b002e23d44284091809a117418a880309b606bc305401780b22232003c071009a0a9400382010252005c048880f0f3206ec02680311005024604888910e9229340dd85f9020e)))) (q (q (ReplayFast.packedGroup 6 0x26e04d8034808714240214061871a018204fc1b3013d02d600680b880a3014400140b3893a04ba058c00d04e501f6006807c815f003420e40a5801a0fe204cc00d067d025600683f6810b00340ad407b84420822003c23f000d01d611c800680e708ec003406d877e001a033c3bb000d01961d5800680bf086c003405785e2001a01fc097058a015c1238055001a017c03985d31976347c01188ed007e277202fc055004600342608a99012e015c1238a7d058a2c8c2e98cbb1a3e01844f9405780aa06cc006809700720b14257809e80ab21f400688a3007e225a01cc1a50005008e04b802300720b1417287750ba6340402b8055114a22840a5885280ab015c02a8039012e0b140118001010a2a6c3c387850165015e04b802300ad015604b802300ae00e404b802300aa00040428a9b006229ea02ac0390046015404b405790fa01245144055914a02bc450403980460034264809680470034299809700aa008c4528057007221ba02bc00d11460a9444d8c9d0ba63404478824703060b642688127027e116c0d281808073003404a88a2804701541528097001a0b1402b8247026205b43c68a9d1516008c01c4057858a0a9404b800d00ae115c02f8a890aba279a02fc097058a015c22b8055001a32742e98cbb1a3e27cc4fa803113b9015e09481830946049c09d85a3027e11f400480570111016e5948b1703be2cfa02aca2d012e00345158317054a287443e87190e360b1402582fd0ba6175c65d8d011a6a24bc50681cd003203dc0c98aab164a023c50b83fd081a10240328067092600cc65685cd0a86017c003403d80aa00f2027c4270a6d01061e080068077105420983ff02550066207801880470cc4052826a803b000c18882c300760ddc00380df09ce08a458340178b1a0112006c01d00460d8c020807b1ce6005c00640158b1a005200bc3f108920ea400b4041804600741b180530019008e00e802317fa3692017c539044e08b45b4402b9836305c1148b6c8047000c00980df047a001c00e8023005600bc114858d183500be2c68c168057000c06f82ce8047000c06f823d000e008c113822d0b1a2da2011c58d0a71004e11e8007004600ac0098b788057089c1168b76804708f40038c4316f608a461e401d804601040038003005e020c06d801d0ad2004c076805a803b001c01780db094e00ac24184a50a0a11ec09b83fb003a13e429a8297095100be12784ed045a0b02011c041000e000c0698023049e01b42764023894e0da41a683e11d66008c043804f075212142178505062204dc23a83df060e00bc0ea815e809f0d346f38087094e0f840118eb306d2010402781c507860bcc03a8381049a12dc23b854f09ba1294017404f840e23741d6842f04c9010602784a7097a0b0c06d8369069a0f8475986170886021c72283af085e140c2828311097204dc23a83d906a60104066404f847a036c25e402b800600ac163804f0452039c60b408b833e000a030c183039e15042558d6b0c6e049c68c853707b6060c04c8dc700c2032a014c47b0a5e141c01484111ce501fe01081d503e101f603f807c81030c3c15e8e1280ff067c0d289ee80fb28940d189c080f305f41e883d306820cec14a807781f60c4203ac38306fe09d2036c229158a03b456280e917b5016e645822f1909013e5cb8229190d00ae11682271722039c5b4402586a2047a010c02100ee01e2010c1c700ea01e2009cc3b0456310a007c0230621000e001800f01620a441b68da5001a004c010805b08920efc759802880430b2426c40138006003c6d28dbf0161003e001800f001a0d8c05e400f8006022c00388d50242020472280bd016e00a2006c3f506960fda001c00300da162c05e800d0201000e015810100fe004c162800f000603bc0104003858600942f18002801f09dc2ee40038006003c023805d00f900961c780c90179004e01580030202129c03f80c708020dfc1e083b90972177405a8561002614dc28b804f0ace0d7c004802501de135a012c04f05860d341cb816701b20092027c37f094e106423a402b8056013c228844f077e01fa027c47900560b0c0408de5197e0dd46d782ed077e021c2278567009e0c42007c00f16e9020605e8e451d6500ae003806d0b160204015406d800e13b4127806d045a034c160406d89da000c061806c801b0204003800300da00345c28b8704a210e42268a0c801b000c003806d01d60034060824e801b001c001806d01c2035c00683fb018d0036003800300da038406b83fb00fe02040628007000601b407080d70146025c06e800d18ca31ac2438be681bb0e4c252853281af301c1148c088103109c003807f0146000c25380bd077a111c1da83a900da004c07580e10102035c0068c6518d62f441e580c517ce03e4151827904fe251a006c00304522ccc598824f018a003412f832081af03ac0518b57018a035a06dc58b1b7e379206bcb5d171a2e1c0828b50819b05940e840b58a6e14d426e850480ff033403f80b502fa03ec068c0e3008a36945fe84d8816b32fc05e407f819a01fc07e80b480ff01fc1ea80bd00b6369405882bd0432351c23982a0819b3acc0668eb3016a11241b18a68819b05f407d80e308920d8c1b340c7818e10e42158c34818f30bc2168c728187093c07580c184522f42045c08b0501) (ReplayFast.packedGroup 6 0x1e0198000800b022c498400388c621ea000c011097a004400780510006003400080050016007c023805d0f2e1fcc3ff8049169e01c43fe8285000e1fd2007c01301320034705802f01fa2d641f08b3b001d004e008806f012500460088085013201f4029801706da0284052806707aa0f4c03b4011810a0dbc03e800d06ae026401380a507a6019c04381370029000603e80010022021c00980530b1a0342009c087010a02641b78019014a019c02d8598802300042c6800b00f200f4012804480170e3c1a680208003000425e838f069a00bc0104001897a021c04c800d00fa000400980110012379465f840b06ea02b41528067056a135a000c4bd1d6601f400280030002021c01c800d00b2002c00e80b507660a140b68b210bc6007a000c4bd06d20264006806d0052010c05783fb000100a675984bc803b29fc0248898802702f401a801303be00ac01682290135006604c800d010a0d5c01f836f004e008409b8d471bc900560ed801c800b005400280290076227a00ac015000b001401c800d073900560148005002a00e44a8401580320a940028029095a00ec0558a87064e001c085831900f607ec0108015017d00ee01c8004803300a401d800500722a1454b801912a100f602984bc807701f41948063014e00ec04080c3093e0184026805f01660ffc03584c3057212da01dc03b00fa01fc002882b073a29dc025806d135206cc0b6821e807701f403f800500720eda002c87b08c61fe403e8713125a0014513808101220274030808d11b23a540848be4800b00141528a1a800b24b40e68029144a134400c8a1500760c8c31186210742012c65382ff064e1424192807d05be0adc108800504e2075c185830f1c0a02c201dc71300fa12644ba803b07fa00f40fa403b893225d403e82490b8a001650582a5030600ec50d813b1bca00141f18282800b015c00240b58f42012441b40ab94ee00a453c408b8ffe02ac440407d801a000c04581a300fa284405a8881126202ae0558ce0804b0db40524023865200ca00ac0150045001e003802280030094000406980d2000203ec18b00f902d60c580b48187008c23780008177109c0e4405380a6008a05cc427095d00f601e8000816702cc00040b7884e10fa058c19b000102be21e8022815b0e8c01140a989c2000204ac4270129029e0ff80008147109c058409d8046048c0004097884e02ba048c02304020002047c4270525020e213809c810300041b5802280ff008c0bc8000805300a4011406f9caa008a036c8ed000101ae1be802280cf0d44000406389d20002030c52d0045017e209802280b30ef4011404d882a008a021c3a9004500fe22480228077049c0004033884e14ca018c3e9012100562248014805f16341fd80088043000c00980df004100b601580350672317a010c021006900ae0158b6317022dcc076858d170500ae5c080df16e5009e1838000804300bc015400780ce001a008c4550045002e0368022801302ec2278022800300b400080110012015c01382bb0572028c06c80511ce60162004c00d004200b40088001012e002c01c8099079205cc0308873027a04a4013800900be00fa016c00d005a00440058097000200cc17482a507920cbc2ea83a1030e00e44f489df007607ec142838b1bca00c201dc097000200cc1748011054a0f2419785d50742002c01c89e9055e277a019c09700220104152800b001a018401c804d13d2116c14d81f9006900c6664805d18b900b6465800d0072234a010c2a500230044272800d007227da008c09700920004272800d10e6025c17587750bbe16c40bb806b10990016011806700e900063f080210f2a025c3ee80010fd600143f781bb006100163ee80050f92128c04b8011004618f4296803b0f6e119c166818300de132c04087e2804300343f640118f2a00343f687dd012e1c1c10a400b80160a9425680108017244c43482a5137e1f7436c8029138e025c18d82fd0ba6175465d8d010b0a16f40058aab011e0c0c0198037137a064406a8003137627240ea807f0962065c0218083005a03fc078400b834e008400581bc802326fc00689c706361f7404b82fd0baa16f401183e91376025414480a90686095c05b8011176101860068005007225a2002c005012e0c7c05681b3014e0a9403087ed0dee1bd44f4816d05ca018c04f815502e23272030c0ad014e0a9404b814500520bd403087ef1c3a1f92056c005001a21ca053c097015a001400689f6800b06940068005007221ca002c005012e07bc37487ea800b0a9405c80a702d605bc0b68169012e0c4c16c8795018606cc2d180c500461e9400287ea818b025c08b846a8187025c18982d90f2a367c3f740b9812e029c0f98d08814f025c3f281ef10d901d60538074812f01f40014073814e09d2030c023001a045c04f8039011621ca02ac041000f015c0538006807f001c29f80728047015401f8023098228a2011c097001a00fc51583170046015416282fd0ba632ec05c824700c22e6a05cc03f125e00fc0068a2b058a015404b82a5143a0c5c17e85d50b7a174c65d8d69060602e402b8a0d050a07ec057825281730b1402a8097001a00fc515831705fa174c65d84a1142e35a418185d50b7a283405780b88183029c13840b984b2096c14281f9014e01ca05bc31d07c9)) (q (ReplayFast.packedGroup 4 0x3c0168023004e001c0318001007e17542de8011062a0064010825904ae090c122828f125607ec02280551251009e0078011005a3242011c0a90033003c011800d0851000e00785090032004c008801500061c4c43d8a1500ae24b40158613001a001c5128017063a1344279845b00e6030401480270496126c170806509850066284800d007600b40038c90801f006443c8a0b001e284c02387f2801f00640078a110a76125200cc00f0032003453c40198032003c01a800d007a2a04017894a807b003c01e8d1f1976174c64e8043019e2bdc1528a7e807b003c03689970086027a01ac00f009500660078035019e206c00c803c806b006400780350097003444c4035993a174c40e802b0f790066220800f0a76206a007c0390076006424a8a0b054a12f46f2800f006a0104759400f810e00ec00788d71696178a024c03b0061011e0178926804700e400184ef0016004400b803b192100060118000806300c4000404581760002021c0b9000100fe1998000807b02dc000403b812a0002019c0a3000100be0b08000805b025c000402b84da0002014c08f0001009e0418000804b072c0004021821a000200fc117000100761f5800080330fa4000401787ce000200ac27d0001004e143800080230a24000400f85160002005c04f0001) (q (ReplayFast.packedGroup 3 0x2a12002c00d001e000c002889f0022000401d801f00663112002c001001e000c002800d0076007c00e8c450026004400d8a95097a015c65f8eb300e90016001800f0002001402a8007001a0e74008801f1891001e02a800d00150016000800f002600ec00f801d1889000e01c8001801a000400180491449000e0078001007600c40024001801e000400c8003125a00840118a150076001c5128017054a286c05384bd1bca30fc0fd8057004a022402080690011009601d847d0531008e00780070002289400b887b001e00dc01240038002000c513400780020064001853b144d000601d8001001e00440168c448003) (ReplayFast.packedGroup 1 0x680050016000401d8c45000e00240014001803e0002005c01d001d002600a800e800f004400740038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19974 : (runProg 6 (evenMask 217) (s19974,get4 s19974 0) p19974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h70 h72 h78 h80 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u71 := (R u80 (R u72 (R u70 Z381 70) 72) 80)
  have u68 := (R u80 (R u72 (R u70 Z390 70) 72) 80)
  have u88 := (R u80 (R u72 (R u70 Z393 70) 72) 80)
  have u104 := (R u80 (R u72 (R u70 Z394 70) 72) 80)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19974 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5020 u76 76) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1748,(R Z5757 u96 96),Z1748,Z1748⟩,⟨Z2795,(R Z7588 u94 94),Z2795,Z2795⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5275 u79 79) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2055,(R Z5837 u102 102),Z2055,Z2055⟩,⟨Z2989,(R (R Z7795 u64 64) u94 94),Z2989,Z2989⟩,(R Z4232 u79 79)⟩,⟨⟨Z1164,(R Z5521 u87 87),Z1164,Z1164⟩,⟨(R u45 Z2309 45),(R (R Z6458 u88 88) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3207 u94 94) u110 110),(R (R Z4557 u96 96) u102 102)⟩,⟨⟨(R u90 Z1441 90),Z5673,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u113 Z2603 113),(R (R Z6839 u68 68) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3506,(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5040 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1837,(R (R Z5779 u96 96) u112 112),Z1837,Z1837⟩,⟨(R Z2837 u87 87),(R Z7629 u64 64),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3882⟩,⟨⟨(R Z988 u87 87),(R Z5307 u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z2202 u110 110),(R Z5978 u68 68),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R u107 Z3033 107),(R Z4388 u87 87)⟩,⟨⟨Z1267,(R Z5540 u87 87),Z1267,Z1267⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6546 u104 104),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3260,(R Z4581 u96 96)⟩,⟨⟨Z1523,Z5694,Z1523,Z1523⟩,⟨Z2653,(R (R Z7215 u74 74) u88 88),Z2653,Z2653⟩,Z3591,(R (R Z4935 u76 76) u79 79)⟩⟩,⟨⟨⟨Z474,(R Z5199 u79 79),Z474,Z474⟩,⟨(R (R Z1889 u68 68) u104 104),Z5798,(R (R Z1889 u68 68) u104 104),(R (R Z1889 u68 68) u104 104)⟩,⟨(R Z2866 u64 64),(R (R Z7672 u64 64) u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4080 u76 76)⟩,⟨⟨Z1008,(R Z5358 u112 112),Z1008,Z1008⟩,⟨(R u107 Z2230 107),Z6300,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3096,(R Z4484 u102 102)⟩,⟨⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(R Z5557 u87 87),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨(R u113 Z2511 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3324,Z4607⟩,⟨⟨Z1585,(R (R Z5712 u96 96) u112 112),Z1585,Z1585⟩,⟨Z2674,(R Z7422 u64 64),Z2674,Z2674⟩,Z3684,(R (R (R Z4974 u76 76) u87 87) u112 112)⟩⟩,⟨⟨⟨(R Z588 u16 16),(R Z5254 u79 79),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z2006,Z5815,Z2006,Z2006⟩,⟨Z2952,(R Z7754 u104 104),Z2952,Z2952⟩,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨(R u22 Z1099 22),(R Z5381 u96 96),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u43 Z2247 43),(R Z6404 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3139 109),(R Z4522 u102 102)⟩,⟨⟨Z1408,Z5657,Z1408,Z1408⟩,⟨(R u49 Z2532 49),(R (R Z6806 u68 68) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3418,Z4652⟩,⟨⟨(R Z1647 u64 64),(R Z5731 u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2734,Z7479,Z2734,Z2734⟩,Z3765,(R (R Z5004 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z5024 u76 76) u112 112),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z1779 u66 66) u102 102),(R (R Z5762 u96 96) u102 102),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨Z2802,(R (R Z7599 u94 94) u104 104),Z2802,Z2802⟩,Z3861⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z5279 u79 79),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z2063,Z5858,Z2063,Z2063⟩,⟨Z2999,(R Z7826 u64 64),Z2999,Z2999⟩,(R Z4246 u79 79)⟩,⟨⟨(R u22 Z1202 22),(R Z5526 u87 87),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R u109 Z2320 109),(R Z6468 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3211,(R Z4564 u96 96)⟩,⟨⟨(R (R Z1464 u76 76) u96 96),Z5677,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u113 Z2613 113),(R (R Z6851 u68 68) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3553,Z4712⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5047 u76 76) u112 112),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1850,(R Z5783 u96 96),Z1850,Z1850⟩,⟨Z2841,(R Z7648 u88 88),Z2841,Z2841⟩,Z3886⟩,⟨⟨Z993,(R Z5329 u87 87),Z993,Z993⟩,⟨(R u43 Z2212 43),(R (R Z5996 u68 68) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u107 Z3042 107),(R (R Z4404 u87 87) u112 112)⟩,⟨⟨(R u90 Z1283 90),(R (R Z5544 u87 87) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3291,(R Z4586 u96 96)⟩,⟨⟨Z1573,(R Z5699 u112 112),Z1573,Z1573⟩,⟨Z2661,(R (R (R Z7229 u74 74) u88 88) u94 94),Z2661,Z2661⟩,Z3615,(R (R Z4944 u76 76) u102 102)⟩⟩,⟨⟨⟨Z512,(R Z5207 u79 79),Z512,Z512⟩,⟨(R u45 Z1899 45),(R Z5802 u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2877,(R (R (R Z7677 u64 64) u88 88) u104 104),Z2877,Z2877⟩,(R Z4086 u76 76)⟩,⟨⟨Z1030,Z5362,Z1030,Z1030⟩,⟨(R u107 Z2235 107),(R Z6314 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3102,Z4497⟩,⟨⟨Z1365,(R (R Z5562 u87 87) u102 102),Z1365,Z1365⟩,⟨(R u113 Z2516 113),(R Z6630 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3339,Z4614⟩,⟨⟨Z1589,(R Z5716 u96 96),Z1589,Z1589⟩,⟨Z2678,(R (R Z7428 u88 88) u104 104),Z2678,Z2678⟩,Z3716,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u45 Z634 45),(R (R Z5258 u79 79) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2018,(R Z5819 u102 102),Z2018,Z2018⟩,⟨Z2963,(R Z7778 u94 94),Z2963,Z2963⟩,(R Z4116 u76 76)⟩,⟨⟨(R u22 Z1106 22),(R Z5385 u112 112),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u43 Z2251 43),(R Z6416 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3147 109),(R Z4534 u112 112)⟩,⟨⟨Z1413,Z5661,Z1413,Z1413⟩,⟨(R u113 Z2552 113),(R Z6811 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3439,Z4672⟩,⟨⟨(R (R Z1651 u16 16) u64 64),Z5741,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u22 Z2749 22),(R (R Z7533 u94 94) u104 104),(R u22 Z2749 22),(R u22 Z2749 22)⟩,Z3794,(R Z5008 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z5028 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1784,(R (R Z5766 u96 96) u102 102),Z1784,Z1784⟩,⟨Z2810,Z7605,Z2810,Z2810⟩,Z3868⟩,⟨⟨Z957,(R Z5283 u79 79),Z957,Z957⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5864 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3009 43),(R (R Z7839 u64 64) u104 104),(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4280⟩,⟨⟨Z1210,(R Z5531 u87 87),Z1210,Z1210⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z6478 u88 88),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,(R Z3236 u64 64),(R (R Z4569 u96 96) u112 112)⟩,⟨⟨Z1492,(R (R Z5682 u102 102) u112 112),Z1492,Z1492⟩,⟨Z2628,(R Z6865 u68 68),Z2628,Z2628⟩,Z3572,Z4724⟩⟩,⟨⟨⟨Z315,(R Z5051 u76 76),Z315,Z315⟩,⟨Z1859,(R Z5788 u96 96),Z1859,Z1859⟩,⟨Z2847,(R (R Z7655 u88 88) u94 94),Z2847,Z2847⟩,(R Z4058 u76 76)⟩,⟨⟨Z1000,(R (R Z5335 u87 87) u112 112),Z1000,Z1000⟩,⟨(R u43 Z2222 43),(R Z6132 u71 71),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3067,(R Z4420 u87 87)⟩,⟨⟨Z1292,(R (R Z5549 u87 87) u96 96),Z1292,Z1292⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6578 u94 94) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z3313 u96 96) u112 112),Z4594⟩,⟨⟨Z1577,Z5703,Z1577,Z1577⟩,⟨Z2665,(R (R Z7279 u74 74) u104 104),Z2665,Z2665⟩,Z3619,(R Z4950 u76 76)⟩⟩,⟨⟨⟨(R u43 Z530 43),(R (R Z5226 u79 79) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1955,(R Z5807 u112 112),Z1955,Z1955⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7683 u88 88),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,(R (R Z4091 u76 76) u102 102)⟩,⟨⟨(R u22 Z1044 22),Z5369,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u107 Z2239 107),Z6334,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3108 45),Z4509⟩,⟨⟨Z1385,(R (R Z5579 u87 87) u112 112),Z1385,Z1385⟩,⟨(R u113 Z2521 113),(R (R (R Z6739 u68 68) u71 71) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3355,Z4620⟩,⟨⟨(R (R (R Z1619 u79 79) u87 87) u96 96),(R Z5720 u112 112),(R (R (R Z1619 u79 79) u87 87) u96 96),(R (R (R Z1619 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2712 113),(R Z7454 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3756,(R Z4996 u76 76)⟩⟩,⟨⟨⟨Z750,(R Z5265 u79 79),Z750,Z750⟩,⟨(R (R Z2044 u71 71) u104 104),(R Z5826 u102 102),(R (R Z2044 u71 71) u104 104),(R (R Z2044 u71 71) u104 104)⟩,⟨(R u90 Z2976 90),(R (R Z7783 u94 94) u104 104),(R u90 Z2976 90),(R u90 Z2976 90)⟩,(R Z4206 u79 79)⟩,⟨⟨(R u22 (R Z1118 u6 6) 22),(R Z5398 u112 112),(R u22 (R Z1118 u6 6) 22),(R u22 (R Z1118 u6 6) 22)⟩,⟨(R u107 Z2276 107),(R Z6428 u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3176,Z4539⟩,⟨⟨Z1423,(R Z5665 u96 96),Z1423,Z1423⟩,⟨(R u113 Z2556 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3464,Z4688⟩,⟨⟨(R u49 (R u1 Z1697 1) 49),(R Z5746 u112 112),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2762,(R Z7568 u88 88),Z2762,Z2762⟩,Z3825,(R (R Z5012 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z5033 u76 76) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u107 Z1818 107),(R Z5773 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2827,(R Z7617 u64 64),Z2827,Z2827⟩,Z3878⟩,⟨⟨Z971,(R (R Z5290 u79 79) u102 102),Z971,Z971⟩,⟨Z2175,Z5869,Z2175,Z2175⟩,(R u43 Z3018 43),(R Z4378 u87 87)⟩,⟨⟨Z1219,(R Z5535 u87 87),Z1219,Z1219⟩,⟨(R u45 Z2334 45),(R (R Z6492 u64 64) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3246,(R Z4573 u96 96)⟩,⟨⟨(R (R Z1515 u77 77) u94 94),(R Z5686 u102 102),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨Z2647,(R Z7078 u71 71),Z2647,Z2647⟩,Z3581,(R (R Z4928 u76 76) u79 79)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5056 u76 76),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1884 u104 104),(R Z5792 u102 102),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨Z2856,(R Z7663 u88 88),Z2856,Z2856⟩,(R Z4076 u76 76)⟩,⟨⟨Z1004,(R Z5353 u96 96),Z1004,Z1004⟩,⟨(R u107 Z2226 107),(R Z6182 u74 74),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3077 u64 64),(R Z4475 u96 96)⟩,⟨⟨(R u90 Z1348 90),(R Z5553 u87 87),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u113 Z2506 113),(R Z6588 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3317,Z4600⟩,⟨⟨Z1581,(R Z5708 u96 96),Z1581,Z1581⟩,⟨Z2670,Z7415,Z2670,Z2670⟩,Z3641,(R (R (R Z4969 u76 76) u87 87) u96 96)⟩⟩,⟨⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z5248 u79 79) u96 96),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R Z1967 u6 6),Z5811,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2942,(R (R Z7740 u64 64) u94 94),Z2942,Z2942⟩,(R Z4097 u76 76)⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R (R Z5377 u96 96) u112 112),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u43 Z2243 43),(R Z6368 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3119 45),(R Z4514 u96 96)⟩,⟨⟨Z1394,(R Z5586 u87 87),Z1394,Z1394⟩,⟨(R u49 Z2526 49),(R (R Z6787 u68 68) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3385,(R (R Z4632 u102 102) u112 112)⟩,⟨⟨Z1626,Z5724,Z1626,Z1626⟩,⟨(R u113 Z2719 113),(R (R Z7460 u64 64) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3761,(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5269 u79 79) u96 96) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2050,(R (R Z5830 u102 102) u112 112),Z2050,Z2050⟩,⟨Z2984,(R (R Z7790 u64 64) u94 94),Z2984,Z2984⟩,(R Z4218 u79 79)⟩,⟨⟨Z1155,(R Z5410 u112 112),Z1155,Z1155⟩,⟨(R u45 Z2300 45),Z6442,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3182 u64 64),Z4549⟩,⟨⟨Z1433,(R Z5669 u96 96),Z1433,Z1433⟩,⟨(R u49 Z2578 49),(R (R (R Z6823 u68 68) u88 88) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3498,(R Z4696 u112 112)⟩,⟨⟨Z1731,(R (R Z5753 u96 96) u102 102),Z1731,Z1731⟩,⟨(R (R Z2785 u86 86) u102 102),(R (R Z7572 u88 88) u104 104),(R (R Z2785 u86 86) u102 102),(R (R Z2785 u86 86) u102 102)⟩,Z3842,(R (R (R Z5016 u76 76) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5021 u76 76) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1749,(R Z5758 u96 96),Z1749,Z1749⟩,⟨Z2796,Z7593,Z2796,Z2796⟩,Z3858⟩,⟨⟨Z883,(R (R Z5276 u79 79) u96 96),Z883,Z883⟩,⟨Z2057,(R Z5843 u112 112),Z2057,Z2057⟩,⟨(R u90 Z2990 90),(R Z7818 u104 104),(R u90 Z2990 90),(R u90 Z2990 90)⟩,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨Z1165,(R (R Z5522 u87 87) u96 96),Z1165,Z1165⟩,⟨(R u45 Z2310 45),(R (R Z6460 u88 88) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3208 u94 94) u110 110),(R (R Z4558 u96 96) u102 102)⟩,⟨⟨(R u90 Z1443 90),Z5674,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u113 Z2604 113),(R Z6844 u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3524,(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z5041 u76 76),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨Z1843,(R (R Z5780 u96 96) u112 112),Z1843,Z1843⟩,⟨(R Z2838 u87 87),(R (R Z7643 u88 88) u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3883⟩,⟨⟨Z989,(R Z5308 u79 79),Z989,Z989⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5982 u68 68) u88 88),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,(R u107 Z3035 107),(R (R Z4392 u87 87) u102 102)⟩,⟨⟨(R Z1278 u26 26),(R Z5541 u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6548 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3261,(R Z4583 u96 96)⟩,⟨⟨(R u22 Z1528 22),Z5696,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨Z2654,(R (R Z7218 u74 74) u94 94),Z2654,Z2654⟩,Z3596,(R Z4940 u76 76)⟩⟩,⟨⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5203 u79 79) u112 112),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1890,Z5799,Z1890,Z1890⟩,⟨Z2867,(R (R Z7673 u88 88) u104 104),Z2867,Z2867⟩,(R (R Z4081 u76 76) u96 96)⟩,⟨⟨Z1017,Z5359,Z1017,Z1017⟩,⟨(R u107 Z2232 107),(R Z6302 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3099,Z4492⟩,⟨⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(R Z5558 u87 87),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨(R u113 Z2512 113),Z6604,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3325,Z4608⟩,⟨⟨Z1586,(R Z5713 u96 96),Z1586,Z1586⟩,⟨Z2675,(R (R Z7425 u88 88) u94 94),Z2675,Z2675⟩,Z3686,(R (R Z4975 u76 76) u87 87)⟩⟩,⟨⟨⟨(R Z590 u16 16),(R Z5255 u79 79),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z2012,Z5816,Z2012,Z2012⟩,⟨Z2957,(R Z7772 u94 94),Z2957,Z2957⟩,(R Z4108 u76 76)⟩,⟨⟨(R u22 Z1100 22),(R Z5382 u102 102),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u43 Z2248 43),Z6406,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3141 109),(R Z4524 u102 102)⟩,⟨⟨Z1409,(R Z5658 u112 112),Z1409,Z1409⟩,⟨(R u113 Z2549 113),(R Z6808 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3432,(R Z4656 u112 112)⟩,⟨⟨(R (R Z1648 u16 16) u64 64),Z5732,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2742,(R Z7485 u64 64),Z2742,Z2742⟩,Z3767,(R Z5005 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5025 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1780 u66 66) u102 102),(R (R (R Z5763 u96 96) u102 102) u112 112),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨Z2804,(R Z7600 u94 94),Z2804,Z2804⟩,Z3863⟩,⟨⟨Z936,(R (R Z5280 u79 79) u112 112),Z936,Z936⟩,⟨Z2066,Z5859,Z2066,Z2066⟩,⟨(R u43 Z3002 43),(R Z7833 u104 104),(R u43 Z3002 43),(R u43 Z3002 43)⟩,(R Z4248 u79 79)⟩,⟨⟨(R u22 Z1203 22),(R (R Z5527 u87 87) u112 112),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u109 Z2322 109),(R (R Z6470 u88 88) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3232 u64 64),(R Z4565 u96 96)⟩,⟨⟨Z1466,Z5678,Z1466,Z1466⟩,⟨(R u113 Z2614 113),(R (R Z6852 u68 68) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3555,Z4716⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5048 u76 76) u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1853,(R Z5784 u96 96),Z1853,Z1853⟩,⟨Z2843,(R (R Z7652 u88 88) u94 94),Z2843,Z2843⟩,Z3910⟩,⟨⟨Z995,(R (R Z5330 u87 87) u96 96),Z995,Z995⟩,⟨(R u43 Z2213 43),(R Z6012 u68 68),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u107 Z3044 107),(R Z4408 u87 87)⟩,⟨⟨(R u90 Z1284 90),(R (R Z5545 u87 87) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2456 u64 64),(R Z6568 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3292,(R Z4587 u96 96)⟩,⟨⟨Z1574,(R Z5700 u112 112),Z1574,Z1574⟩,⟨Z2662,(R (R Z7234 u74 74) u88 88),Z2662,Z2662⟩,Z3616,(R Z4946 u76 76)⟩⟩,⟨⟨⟨(R u43 Z519 43),(R (R Z5223 u79 79) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u109 Z1930 109),Z5803,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2887 u104 104),(R Z7678 u88 88),(R Z2887 u104 104),(R Z2887 u104 104)⟩,(R Z4088 u76 76)⟩,⟨⟨(R Z1037 u88 88),(R Z5363 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u107 Z2236 107),(R Z6316 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3103,Z4499⟩,⟨⟨Z1381,(R (R Z5564 u87 87) u102 102),Z1381,Z1381⟩,⟨(R u113 Z2517 113),(R Z6658 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3351,Z4616⟩,⟨⟨Z1591,(R Z5717 u102 102),Z1591,Z1591⟩,⟨(R u49 Z2682 49),(R Z7429 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3719,(R (R Z4992 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z747 u16 16),(R Z5259 u79 79),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2020,(R (R Z5823 u102 102) u112 112),Z2020,Z2020⟩,⟨(R Z2970 u26 26),(R Z7779 u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩,(R Z4120 u76 76)⟩,⟨⟨(R u22 Z1108 22),Z5387,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u43 Z2252 43),Z6420,(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3150 109),(R Z4535 u112 112)⟩,⟨⟨Z1418,Z5662,Z1418,Z1418⟩,⟨(R u113 Z2553 113),(R (R Z6812 u68 68) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3460,(R Z4676 u112 112)⟩,⟨⟨Z1678,Z5742,Z1678,Z1678⟩,⟨(R u22 Z2750 22),(R Z7535 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩,Z3799,(R Z5009 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5030 u76 76) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u43 Z1789 43),(R (R Z5767 u96 96) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2815,Z7608,Z2815,Z2815⟩,Z3873⟩,⟨⟨Z959,(R Z5284 u79 79),Z959,Z959⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5865 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3011 43),(R (R Z7842 u64 64) u104 104),(R u43 Z3011 43),(R u43 Z3011 43)⟩,(R Z4284 u102 102)⟩,⟨⟨(R u22 Z1212 22),(R (R Z5532 u87 87) u96 96),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u45 Z2330 45),(R Z6480 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3237,(R (R Z4570 u96 96) u112 112)⟩,⟨⟨Z1503,(R Z5683 u102 102),Z1503,Z1503⟩,⟨Z2636,(R (R Z6869 u68 68) u104 104),Z2636,Z2636⟩,Z3574,(R (R Z4925 u76 76) u79 79)⟩⟩,⟨⟨⟨Z317,(R Z5052 u76 76),Z317,Z317⟩,⟨Z1862,(R Z5789 u102 102),Z1862,Z1862⟩,⟨Z2850,(R (R Z7656 u88 88) u94 94),Z2850,Z2850⟩,(R Z4060 u76 76)⟩,⟨⟨Z1001,(R Z5336 u87 87),Z1001,Z1001⟩,⟨(R u43 Z2223 43),(R (R Z6136 u71 71) u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3073 u64 64),Z4470⟩,⟨⟨(R u90 Z1335 90),(R (R Z5550 u87 87) u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6580 u94 94) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3314 u96 96) u112 112),Z4596⟩,⟨⟨Z1578,Z5704,Z1578,Z1578⟩,⟨Z2666,(R Z7405 u104 104),Z2666,Z2666⟩,Z3620,(R Z4951 u76 76)⟩⟩,⟨⟨⟨(R u43 Z531 43),(R (R Z5231 u79 79) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1964,(R Z5808 u112 112),Z1964,Z1964⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7684 u64 64) u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R (R Z4092 u76 76) u102 102)⟩,⟨⟨Z1068,Z5371,Z1068,Z1068⟩,⟨(R u107 Z2240 107),Z6336,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3111 45),Z4511⟩,⟨⟨Z1387,(R (R Z5580 u87 87) u112 112),Z1387,Z1387⟩,⟨(R u49 Z2523 49),(R Z6780 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3357,(R Z4624 u102 102)⟩,⟨⟨(R (R Z1621 u79 79) u96 96),Z5721,(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u113 Z2713 113),(R (R Z7455 u94 94) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758,(R (R Z4997 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5266 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z2046 u71 71) u104 104),(R Z5827 u102 102),(R (R Z2046 u71 71) u104 104),(R (R Z2046 u71 71) u104 104)⟩,⟨Z2978,(R (R Z7784 u94 94) u104 104),Z2978,Z2978⟩,(R Z4208 u79 79)⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),Z5399,(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6430,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R Z3179 u64 64),Z4540⟩,⟨⟨Z1430,(R Z5666 u96 96),Z1430,Z1430⟩,⟨(R u113 Z2557 113),(R (R Z6819 u68 68) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3465,Z4692⟩,⟨⟨(R u113 (R u65 Z1714 65) 113),Z5748,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2771,(R (R Z7569 u88 88) u94 94),Z2771,Z2771⟩,Z3829,(R (R (R Z5013 u76 76) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z5034 u76 76) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u107 Z1819 107),(R (R Z5774 u96 96) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2830,(R Z7618 u104 104),Z2830,Z2830⟩,Z3879⟩,⟨⟨(R Z984 u87 87),(R Z5299 u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2176,Z5870,Z2176,Z2176⟩,(R u43 Z3019 43),(R Z4380 u87 87)⟩,⟨⟨(R Z1226 u8 8),(R Z5536 u87 87),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 Z2335 45),(R Z6536 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3252,(R Z4575 u96 96)⟩,⟨⟨(R (R Z1516 u77 77) u94 94),(R Z5688 u112 112),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨Z2648,(R Z7103 u71 71),Z2648,Z2648⟩,Z3585,(R (R (R Z4929 u76 76) u79 79) u102 102)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z5196 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1885 u68 68) u104 104),(R Z5793 u102 102),(R (R Z1885 u68 68) u104 104),(R (R Z1885 u68 68) u104 104)⟩,⟨Z2859,(R (R Z7667 u88 88) u104 104),Z2859,Z2859⟩,(R Z4077 u76 76)⟩,⟨⟨Z1005,(R Z5355 u102 102),Z1005,Z1005⟩,⟨(R u107 Z2227 107),(R (R Z6200 u74 74) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3078 u64 64),(R Z4476 u96 96)⟩,⟨⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R Z5554 u87 87) u112 112),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨(R u113 Z2507 113),(R Z6592 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3319,(R Z4602 u112 112)⟩,⟨⟨Z1582,(R (R Z5709 u96 96) u102 102),Z1582,Z1582⟩,⟨Z2671,(R Z7417 u104 104),Z2671,Z2671⟩,Z3654,(R (R Z4970 u76 76) u87 87)⟩⟩,⟨⟨⟨Z567,(R Z5249 u79 79),Z567,Z567⟩,⟨(R Z1968 u6 6),Z5812,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2946,(R Z7747 u64 64),Z2946,Z2946⟩,(R Z4099 u76 76)⟩,⟨⟨(R (R Z1094 u69 69) u87 87),(R Z5378 u96 96),(R (R Z1094 u69 69) u87 87),(R (R Z1094 u69 69) u87 87)⟩,⟨(R u43 Z2244 43),Z6384,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3121 45),(R Z4516 u96 96)⟩,⟨⟨Z1395,(R Z5653 u96 96),Z1395,Z1395⟩,⟨(R u49 Z2527 49),(R Z6789 u68 68),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3388,(R Z4636 u102 102)⟩,⟨⟨Z1627,(R Z5726 u102 102),Z1627,Z1627⟩,⟨(R u113 Z2720 113),Z7470,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3762,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5272 u79 79) u96 96) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2051,(R Z5832 u102 102),Z2051,Z2051⟩,⟨(R u90 Z2985 90),(R Z7791 u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩,(R Z4220 u79 79)⟩,⟨⟨Z1156,(R Z5411 u112 112),Z1156,Z1156⟩,⟨(R u45 Z2301 45),(R Z6446 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3184 u64 64),Z4551⟩,⟨⟨(R Z1434 u26 26),(R Z5670 u96 96),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u49 Z2579 49),(R (R Z6824 u68 68) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3500,(R Z4700 u112 112)⟩,⟨⟨Z1742,(R Z5754 u96 96),Z1742,Z1742⟩,⟨(R (R Z2786 u86 86) u102 102),(R Z7573 u88 88),(R (R Z2786 u86 86) u102 102),(R (R Z2786 u86 86) u102 102)⟩,Z3843,(R (R Z5017 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z5022 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1754,(R Z5759 u96 96),Z1754,Z1754⟩,⟨Z2797,(R Z7597 u94 94),Z2797,Z2797⟩,Z3859⟩,⟨⟨(R Z907 u26 26),(R (R Z5277 u79 79) u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2060,(R Z5845 u112 112),Z2060,Z2060⟩,⟨(R u90 Z2991 90),(R Z7819 u104 104),(R u90 Z2991 90),(R u90 Z2991 90)⟩,(R Z4240 u79 79)⟩,⟨⟨Z1167,(R Z5523 u87 87),Z1167,Z1167⟩,⟨(R u45 Z2311 45),(R Z6464 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3209 u94 94) u110 110),(R (R Z4560 u96 96) u102 102)⟩,⟨⟨Z1448,(R Z5675 u112 112),Z1448,Z1448⟩,⟨(R u113 Z2605 113),(R (R Z6849 u68 68) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3528,Z4709⟩⟩,⟨⟨⟨Z156,(R Z5043 u76 76),Z156,Z156⟩,⟨Z1847,(R (R Z5781 u96 96) u112 112),Z1847,Z1847⟩,⟨(R Z2839 u87 87),(R (R Z7646 u88 88) u104 104),(R Z2839 u87 87),(R Z2839 u87 87)⟩,Z3884⟩,⟨⟨Z990,(R Z5309 u79 79),Z990,Z990⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5984 u68 68) u88 88),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,(R u107 Z3037 107),(R Z4396 u87 87)⟩,⟨⟨(R Z1279 u26 26),(R (R Z5542 u87 87) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6552,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3262,(R Z4584 u96 96)⟩,⟨⟨(R u22 Z1534 22),Z5697,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨Z2659,(R Z7219 u74 74),Z2659,Z2659⟩,Z3613,(R Z4941 u76 76)⟩⟩,⟨⟨⟨(R (R Z484 u14 14) u26 26),(R Z5204 u79 79),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u45 Z1892 45),Z5800,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2868,(R (R Z7674 u88 88) u104 104),Z2868,Z2868⟩,(R (R Z4083 u76 76) u96 96)⟩,⟨⟨Z1019,Z5360,Z1019,Z1019⟩,⟨(R u107 Z2233 107),(R Z6304 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3100,(R Z4494 u112 112)⟩,⟨⟨Z1360,(R (R Z5560 u87 87) u102 102),Z1360,Z1360⟩,⟨(R u113 Z2513 113),Z6616,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3326,Z4610⟩,⟨⟨Z1587,(R Z5714 u96 96),Z1587,Z1587⟩,⟨Z2676,(R Z7426 u88 88),Z2676,Z2676⟩,Z3707,(R (R Z4977 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u45 Z631 45),(R Z5256 u79 79),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z2015,(R Z5817 u102 102),Z2015,Z2015⟩,⟨Z2958,(R (R Z7776 u94 94) u104 104),Z2958,Z2958⟩,(R Z4112 u76 76)⟩,⟨⟨(R u22 Z1102 22),Z5383,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u43 Z2249 43),Z6410,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3143 109),Z4528⟩,⟨⟨Z1410,Z5659,Z1410,Z1410⟩,⟨(R u113 Z2550 113),(R (R Z6809 u68 68) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3434,Z4664⟩,⟨⟨(R (R Z1649 u16 16) u64 64),(R Z5733 u112 112),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2746,(R (R Z7511 u64 64) u88 88),Z2746,Z2746⟩,Z3773,(R Z5006 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5026 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1781 u66 66),(R (R Z5764 u96 96) u102 102),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨Z2805,(R Z7601 u94 94),Z2805,Z2805⟩,Z3864⟩,⟨⟨Z941,(R Z5281 u79 79),Z941,Z941⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5860,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 Z3005 43),(R Z7834 u104 104),(R u43 Z3005 43),(R u43 Z3005 43)⟩,(R Z4252 u79 79)⟩,⟨⟨(R u22 Z1205 22),(R Z5528 u87 87),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨(R u109 Z2323 109),(R (R Z6472 u88 88) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3234 u64 64),(R Z4566 u96 96)⟩,⟨⟨Z1489,Z5679,Z1489,Z1489⟩,⟨(R u113 Z2617 113),(R (R Z6853 u68 68) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3559,Z4719⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5049 u76 76) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1856,(R Z5785 u96 96),Z1856,Z1856⟩,⟨Z2844,(R (R Z7653 u88 88) u94 94),Z2844,Z2844⟩,(R Z3918 u87 87)⟩,⟨⟨Z996,(R Z5331 u87 87),Z996,Z996⟩,⟨(R u43 Z2214 43),(R (R Z6028 u64 64) u68 68),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3052,(R Z4412 u87 87)⟩,⟨⟨(R u90 Z1286 90),(R (R (R Z5546 u87 87) u96 96) u112 112),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2457 u16 16),(R Z6572 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3295,(R Z4588 u96 96)⟩,⟨⟨Z1575,(R Z5701 u112 112),Z1575,Z1575⟩,⟨Z2663,(R (R Z7261 u74 74) u94 94),Z2663,Z2663⟩,Z3617,(R (R Z4947 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u43 Z522 43),(R (R Z5224 u79 79) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1939 u69 69) u102 102),Z5805,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,⟨(R Z2888 u88 88),(R Z7679 u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩,(R (R Z4089 u76 76) u102 102)⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5365 u102 102),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u107 Z2237 107),Z6320,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3104,Z4502⟩,⟨⟨Z1382,(R (R Z5565 u87 87) u102 102),Z1382,Z1382⟩,⟨(R u113 Z2518 113),(R Z6700 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3352,Z4617⟩,⟨⟨Z1592,Z5718,Z1592,Z1592⟩,⟨(R u49 Z2694 49),(R Z7430 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3733,(R Z4993 u76 76)⟩⟩,⟨⟨⟨(R Z748 u16 16),(R Z5262 u79 79),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z2021,(R Z5824 u102 102),Z2021,Z2021⟩,⟨(R Z2971 u26 26),(R (R Z7781 u64 64) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩,(R Z4192 u79 79)⟩,⟨⟨(R u22 Z1110 22),(R Z5390 u102 102),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u107 Z2270 107),Z6422,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3151 109),(R Z4536 u112 112)⟩,⟨⟨Z1419,(R Z5663 u96 96),Z1419,Z1419⟩,⟨(R u113 Z2554 113),(R Z6813 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3462,Z4680⟩,⟨⟨(R u49 (R u1 Z1688 1) 49),(R Z5743 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2751,(R (R Z7538 u64 64) u94 94),Z2751,Z2751⟩,Z3800,(R Z5010 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R Z5031 u76 76) u102 102) u112 112),Z88,Z88⟩,⟨(R u43 Z1801 43),(R (R Z5769 u96 96) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2818,(R Z7612 u104 104),Z2818,Z2818⟩,Z3874⟩,⟨⟨Z960,(R (R Z5286 u79 79) u102 102),Z960,Z960⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5866 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3015 43),Z7843,(R u43 Z3015 43),(R u43 Z3015 43)⟩,(R Z4296 u112 112)⟩,⟨⟨(R u22 Z1214 22),(R Z5533 u87 87),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u45 Z2331 45),(R Z6484 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3239,(R (R Z4571 u96 96) u112 112)⟩,⟨⟨Z1507,(R Z5684 u102 102),Z1507,Z1507⟩,⟨Z2645,(R (R Z6870 u68 68) u104 104),Z2645,Z2645⟩,Z3575,(R (R Z4926 u76 76) u79 79)⟩⟩,⟨⟨⟨Z318,(R Z5053 u76 76),Z318,Z318⟩,⟨Z1866,(R Z5790 u102 102),Z1866,Z1866⟩,⟨Z2852,(R (R Z7657 u88 88) u94 94),Z2852,Z2852⟩,(R (R Z4068 u76 76) u87 87)⟩,⟨⟨Z1002,(R Z5338 u87 87),Z1002,Z1002⟩,⟨(R u43 Z2224 43),(R Z6140 u71 71),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3074 u64 64),Z4472⟩,⟨⟨(R u90 Z1337 90),(R (R Z5551 u87 87) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u49 Z2490 49),(R Z6584 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3315 u96 96) u112 112),Z4597⟩,⟨⟨Z1579,Z5705,Z1579,Z1579⟩,⟨Z2667,(R Z7411 u88 88),Z2667,Z2667⟩,Z3633,(R (R Z4967 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u107 Z554 107),(R (R Z5234 u79 79) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1965 u6 6),(R Z5809 u112 112),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7701 u94 94),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R Z4094 u76 76)⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u87 87),Z5372,(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87)⟩,⟨(R u107 Z2241 107),(R Z6348 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3115 45),Z4512⟩,⟨⟨Z1388,(R Z5582 u87 87),Z1388,Z1388⟩,⟨(R u49 Z2524 49),(R (R Z6781 u68 68) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3359,(R Z4626 u102 102)⟩,⟨⟨(R (R (R Z1622 u79 79) u87 87) u96 96),Z5722,(R (R (R Z1622 u79 79) u87 87) u96 96),(R (R (R Z1622 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2714 113),(R Z7456 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3759,(R Z4998 u76 76)⟩⟩,⟨⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5267 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z2047 u71 71) u104 104),(R (R Z5828 u102 102) u112 112),(R (R Z2047 u71 71) u104 104),(R (R Z2047 u71 71) u104 104)⟩,⟨(R u90 Z2979 90),(R (R (R Z7786 u64 64) u94 94) u104 104),(R u90 Z2979 90),(R u90 Z2979 90)⟩,(R Z4212 u79 79)⟩,⟨⟨Z1151,Z5406,Z1151,Z1151⟩,⟨(R u45 Z2298 45),Z6434,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3180 u64 64),Z4545⟩,⟨⟨Z1431,(R (R Z5667 u96 96) u112 112),Z1431,Z1431⟩,⟨(R u113 Z2558 113),(R (R (R Z6820 u68 68) u88 88) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3467,(R Z4693 u112 112)⟩,⟨⟨(R u113 (R u65 Z1720 65) 113),Z5749,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z7570 u88 88),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3830,(R (R Z5014 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z5035 u76 76) u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u107 Z1827 107),(R Z5775 u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2835 u87 87),(R Z7619 u104 104),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3880⟩,⟨⟨(R Z985 u87 87),(R (R Z5303 u79 79) u112 112),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2177,Z5871,Z2177,Z2177⟩,(R u107 Z3028 107),(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z1254,(R (R Z5537 u87 87) u112 112),Z1254,Z1254⟩,⟨(R u45 Z2337 45),Z6538,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3255,(R Z4576 u96 96)⟩,⟨⟨(R (R Z1517 u77 77) u94 94),Z5691,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨Z2650,(R (R Z7141 u71 71) u94 94),Z2650,Z2650⟩,Z3586,(R (R (R Z4932 u76 76) u79 79) u112 112)⟩⟩,⟨⟨⟨(R (R Z455 u74 74) u77 77),(R Z5197 u79 79),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1886 u68 68) u104 104),(R Z5795 u102 102),(R (R Z1886 u68 68) u104 104),(R (R Z1886 u68 68) u104 104)⟩,⟨(R Z2864 u64 64),(R Z7668 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4078 u76 76)⟩,⟨⟨Z1006,Z5356,Z1006,Z1006⟩,⟨(R u107 Z2228 107),Z6296,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3089,Z4478⟩,⟨⟨(R (R u90 Z1355 90) u94 94),(R Z5555 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u113 Z2509 113),(R Z6596 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3321,(R Z4604 u112 112)⟩,⟨⟨Z1583,(R Z5710 u96 96),Z1583,Z1583⟩,⟨Z2672,Z7418,Z2672,Z2672⟩,Z3672,(R (R (R Z4971 u76 76) u87 87) u102 102)⟩⟩,⟨⟨⟨Z579,(R Z5252 u79 79),Z579,Z579⟩,⟨(R Z1969 u6 6),Z5813,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2947,(R Z7748 u104 104),Z2947,Z2947⟩,(R Z4100 u76 76)⟩,⟨⟨(R u22 Z1096 22),(R Z5379 u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u43 Z2245 43),(R Z6400 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3134 109),Z4518⟩,⟨⟨Z1397,Z5654,Z1397,Z1397⟩,⟨(R u49 Z2528 49),(R (R Z6797 u68 68) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3412,(R Z4640 u102 102)⟩,⟨⟨Z1630,(R Z5728 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2725 113),(R Z7474 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3763,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5273 u79 79) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2052,(R Z5833 u102 102),Z2052,Z2052⟩,⟨(R u90 Z2987 90),(R Z7792 u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩,(R (R Z4224 u79 79) u102 102)⟩,⟨⟨Z1157,Z5414,Z1157,Z1157⟩,⟨(R u45 Z2306 45),(R Z6448 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3195,(R Z4554 u96 96)⟩,⟨⟨(R Z1437 u26 26),(R Z5671 u96 96),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u49 Z2588 49),(R (R Z6825 u68 68) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3503,(R Z4701 u112 112)⟩,⟨⟨Z1743,(R Z5755 u96 96),Z1743,Z1743⟩,⟨Z2787,(R Z7574 u88 88),Z2787,Z2787⟩,Z3847,(R (R Z5018 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),(R Z5023 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1755,(R Z5760 u96 96),Z1755,Z1755⟩,⟨Z2801,(R Z7598 u94 94),Z2801,Z2801⟩,Z3860⟩,⟨⟨(R u90 Z924 90),(R Z5278 u79 79),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2061,(R Z5855 u112 112),Z2061,Z2061⟩,⟨Z2993,Z7823,Z2993,Z2993⟩,(R Z4244 u79 79)⟩,⟨⟨Z1168,(R (R Z5524 u87 87) u102 102),Z1168,Z1168⟩,⟨(R u45 Z2312 45),(R Z6466 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3210 u94 94) u110 110),(R Z4562 u96 96)⟩,⟨⟨(R u90 Z1454 90),Z5676,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u113 Z2612 113),(R (R (R Z6850 u68 68) u94 94) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3547,Z4711⟩⟩,⟨⟨⟨Z161,(R Z5046 u76 76),Z161,Z161⟩,⟨Z1849,(R (R Z5782 u96 96) u112 112),Z1849,Z1849⟩,⟨Z2840,(R Z7647 u88 88),Z2840,Z2840⟩,Z3885⟩,⟨⟨Z992,(R Z5328 u87 87),Z992,Z992⟩,⟨(R (R Z2206 u74 74) u110 110),(R Z5992 u68 68),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,(R u107 Z3041 107),(R Z4400 u87 87)⟩,⟨⟨(R u90 Z1281 90),(R (R (R Z5543 u87 87) u96 96) u102 102),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6560,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3263,(R Z4585 u96 96)⟩,⟨⟨Z1572,(R Z5698 u112 112),Z1572,Z1572⟩,⟨Z2660,(R Z7223 u74 74),Z2660,Z2660⟩,Z3614,(R Z4943 u76 76)⟩⟩,⟨⟨⟨(R (R Z485 u14 14) u26 26),(R Z5206 u79 79),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u45 Z1898 45),Z5801,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2871,(R (R Z7675 u88 88) u104 104),Z2871,Z2871⟩,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨Z1024,Z5361,Z1024,Z1024⟩,⟨(R u107 Z2234 107),Z6312,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3101,(R Z4496 u112 112)⟩,⟨⟨Z1362,(R (R (R Z5561 u87 87) u102 102) u112 112),Z1362,Z1362⟩,⟨(R u113 Z2515 113),Z6620,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3337,Z4612⟩,⟨⟨Z1588,(R Z5715 u96 96),Z1588,Z1588⟩,⟨Z2677,(R Z7427 u88 88),Z2677,Z2677⟩,Z3708,(R (R Z4978 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u45 Z633 45),(R Z5257 u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z2017,(R (R Z5818 u102 102) u112 112),Z2017,Z2017⟩,⟨Z2960,(R Z7777 u94 94),Z2960,Z2960⟩,(R Z4114 u76 76)⟩,⟨⟨(R u22 Z1104 22),Z5384,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨(R u43 Z2250 43),(R Z6414 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3145 109),(R Z4533 u112 112)⟩,⟨⟨Z1411,Z5660,Z1411,Z1411⟩,⟨(R u113 Z2551 113),(R Z6810 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3437,Z4668⟩,⟨⟨(R (R Z1650 u16 16) u64 64),Z5739,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2748,(R Z7532 u94 94),Z2748,Z2748⟩,Z3793,(R (R Z5007 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5027 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1782 u66 66) u102 102),(R (R Z5765 u96 96) u102 102),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨Z2807,(R (R Z7604 u64 64) u94 94),Z2807,Z2807⟩,Z3866⟩,⟨⟨Z953,(R Z5282 u79 79),Z953,Z953⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5863 u112 112),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u43 Z3007 43),(R Z7837 u104 104),(R u43 Z3007 43),(R u43 Z3007 43)⟩,Z4266⟩,⟨⟨Z1206,(R Z5530 u87 87),Z1206,Z1206⟩,⟨(R u109 Z2325 109),(R Z6476 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3235 u64 64),(R Z4568 u96 96)⟩,⟨⟨Z1490,(R Z5681 u102 102),Z1490,Z1490⟩,⟨Z2626,(R (R (R Z6855 u64 64) u68 68) u94 94),Z2626,Z2626⟩,Z3560,Z4720⟩⟩,⟨⟨⟨Z314,(R (R Z5050 u76 76) u112 112),Z314,Z314⟩,⟨Z1858,(R Z5786 u96 96),Z1858,Z1858⟩,⟨Z2846,(R (R (R Z7654 u88 88) u94 94) u104 104),Z2846,Z2846⟩,(R (R Z4056 u76 76) u79 79)⟩,⟨⟨Z999,(R Z5333 u87 87),Z999,Z999⟩,⟨(R u43 Z2221 43),(R (R Z6124 u71 71) u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3054,(R Z4416 u87 87)⟩,⟨⟨(R u90 Z1287 90),(R (R Z5547 u87 87) u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6576 u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3301,(R Z4592 u102 102)⟩,⟨⟨Z1576,Z5702,Z1576,Z1576⟩,⟨Z2664,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2664,Z2664⟩,Z3618,(R Z4948 u76 76)⟩⟩,⟨⟨⟨(R u43 Z525 43),(R (R (R Z5225 u79 79) u87 87) u96 96),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1949,Z5806,Z1949,Z1949⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7682 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,(R (R Z4090 u76 76) u102 102)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5368 u112 112),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u107 Z2238 107),Z6332,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3105,Z4508⟩,⟨⟨Z1383,(R (R Z5577 u87 87) u112 112),Z1383,Z1383⟩,⟨(R u113 Z2519 113),(R Z6712 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3353,Z4619⟩,⟨⟨Z1611,Z5719,Z1611,Z1611⟩,⟨(R u113 Z2708 113),(R (R Z7433 u64 64) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3735,(R (R Z4994 u76 76) u102 102)⟩⟩,⟨⟨⟨(R Z749 u16 16),(R Z5264 u79 79),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z2022,(R Z5825 u102 102),Z2022,Z2022⟩,⟨Z2973,(R (R Z7782 u94 94) u104 104),Z2973,Z2973⟩,(R (R Z4200 u79 79) u87 87)⟩,⟨⟨(R u22 Z1113 22),(R Z5393 u102 102),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u107 Z2271 107),(R Z6426 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3158,Z4537⟩,⟨⟨Z1420,(R (R Z5664 u96 96) u102 102),Z1420,Z1420⟩,⟨(R u113 Z2555 113),(R Z6814 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3463,Z4684⟩,⟨⟨(R u49 (R u1 Z1694 1) 49),(R Z5745 u112 112),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u22 Z2754 22),(R Z7552 u104 104),(R u22 Z2754 22),(R u22 Z2754 22)⟩,Z3823,(R Z5011 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z5032 u76 76) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u107 Z1815 107),(R Z5770 u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2821,Z7613,Z2821,Z2821⟩,Z3875⟩,⟨⟨Z970,(R (R Z5288 u79 79) u102 102),Z970,Z970⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5868 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3016 43),(R Z7848 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩,Z4312⟩,⟨⟨(R u22 Z1216 22),(R (R Z5534 u87 87) u102 102),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u45 Z2332 45),(R (R Z6490 u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3242,(R (R Z4572 u96 96) u112 112)⟩,⟨⟨(R (R Z1513 u77 77) u94 94),(R Z5685 u102 102),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨Z2646,(R Z6874 u68 68),Z2646,Z2646⟩,Z3578,(R (R (R Z4927 u76 76) u79 79) u96 96)⟩⟩,⟨⟨⟨Z320,(R Z5054 u76 76),Z320,Z320⟩,⟨Z1877,(R (R Z5791 u102 102) u112 112),Z1877,Z1877⟩,⟨Z2853,(R (R (R Z7659 u64 64) u88 88) u94 94),Z2853,Z2853⟩,(R Z4074 u76 76)⟩,⟨⟨Z1003,Z5352,Z1003,Z1003⟩,⟨(R u43 Z2225 43),(R Z6160 u71 71),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3075 u64 64),(R Z4473 u96 96)⟩,⟨⟨(R u90 Z1342 90),(R Z5552 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u49 Z2505 49),(R Z6586 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3316 u96 96) u112 112),Z4599⟩,⟨⟨Z1580,Z5706,Z1580,Z1580⟩,⟨Z2669,(R Z7414 u94 94),Z2669,Z2669⟩,Z3637,(R (R Z4968 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u107 Z558 107),(R Z5247 u79 79),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1966 u6 6),(R Z5810 u112 112),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u49 Z2902 49),(R Z7737 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4096 u76 76)⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R Z5376 u96 96),(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨Z2242,(R Z6356 u88 88),Z2242,Z2242⟩,(R u45 Z3117 45),(R Z4513 u96 96)⟩,⟨⟨Z1391,(R Z5585 u87 87),Z1391,Z1391⟩,⟨(R u49 Z2525 49),(R (R Z6784 u68 68) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3384,(R Z4628 u102 102)⟩,⟨⟨(R (R (R Z1623 u79 79) u87 87) u96 96),Z5723,(R (R (R Z1623 u79 79) u87 87) u96 96),(R (R (R Z1623 u79 79) u87 87) u96 96)⟩,⟨(R u113 Z2718 113),(R Z7457 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3760,(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5268 u79 79) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z2048 u71 71),(R (R Z5829 u102 102) u112 112),(R Z2048 u71 71),(R Z2048 u71 71)⟩,⟨Z2983,(R Z7787 u94 94),Z2983,Z2983⟩,(R (R Z4216 u79 79) u96 96)⟩,⟨⟨Z1154,(R Z5408 u112 112),Z1154,Z1154⟩,⟨(R u45 Z2299 45),Z6436,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3181 u64 64),Z4547⟩,⟨⟨Z1432,(R Z5668 u96 96),Z1432,Z1432⟩,⟨(R u49 Z2576 49),(R (R Z6822 u68 68) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495,(R Z4695 u112 112)⟩,⟨⟨(R u113 (R u65 Z1723 65) 113),Z5750,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2784 u86 86) u102 102),(R Z7571 u88 88),(R (R Z2784 u86 86) u102 102),(R (R Z2784 u86 86) u102 102)⟩,Z3831,(R (R Z5015 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),(R (R Z5037 u76 76) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u107 Z1828 107),(R Z5778 u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2836 u87 87),(R (R Z7622 u64 64) u104 104),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3881⟩,⟨⟨Z986,(R (R Z5305 u79 79) u112 112),Z986,Z986⟩,⟨Z2178,(R Z5972 u68 68),Z2178,Z2178⟩,(R u107 Z3031 107),(R Z4387 u87 87)⟩,⟨⟨Z1266,(R Z5538 u87 87),Z1266,Z1266⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6540,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3258,(R Z4580 u96 96)⟩,⟨⟨(R u22 Z1521 22),(R Z5693 u112 112),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨Z2651,(R (R (R Z7144 u64 64) u71 71) u94 94),Z2651,Z2651⟩,Z3589,(R (R Z4933 u76 76) u79 79)⟩⟩,⟨⟨⟨Z463,(R (R Z5198 u79 79) u96 96),Z463,Z463⟩,⟨(R (R Z1888 u68 68) u104 104),(R Z5797 u112 112),(R (R Z1888 u68 68) u104 104),(R (R Z1888 u68 68) u104 104)⟩,⟨(R Z2865 u64 64),(R Z7669 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4079 u76 76)⟩,⟨⟨Z1007,Z5357,Z1007,Z1007⟩,⟨(R u107 Z2229 107),Z6298,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3091,(R Z4482 u102 102)⟩,⟨⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R Z5556 u87 87),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R u113 Z2510 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3323,Z4605⟩,⟨⟨Z1584,(R Z5711 u96 96),Z1584,Z1584⟩,⟨Z2673,Z7419,Z2673,Z2673⟩,Z3680,(R (R Z4973 u76 76) u87 87)⟩⟩,⟨⟨⟨(R Z587 u16 16),(R (R Z5253 u79 79) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1996,Z5814,Z1996,Z1996⟩,⟨Z2949,Z7749,Z2949,Z2949⟩,(R (R Z4102 u76 76) u112 112)⟩,⟨⟨(R u22 Z1097 22),(R Z5380 u96 96),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u43 Z2246 43),(R Z6402 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3137 109),Z4520⟩,⟨⟨Z1407,(R Z5655 u102 102),Z1407,Z1407⟩,⟨(R u49 Z2530 49),(R (R Z6800 u68 68) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3417,(R Z4648 u102 102)⟩,⟨⟨Z1636,(R Z5730 u102 102),Z1636,Z1636⟩,⟨(R u113 Z2726 113),(R Z7475 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3764,(R Z5003 u76 76)⟩⟩,⟨⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5274 u79 79) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2054,(R Z5835 u102 102),Z2054,Z2054⟩,⟨(R u90 Z2988 90),(R (R Z7793 u64 64) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩,(R Z4228 u79 79)⟩,⟨⟨Z1158,Z5417,Z1158,Z1158⟩,⟨(R u45 Z2308 45),(R Z6456 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3205 u110 110),(R Z4556 u96 96)⟩,⟨⟨(R Z1439 u26 26),(R Z5672 u102 102),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u113 Z2602 113),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3505,(R Z4703 u112 112)⟩,⟨⟨Z1744,(R (R Z5756 u96 96) u112 112),Z1744,Z1744⟩,⟨Z2791,(R (R Z7577 u64 64) u88 88),Z2791,Z2791⟩,Z3848,(R (R Z5019 u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19974 ok19974)
