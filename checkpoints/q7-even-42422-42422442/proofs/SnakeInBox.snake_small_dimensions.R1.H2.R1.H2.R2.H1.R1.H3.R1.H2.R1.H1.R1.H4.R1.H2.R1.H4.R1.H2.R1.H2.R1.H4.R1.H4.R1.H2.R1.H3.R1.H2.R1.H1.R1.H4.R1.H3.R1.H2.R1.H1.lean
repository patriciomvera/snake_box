import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s22017 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3277175) (lf 155653) (lf 155653)) (node (lf 11342749829) (lf 1144050653250650140) (lf 11342749829) (lf 11342749829)) (node (lf 8412670172895966150788) (lf 87970325954572) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136904835915945)) (node (node (lf 92919001391241) (lf 1008900885470511148) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926672416811) (lf 9150404810258172526636) (lf 59926672416811) (lf 59926672416811)) (node (lf 8781650092566125297862) (lf 93469226270762) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2040053)) (node (node (lf 10035389090457605750796) (lf 9371657637358869921808) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 864788446778294416) (lf 9371864829330008408128) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 581655) (lf 855775192826740774) (lf 581655) (lf 581655)) (lf 8120967233)) (node (node (lf 972865490711134356) (lf 7822257240352062128152) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11658630518499585654812) (lf 7674485120582419595272) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 778319) (lf 1071964470836559940) (lf 778319) (lf 778319)) (lf 3211583))) (node (node (node (lf 1335443) (lf 774708755769425936) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 9371765731446508404766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135164195684672269221896) (lf 765688906493804556) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16846250155)) (node (node (lf 11476770955) (lf 954870335869190202) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723149) (lf 9150485875051465343020) (lf 59927477723149) (lf 59927477723149)) (node (lf 53331750395977) (lf 10738303036) (lf 53331750395977) (lf 53331750395977)) (lf 16577781943)) (node (node (lf 114909770817673) (lf 9150422809263519252496) (lf 114909770817673) (lf 114909770817673)) (node (lf 16376021156) (lf 8265096220299510841420) (lf 16376021156) (lf 16376021156)) (node (lf 6510288969) (lf 93465736609834) (lf 6510288969) (lf 6510288969)) (lf 3293455)) (node (node (lf 10478020865789331144716) (lf 9371873814539030609944) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691405471) (lf 747672308961034248) (lf 106115691405471) (lf 106115691405471)) (lf 843877) (lf 3457353))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 9372062969021915398174) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 1044912086343712780) (lf 13893214411) (lf 13893214411)) (lf 16040911055)) (node (node (lf 112711552868493) (lf 927851487487967304) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468647) (lf 9150422830154240180278) (lf 16040468647) (lf 16040468647)) (node (lf 123709085556937) (lf 8781415881189735350308) (lf 123709085556937) (lf 123709085556937)) (lf 8523833403)) (node (node (lf 14295408787) (lf 756688302966538264) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220161190) (lf 1004417075240370184) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 96764271493168) (lf 761931) (lf 761931)) (lf 3522845)) (node (node (lf 8191210140627843104910) (lf 819749693805658140) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 74770817679368) (lf 140200551833759) (lf 140200551833759)) (lf 7315726437) (lf 3473749))) (node (node (node (lf 1122313) (lf 927848736225869854) (lf 1122313) (lf 1122313)) (node (lf 1044931881915957384) (lf 8265006128515753967656) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 100344827939109294114897932) (lf 87970862825492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7986913395)) (node (node (lf 113809185431687) (lf 1144037463741677664) (lf 113809185431687) (lf 113809185431687)) (node (lf 1450033) (lf 7822320309438543102010) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 1071946878650122276) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523800639)) (node (node (lf 12282224791) (lf 8264898033328603856920) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 14160855100) (lf 1531963) (lf 1531963)) (node (lf 2056347) (lf 1044939574134423612) (lf 2056347) (lf 2056347)) (lf 3326247)) (node (node (lf 1008911880453079184) (lf 918839882200645660) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 581699) (lf 720654015100207116) (lf 581699) (lf 581699)) (lf 7047274535) (lf 3539297)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 6715389548831227346974) (lf 1368103) (lf 1368103)) (node (lf 13893181639) (lf 6272631652368769122316) (lf 13893181639) (lf 13893181639)) (lf 136904835670185)) (node (node (lf 6198790635083801870468) (lf 837769597188259894) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898317) (lf 8264979109117012951084) (lf 33538124898317) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 1044928582776586282) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2007253)) (node (node (lf 88520417992845) (lf 9371702673355143708688) (lf 88520417992845) (lf 88520417992845)) (node (lf 11289668611578869858322) (lf 9371873836529263165504) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2023641) (lf 6567833617236861780010) (lf 2023641) (lf 2023641)) (lf 3252619)) (node (node (lf 1269787) (lf 7822284261949826400280) (lf 1269787) (lf 1269787)) (node (lf 35738356244535) (lf 765699906710355976) (lf 35738356244535) (lf 35738356244535)) (lf 1827023) (lf 3408193))) (node (node (node (lf 2483101701) (lf 954870333050617872) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 9150422816960100646942) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 792710504258076684) (lf 128106595131529) (lf 128106595131529)) (lf 7315497005)) (node (node (lf 1155085) (lf 900825489529700416) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395921) (lf 1044949473497514064) (lf 53331750395921) (lf 53331750395921)) (lf 66528440393785)) (node (node (lf 7674566190327676371080) (lf 8265006115321614434320) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499191) (lf 9372062994310682837068) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 1044928579286925354) (lf 8120901657) (lf 8120901657)) (lf 3457297)) (node (node (lf 10478164998020038557708) (lf 9371954879332323426328) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200686117047) (lf 6567806576947399835656) (lf 140200686117047) (lf 140200686117047)) (lf 942187) (lf 3391821))) (node (node (node (lf 13221798021) (lf 107215269134364) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999369) (lf 7527046293573482151976) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634004080183119200394) (lf 7674701295563557027852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 909421)) (node (node (lf 7527046280383705464964) (lf 1117004870861127756) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819194023) (lf 9371810780636921724982) (lf 12819194023) (lf 12819194023)) (node (lf 1008921229322191048) (lf 792723701618835492) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 2056427)) (node (node (lf 1237015) (lf 1008889885857382424) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 76971384438796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 614427) (lf 1044931877821808688) (lf 614427) (lf 614427)) (lf 3473695)) (node (node (lf 106113677910169) (lf 918828887084204060) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260921) (lf 74774038904840) (lf 35738356260921) (lf 35738356260921)) (lf 7852630117) (lf 3473751))) (node (node (node (lf 40133852274697) (lf 1008898686447255592) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736873683535806474) (lf 9371846801737359360040) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 990906280989769924) (lf 738671706776043540) (lf 990906280989769924) (lf 990906280989769924)) (lf 16846332147)) (node (node (lf 13892837519) (lf 7084234350616960499728) (lf 13892837519) (lf 13892837519)) (node (lf 35737416572945) (lf 9150539925943575281722) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 1071946878650515492) (lf 134704470204565) (lf 134704470204565)) (lf 1148555360443678942)) (node (node (lf 31337759301641) (lf 6862963498122637312024) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064487979) (lf 5460866824533992112136) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321741) (lf 1071964470836232252) (lf 6510321741) (lf 6510321741)) (lf 3244331)) (node (node (lf 352291) (lf 1144019866924613660) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7674485122781442850828) (lf 1613893) (lf 1613893)) (lf 16577798375) (lf 3342697)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 7822194193255813709854) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 738667308729532428) (lf 1646665) (lf 1646665)) (lf 9150634525732254580904)) (node (node (lf 7379454317793767399556) (lf 1008913531129298998) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 7527136367765052981292) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 10737909816) (lf 5436465229) (lf 5436465229)) (lf 8523800631)) (node (node (lf 97317584773263) (lf 7822194185559232315408) (lf 97317584773263) (lf 97317584773263)) (node (lf 12282388627) (lf 9150593972437638709312) (lf 12282388627) (lf 12282388627)) (node (lf 1630359) (lf 801734199408476202) (lf 1630359) (lf 1630359)) (lf 3547567)) (node (node (lf 3959676955) (lf 7822320290746845429784) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956063) (lf 6125057697579801018376) (lf 69823350956063) (lf 69823350956063)) (lf 12986944728738600517712) (lf 3195205))) (node (node (node (lf 4630618117) (lf 878304192119652376) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 7822320294045380313118) (lf 57727649128487) (lf 57727649128487)) (node (lf 7969930299079227113608) (lf 801717703244398604) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449960527)) (node (node (lf 24740957921293) (lf 954868685058244672) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119165653132) (lf 9371873825534146887724) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436416017) (lf 747687705345048612) (lf 5436416017) (lf 5436416017)) (lf 8121032761)) (node (node (lf 7748434236364146507923) (lf 9371846788543219826704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65425170178103) (lf 9150593980134220103758) (lf 65425170178103) (lf 65425170178103)) (node (lf 14564368537) (lf 96761050234928) (lf 14564368537) (lf 14564368537)) (lf 3408153)) (node (node (lf 10551960982613777399822) (lf 1116979577059786780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325111) (lf 765686710691774472) (lf 12819325111) (lf 12819325111)) (lf 1876163) (lf 3359055))) (node (node (node (lf 2617368583) (lf 136352529055772) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289447) (lf 9150359772062875484200) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928551710733) (lf 765690006005432334) (lf 59928551710733) (lf 59928551710733)) (lf 909361)) (node (node (lf 1171471) (lf 1117005970372755534) (lf 1171471) (lf 1171471)) (node (lf 16040583339) (lf 9371900852629469298742) (lf 16040583339) (lf 16040583339)) (node (lf 1008921229187940496) (lf 801730900873592868) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16846250171)) (node (node (lf 3691241495) (lf 7822131139562495524888) (lf 3691241495) (lf 3691241495)) (node (lf 31339772715033) (lf 122604942622732) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810635) (lf 1044932977064640562) (lf 1810635) (lf 1810635)) (lf 3195173)) (node (node (lf 123708011454623) (lf 1116987273641295900) (lf 123708011454623) (lf 123708011454623)) (node (lf 11806208975238779568176) (lf 74774038937608) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7852564517) (lf 3440987))) (node (node (node (lf 79791760605869319544422404) (lf 864785690750451747) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 9372062974519473537064) (lf 15772000427) (lf 15772000427)) (node (lf 990906280989720716) (lf 765702107344224292) (lf 990906280989720716) (lf 990906280989720716)) (lf 2007157)) (node (node (lf 44531361898509) (lf 9371630615761105649680) (lf 44531361898509) (lf 44531361898509)) (node (lf 11879686313) (lf 9372062984415078187066) (lf 11879686313) (lf 11879686313)) (node (lf 9002984002601856041108) (lf 792724797640802342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1040505)) (node (node (lf 10330573028832560988180) (lf 7600833261072361553944) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1126004372998078634) (lf 6493884492663606050824) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241755165) (lf 127550597431356) (lf 6241755165) (lf 6241755165)) (lf 3227955)) (node (node (lf 1400995) (lf 1117004865827602460) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 6493920523659648335884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15503777959) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 7379517371482252951582) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 747674511205515276) (lf 44535120437257) (lf 44535120437257)) (lf 7449960491)) (node (node (lf 5033271307) (lf 878307492936286266) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416781) (lf 9150449846254446313516) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523123217) (lf 104464342564924) (lf 44535523123217) (lf 44535523123217)) (lf 16712130743)) (node (node (lf 114908697043081) (lf 7527091316375616405520) (lf 114908697043081) (lf 114908697043081)) (node (lf 16443138213) (lf 9150539933640156676168) (lf 16443138213) (lf 16443138213)) (node (lf 6510288981) (lf 855777391849996330) (lf 6510288981) (lf 6510288981)) (lf 3178765)) (node (node (lf 12550627475) (lf 9150503878454858579992) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672799) (lf 7674584199774221926408) (lf 69823216672799) (lf 69823216672799)) (lf 8302034753247350751392) (lf 3227975))) (node (node (node (lf 9463472261) (lf 1008889885857701912) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061861) (lf 9150539910550412492830) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262142083443753096) (lf 76969840934924) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773485263)) (node (node (lf 81000834017446539126980612) (lf 1116998271643877440) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879669903) (lf 9150593961442522431532) (lf 11879669903) (lf 11879669903)) (node (lf 114912858316945) (lf 765702100633337892) (lf 114912858316945) (lf 114912858316945)) (lf 1121531563521933528)) (node (node (lf 46731190509573) (lf 9371900831738748370960) (lf 46731190509573) (lf 46731190509573)) (node (lf 93696104730989123407757334) (lf 9371954912317672259668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885001) (lf 855780690384879664) (lf 16711885001) (lf 16711885001)) (lf 3375389)) (node (node (lf 105014166282395) (lf 900812289282998300) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325179) (lf 8560081958509419560968) (lf 17114325179) (lf 17114325179)) (lf 1925315) (lf 3539279))) (node (node (node (lf 13355786375) (lf 774706001822973982) (lf 13355786375) (lf 13355786375)) (node (lf 128104984289417) (lf 9150404808059149271080) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344827939109294114947140) (lf 8781532962685419290638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 892977)) (node (node (lf 9961376916589078724614) (lf 1117009268907638868) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 7822284280641524072506) (lf 16040386703) (lf 16040386703)) (node (lf 1728659) (lf 882795691481989156) (lf 1728659) (lf 1728659)) (lf 2048220)) (node (node (lf 12282175639) (lf 6346436649659320827928) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023593) (lf 116010288382000) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 104457765879864) (lf 1728715) (lf 1728715)) (lf 3211559)) (node (node (lf 123708011454609) (lf 918836583665713180) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115624206496) (lf 8560226073697495678984) (lf 106115624206496) (lf 106115624206496)) (lf 15638241445) (lf 3408225))) (node (node (node (lf 110512261111943) (lf 900814494413422636) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 7527091331768779194412) (lf 1417261) (lf 1417261)) (node (lf 100948774286038799349235726) (lf 91270203015206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16712114419)) (node (node (lf 26939175837705) (lf 1116971880478375952) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953460881) (lf 9371846814931498893376) (lf 12953460881) (lf 12953460881)) (node (lf 974937) (lf 8560090982201348735014) (lf 974937) (lf 974937)) (lf 1040449)) (node (node (lf 88520954929289) (lf 9371720692151699734552) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738222026797) (lf 7674476113383164837896) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832804045) (lf 8560226106682844512324) (lf 14832804045) (lf 14832804045)) (lf 3326265)) (node (node (lf 88255274378863047984037892) (lf 1117009263874179100) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 738678309214519308) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 8121032745) (lf 3277173))))) (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (node (lf 15369314469) (lf 6346436652957855711262) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 1044923083876270092) (lf 1630279) (lf 1630279)) (lf 128108608430249)) (node (node (lf 110511187435657) (lf 1008913530458210348) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538124898341) (lf 9371765739143089799212) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 855777398426681386) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16712114389)) (node (node (lf 10035389090457605750792) (lf 6346436645261274316816) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 7822347334334842257472) (lf 1466419) (lf 1466419)) (node (lf 974871) (lf 1044926379994873894) (lf 974871) (lf 974871)) (lf 794689)) (node (node (lf 972861642219094152) (lf 8264979098121896673304) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1423172670715281452) (lf 8781289765007005958152) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1040479) (lf 1071971067906326608) (lf 1040479) (lf 1040479)) (lf 3244351))) (node (node (node (lf 1597587) (lf 878304191582781456) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 7379535385880762466334) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 7010528436916257636364) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15772246187)) (node (node (lf 13624254603) (lf 1008913531397734458) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292645) (lf 9371846803936382615596) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436448841) (lf 1044942876427747396) (lf 5436448841) (lf 5436448841)) (lf 9372063017957968363702)) (node (node (lf 114910844559497) (lf 9371783738148436525072) (lf 114910844559497) (lf 114910844559497)) (node (lf 16376021140) (lf 9150539935839179931724) (lf 16376021140) (lf 16376021140)) (node (lf 6510288921) (lf 1071950177185005610) (lf 6510288921) (lf 6510288921)) (lf 3375377)) (node (node (lf 10478164980977407000588) (lf 9150539907251877609496) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200686117051) (lf 7674593206973476683784) (lf 140200686117051) (lf 140200686117051)) (lf 876645) (lf 3539273))) (node (node (node (lf 13221601413) (lf 94568939094044) (lf 13221601413) (lf 13221601413)) (node (lf 31339370061833) (lf 6715389554328785485864) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772262603) (lf 76973062193164) (lf 15772262603) (lf 15772262603)) (lf 17114718415)) (node (node (lf 112711552835717) (lf 1117002671837872200) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243151) (lf 7822284278442500816950) (lf 12819243151) (lf 12819243151)) (node (lf 114912724066449) (lf 6567833613938326896676) (lf 114912724066449) (lf 114912724066449)) (lf 8255266875)) (node (node (lf 14295441557) (lf 774702701744455704) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974220161174) (lf 1044909887320645640) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761883) (lf 1071953475719888944) (lf 761883) (lf 761883)) (lf 3359007)) (node (node (lf 8191210140627843072142) (lf 837764092583575580) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 855758700152291336) (lf 17114325151) (lf 17114325151)) (lf 7852597349) (lf 3539285))) (node (node (node (lf 40133852209159) (lf 1116999920575774750) (lf 40133852209159) (lf 40133852209159)) (node (lf 1044931881915941000) (lf 9150449844055423057960) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082829) (lf 936836693356052500) (lf 114912724082829) (lf 114912724082829)) (lf 7852679219)) (node (node (lf 10671497359) (lf 1144050657881211000) (lf 10671497359) (lf 10671497359)) (node (lf 26941055115281) (lf 8265060181606887161914) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400632852) (lf 8560145024297365651492) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523735103)) (node (node (lf 12282159239) (lf 9150341748868272947224) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399027) (lf 14966161468) (lf 34638710399027) (lf 34638710399027)) (node (lf 9224371956932425629850) (lf 104460852903996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3457321)) (node (node (lf 1008911880453030032) (lf 954868679756480540) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1614019) (lf 6051171644292049518604) (lf 1614019) (lf 1614019)) (lf 7449927719) (lf 3260771)))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 1138821) (lf 1138821)) (node (lf 10846928731713944436742) (lf 6862963501421172195358) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15503794375) (lf 6493992581253686394892) (lf 15503794375) (lf 15503794375)) (lf 1117020816129425608)) (node (node (lf 7379382255801213173892) (lf 878304194132918326) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477723179) (lf 9150422824656682041388) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712209) (lf 93469226663978) (lf 1712209) (lf 1712209)) (lf 2023543)) (node (node (lf 97316511015053) (lf 6715389541134645952528) (lf 97316511015053) (lf 97316511015053)) (node (lf 11289920815357227327522) (lf 8265096213702441074752) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777815) (lf 792726996932493354) (lf 1777815) (lf 1777815)) (lf 3285391)) (node (node (lf 2080612379) (lf 8265006119719660945432) (lf 2080612379) (lf 2080612379)) (node (lf 35738356244511) (lf 87970057519112) (lf 35738356244511) (lf 35738356244511)) (lf 2089183) (lf 3440961))) (node (node (node (lf 4630585349) (lf 1008913528579162128) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 7822284265248361283614) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668971721) (lf 7674638245168773726220) (lf 128107668971721) (lf 128107668971721)) (lf 13429720636300764741676)) (node (node (lf 15944059559947) (lf 900827140743299136) (lf 15944059559947) (lf 15944059559947)) (node (lf 792728653582860428) (lf 9371864818334892130348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436448785) (lf 1071984265401319528) (lf 5436448785) (lf 5436448785)) (lf 8121131113)) (node (node (lf 7674638247921714299016) (lf 9150449830861283524624) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 34638441930803) (lf 8265096221399022469198) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272277) (lf 1071950177185398826) (lf 15101272277) (lf 15101272277)) (lf 3522833)) (node (node (lf 1302559) (lf 9372062965723380514840) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 765686707470549000) (lf 12953575583) (lf 12953575583)) (lf 106994141370981130044981282) (lf 3440973))) (node (node (node (lf 7231862348606289805445) (lf 113262784528412) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 89464347826477860678565896) (lf 7600833269868454576168) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1679437) (lf 855760902262603788) (lf 1679437) (lf 1679437)) (lf 7449976881)) (node (node (lf 918828891648401546) (lf 1144026468625399884) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11476983951) (lf 7822347328837284118582) (lf 11476983951) (lf 11476983951)) (node (lf 941365585509941392) (lf 801730897652367396) (lf 941365585509941392) (lf 941365585509941392)) (lf 2056379)) (node (node (lf 1677910035) (lf 1116976278524887064) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558569) (lf 116007872462860) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825608356753915930) (lf 8781695110963702595632) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490079)) (node (node (lf 123705863954585) (lf 927836086473162780) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592313) (lf 855758700152324104) (lf 4362592313) (lf 4362592313)) (lf 7315693637) (lf 3539287))) (node (node (node (lf 40134926016521) (lf 1116985077504344104) (lf 40134926016521) (lf 40134926016521)) (node (lf 90068884532266470469812234) (lf 9371900844932887904296) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8117504253868195217548) (lf 882786895388966932) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662515)) (node (node (lf 7600770206283894702214) (lf 7526956208386795044880) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362477609) (lf 9371900854828492554298) (lf 4362477609) (lf 4362477609)) (node (lf 9003002018649834406084) (lf 765703200144965670) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1148555360443547838)) (node (node (lf 31337759285257) (lf 7084324427007554584600) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638576115755) (lf 720652915320127496) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 1044949469739221052) (lf 6510321693) (lf 6510321693)) (lf 3309867)) (node (node (lf 417827) (lf 1008916274136809500) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 639588120148426764) (lf 46734412161093) (lf 46734412161093)) (lf 15638257863) (lf 3178861)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 10847144912192639614982) (lf 8264916051025648255006) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 738667311950757900) (lf 57729259987013) (lf 57729259987013)) (lf 1117020816129196200)) (node (node (lf 1138699) (lf 1116992774085738550) (lf 1138699) (lf 1138699)) (node (lf 59926672416805) (lf 7600923344060025405484) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523155985) (lf 107762877497400) (lf 44535523155985) (lf 44535523155985)) (lf 113039213253971786519593014)) (node (node (lf 114909770817679) (lf 9150359758868735950864) (lf 114909770817679) (lf 114909770817679)) (node (lf 12550824083) (lf 9371954901322555981888) (lf 12550824083) (lf 12550824083)) (node (lf 2023575) (lf 93462515351594) (lf 2023575) (lf 2023575)) (lf 3178761)) (node (node (lf 10671579283) (lf 9150485864056349065240) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148511) (lf 6272631650169745866760) (lf 34638576148511) (lf 34638576148511)) (lf 123709890896033) (lf 3227973))) (node (node (node (lf 2483200005) (lf 878307490654584856) (lf 2483200005) (lf 2483200005)) (node (lf 31338833174537) (lf 9150485867354883948574) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560226109437932765320) (lf 801717703512834060) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8523735143)) (node (node (lf 42333143965709) (lf 954870336271843392) (lf 42333143965709) (lf 42333143965709)) (node (lf 96768634421388) (lf 8265096202707324796972) (lf 96768634421388) (lf 96768634421388)) (node (lf 6510223377) (lf 6494019616045590200356) (lf 6510223377) (lf 6510223377)) (lf 113643491687329514818043960)) (node (node (lf 1220629) (lf 9150503874056812068880) (lf 1220629) (lf 1220629)) (node (lf 65424767508519) (lf 9371954909019137376334) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101272265) (lf 882802288551723056) (lf 15101272265) (lf 15101272265)) (lf 3424537)) (node (node (lf 10551960982613777367054) (lf 1144001175226662940) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911309471) (lf 792708304966385672) (lf 105015911309471) (lf 105015911309471)) (lf 1876131) (lf 3408207))) (node (node (node (lf 4765048839) (lf 139651063988252) (lf 4765048839) (lf 4765048839)) (node (lf 97318121808009) (lf 9371720700947792756776) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162629) (lf 7674638246268285353998) (lf 59928820162629) (lf 59928820162629)) (lf 893033)) (node (node (lf 43432789811215) (lf 1144027568137027662) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419471) (lf 9150593966940080570422) (lf 16040419471) (lf 16040419471)) (node (lf 696403) (lf 90163980468260) (lf 696403) (lf 696403)) (lf 16779215068)) (node (node (lf 10268893331) (lf 8264852997332330070040) (lf 10268893331) (lf 10268893331)) (node (lf 66524279136297) (lf 114359947386960) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056413) (lf 97863783120946) (lf 2056413) (lf 2056413)) (lf 3227941)) (node (node (lf 106113677861009) (lf 1144008871808172060) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 1071931485487333384) (lf 106115691323553) (lf 106115691323553)) (lf 6778560549) (lf 3539291))) (node (node (node (lf 84122371432583) (lf 864785697394393132) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550758539) (lf 6863008545114027376684) (lf 12550758539) (lf 12550758539)) (node (lf 1695823) (lf 90170691387428) (lf 1695823) (lf 1695823)) (lf 66528306159701)) (node (node (lf 26939175854089) (lf 774698303697944592) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460909) (lf 7822320312737077985344) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 7674638259462424887334) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523817057)) (node (node (lf 84628054252196339615170568) (lf 7822194189957278826520) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998078618) (lf 6567671468958578475016) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305045) (lf 1071984262045827132) (lf 15101305045) (lf 15101305045)) (lf 3359031)) (node (node (lf 1466531) (lf 1117005965339246620) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 666609714691473420) (lf 117111747322053) (lf 117111747322053)) (lf 1908841) (lf 3178869)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 127005875314855) (lf 7600878300367170224158) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 6494019602851450667020) (lf 57729259970569) (lf 57729259970569)) (lf 16846282987)) (node (node (lf 2885804043) (lf 900827140340645946) (lf 2885804043) (lf 2885804043)) (node (lf 33538124849165) (lf 9371810775139363586092) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223439) (lf 107762877497404) (lf 6510223439) (lf 6510223439)) (lf 17114783987)) (node (node (lf 97317584773261) (lf 8264961079325340647440) (lf 97317584773261) (lf 97317584773261)) (node (lf 16443138197) (lf 9371900862525073948744) (lf 16443138197) (lf 16443138197)) (node (lf 5973385289) (lf 882798990016872490) (lf 5973385289) (lf 5973385289)) (lf 3244301)) (node (node (lf 12550627467) (lf 9371864807339775852568) (lf 12550627467) (lf 12550627467)) (node (lf 11732696719620923932726) (lf 738665112927502344) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 1013431976714764448) (lf 3375433))) (node (node (node (lf 11074084997) (lf 1008913529116033048) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 9371900839435329765406) (lf 57727649128485) (lf 57727649128485)) (node (lf 1663051) (lf 855760899175546892) (lf 1663051) (lf 1663051)) (lf 17114718443)) (node (node (lf 81000834017453136196747268) (lf 1116999922857476160) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040468651) (lf 9371954890327439704108) (lf 16040468651) (lf 16040468651)) (node (lf 123709085573321) (lf 7010528450110397169700) (lf 123709085573321) (lf 123709085573321)) (lf 136905708339416)) (node (node (lf 10182981044251920580612) (lf 9150593946049359642640) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642841239) (lf 9372062998708729348180) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564270233) (lf 882802288551755824) (lf 14564270233) (lf 14564270233)) (lf 3391773)) (node (node (lf 105014166282391) (lf 1008898681950502940) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 8781442887394336833544) (lf 140200551866527) (lf 140200551866527)) (lf 1990851) (lf 3375445))) (node (node (node (lf 11208417415) (lf 878296495940796446) (lf 11208417415) (lf 11208417415)) (node (lf 792726454291169416) (lf 9371765736944066543656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344237589254090412032012) (lf 8781587005880947834894) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 860241)) (node (node (lf 9961593097067773902854) (lf 1144030866671910996) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040583311) (lf 8265006138411358617658) (lf 16040583311) (lf 16040583311)) (node (lf 1744981) (lf 936838887815741476) (lf 1744981) (lf 1744981)) (lf 16779215068)) (node (node (lf 10671546515) (lf 6715371531134182948888) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023577) (lf 116010288775216) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 127550328635448) (lf 2056403) (lf 2056403)) (lf 3227943)) (node (node (lf 864779649745617040) (lf 1008908577555300380) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115624206496) (lf 936823496532164616) (lf 106115624206496) (lf 106115624206496)) (lf 16443547845) (lf 3440993))) (node (node (node (lf 84122371432581) (lf 918828892922937388) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131685) (lf 7600878308063751618604) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644900102929465358) (lf 792727003643379754) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007283)) (node (node (lf 44531361882121) (lf 1143993478645252112) (lf 44531361882121) (lf 44531361882121)) (node (lf 106114751766697) (lf 7822338327135587500096) (lf 106114751766697) (lf 106114751766697)) (node (lf 729111) (lf 91263492096038) (lf 729111) (lf 729111)) (lf 8523620417)) (node (node (lf 88520954912905) (lf 8264961083723387158552) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222026781) (lf 630578721870413832) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810645) (lf 936856481880997956) (lf 1810645) (lf 1810645)) (lf 3178813)) (node (node (lf 10773348921001831055364) (lf 1144030862041055260) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 747685508469276684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047028777) (lf 3309941))))) (node (node (node (node (node (lf 155655) (lf 3408249) (lf 155655) (lf 155655)) (node (lf 11611185285) (lf 6862945487022662680606) (lf 11611185285) (lf 11611185285)) (node (lf 5302198343) (lf 87970326347788) (lf 5302198343) (lf 5302198343)) (lf 136904835899561)) (node (node (lf 110512261177481) (lf 1116987276527599660) (lf 110512261177481) (lf 110512261177481)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 882798996190953514) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16443547861)) (node (node (lf 10035389090457605734408) (lf 8264898028930557345808) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 32439284424723) (lf 8265069192104676802624) (lf 32439284424723) (lf 32439284424723)) (node (lf 103367511432038938879508502) (lf 91266713354278) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3187075)) (node (node (lf 972865490711134344) (lf 9150422813661565763608) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1423172670715166748) (lf 6272559592575707807752) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 778271) (lf 1071984262045859944) (lf 778271) (lf 778271)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 878307490117713936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 7822257243650597011486) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 765688909715030028) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1126030764498567338)) (node (node (lf 13624270987) (lf 1116999922454822970) (lf 13624270987) (lf 13624270987)) (node (lf 97318390292621) (lf 7822338316140471222316) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388905489) (lf 107762877825092) (lf 44535388905489) (lf 44535388905489)) (lf 2039929)) (node (node (lf 114910844690577) (lf 7379562399781945344016) (lf 114910844690577) (lf 114910844690577)) (node (lf 134152365310100) (lf 9371900864724097204300) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901705) (lf 8560145027595900534826) (lf 8120901705) (lf 8120901705)) (lf 3408145)) (node (node (lf 10478164998020038606868) (lf 9371900836136794882072) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 8560036922513145774088) (lf 12953575607) (lf 12953575607)) (lf 876647) (lf 3244363))) (node (node (node (lf 11074183301) (lf 107214597963804) (lf 11074183301) (lf 11074183301)) (node (lf 57728186064937) (lf 6862963506918730334248) (lf 57728186064937) (lf 57728186064937)) (node (lf 13758980235) (lf 1071933684510588940) (lf 13758980235) (lf 13758980235)) (lf 1144045712696983758)) (node (node (lf 774698310208405636) (lf 1144024269602144328) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583345) (lf 8265006136212335362102) (lf 16040583345) (lf 16040583345)) (node (lf 123709085556881) (lf 792723698397610020) (lf 123709085556881) (lf 123709085556881)) (lf 2089211)) (node (node (lf 14295408773) (lf 819738698689249304) (lf 14295408773) (lf 14295408773)) (node (lf 1107986125593821334) (lf 1004392886252634124) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 680011) (lf 855780693471903792) (lf 680011) (lf 680011)) (lf 3408159)) (node (node (lf 8191210140077751713934) (lf 864785690750451740) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588751548574) (lf 936823494652919816) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7047258181) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 1144021518340046878) (lf 40133852209157) (lf 40133852209157)) (node (lf 10994520700901422022666) (lf 9371810772940340330536) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912724033677) (lf 1044923084413141012) (lf 114912724033677) (lf 114912724033677)) (lf 8255365235)) (node (node (lf 113810124972175) (lf 684626310076760080) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 9150503897146556252218) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974708232082422267924) (lf 855774096402137124) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 115457101795695841518534718)) (node (node (lf 6715326495144419672198) (lf 9371702677753190219800) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638710399019) (lf 1044951125986181200) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810525) (lf 1044942872669356092) (lf 1810525) (lf 1810525)) (lf 3162411)) (node (node (lf 303139) (lf 1008911876090232860) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 6493893502061884063756) (lf 1630403) (lf 1630403)) (lf 6912794663) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 10847144912192706764834) (lf 7084324430306089467934) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 13490512007) (lf 6567779557548658819084) (lf 13490512007) (lf 13490512007)) (lf 1117020816129425576)) (node (node (lf 7379454313395251101828) (lf 878307492667850806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964941) (lf 9371783753541599313964) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 1098971778305130538) (lf 44535523156041) (lf 44535523156041)) (lf 8523817079)) (node (node (lf 88520417992841) (lf 6862963493724590800912) (lf 88520417992841) (lf 88520417992841)) (node (lf 11289920813158002606098) (lf 9150539929242110165056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023635) (lf 792727000153718826) (lf 2023635) (lf 2023635)) (lf 3293443)) (node (node (lf 3959660571) (lf 9150449835259330035736) (lf 3959660571) (lf 3959660571)) (node (lf 35738356211743) (lf 936836692550746120) (lf 35738356211743) (lf 35738356211743)) (lf 1826975) (lf 3506497))) (node (node (node (lf 1409392645) (lf 1116999919636250640) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061863) (lf 9150449838557864919070) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035209) (lf 8560081960708442816524) (lf 128107132035209) (lf 128107132035209)) (lf 1957999)) (node (node (lf 42333143932939) (lf 918841539252813888) (lf 42333143932939) (lf 42333143932939)) (node (lf 96768634470564) (lf 7822347323339725979692) (lf 96768634470564) (lf 96768634470564)) (node (lf 6510223433) (lf 6494001601647080685604) (lf 6510223433) (lf 6510223433)) (lf 8121131065)) (node (node (lf 3422724115) (lf 9371810759746200797200) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 9150539936938691559502) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 801737494722134064) (lf 14564368585) (lf 14564368585)) (lf 3178773)) (node (node (lf 10551960965571011592206) (lf 774706000279355420) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 7010528434717234380808) (lf 17114341567) (lf 17114341567)) (lf 1892581) (lf 3457357))) (node (node (node (lf 2617319431) (lf 123158389325852) (lf 2617319431) (lf 2617319431)) (node (lf 97318121824421) (lf 7822194198753371848744) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162635) (lf 738668408241160206) (lf 59928820162635) (lf 59928820162635)) (lf 909417)) (node (node (lf 918828891447050372) (lf 954876383787122766) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040419495) (lf 8265096208204882935862) (lf 16040419495) (lf 16040419495)) (node (lf 1008921229322190992) (lf 7010564478907416199204) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114816699)) (node (node (lf 2080579607) (lf 1143997876691763224) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558553) (lf 122604942229516) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 1071953475720282160) (lf 1827037) (lf 1827037)) (lf 3522847)) (node (node (lf 106113677910161) (lf 954857684640038940) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362575929) (lf 936823494652952584) (lf 4362575929) (lf 4362575929)) (lf 7315693605) (lf 3359067))) (node (node (node (lf 40134926082057) (lf 1116999921246863400) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380117200906) (lf 9150593959243499175976) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 990906280989769868) (lf 1071938082557100052) (lf 990906280989769868) (lf 990906280989769868)) (lf 16577880243)) (node (node (lf 1187857) (lf 8264825971336519286800) (lf 1187857) (lf 1187857)) (node (lf 3288670225) (lf 9150593969139103825978) (lf 3288670225) (lf 3288670225)) (node (lf 8117540287063797563540) (lf 7010528451209908797478) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1148555359906676926)) (node (node (lf 10330428896601853558792) (lf 7379472332187444281368) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 67624193450035) (lf 6051162634893771505672) (lf 67624193450035) (lf 67624193450035)) (node (lf 6241820749) (lf 114356457701436) (lf 6241820749) (lf 6241820749)) (lf 3162419)) (node (node (lf 1351843) (lf 1117002666804314140) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 720657313635139596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638257831) (lf 3309933)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 12282306727) (lf 9150359766565317345310) (lf 12282306727) (lf 12282306727)) (node (lf 40136939708425) (lf 6272640659568023879692) (lf 40136939708425) (lf 40136939708425)) (lf 1117020815994978472)) (node (node (lf 1006739467) (lf 1116999922186387510) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350157) (lf 7822284272944942678060) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412361) (lf 114359947362360) (lf 53331750412361) (lf 53331750412361)) (lf 17114800375)) (node (node (lf 88520417976457) (lf 9371720687753653223440) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273685835922) (lf 9372062987713613070400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002143725928598) (lf 855777391849963562) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3293449)) (node (node (lf 10671579275) (lf 9371846792941266337816) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705591) (lf 6493992579054663139336) (lf 69823216705591) (lf 69823216705591)) (lf 123709622460577) (lf 3260741))) (node (node (node (lf 4630683653) (lf 927848735823216664) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 9150503881753393463326) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 8560090967907697573900) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7449927759)) (node (node (lf 42334217707533) (lf 1008911880586788928) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879669927) (lf 9150539918246993887276) (lf 11879669927) (lf 11879669927)) (node (lf 114912858317001) (lf 6567806592340562624548) (lf 114912858317001) (lf 114912858317001)) (lf 136905708437736)) (node (node (lf 46731190509587) (lf 8265096187314162008080) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638307680295) (lf 9372062995410194464846) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 1044931877552980016) (lf 16711950553) (lf 16711950553)) (lf 3473689)) (node (node (lf 86441664369572064459407374) (lf 774711497837576220) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866551) (lf 7010555456314998652936) (lf 140200551866551) (lf 140200551866551)) (lf 1925351) (lf 3440975))) (node (node (node (lf 9597689991) (lf 774706000279396382) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 7084369471799921393704) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535388872717) (lf 78072573820942) (lf 44535388872717) (lf 44535388872717)) (lf 7315726417)) (node (node (lf 43432789794827) (lf 1008922877850550356) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819161231) (lf 9371954895824997842998) (lf 12819161231) (lf 12819161231)) (node (lf 1745107) (lf 90167201693732) (lf 1745107) (lf 1745107)) (lf 2048244)) (node (node (lf 10671562903) (lf 9150296712871999160344) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136281) (lf 122606552842276) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810587) (lf 8560145031993947045938) (lf 1810587) (lf 1810587)) (lf 3309861)) (node (node (lf 123705863905425) (lf 918834384642424860) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953567408) (lf 7674701293364533772296) (lf 12953567408) (lf 12953567408)) (lf 16443580645) (lf 3318163))) (node (node (node (lf 92918464454791) (lf 864785690951942188) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772115115) (lf 7084369473998944649260) (lf 15772115115) (lf 15772115115)) (node (lf 43435743043599) (lf 90170691780644) (lf 43435743043599) (lf 43435743043599)) (lf 1675405039932162148)) (node (node (lf 44531361898505) (lf 819734300642738192) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460905) (lf 8265042170506912530496) (lf 12953460905) (lf 12953460905)) (node (lf 778329) (lf 8560081975002093977638) (lf 778329) (lf 778329)) (lf 8523817025)) (node (node (lf 10330573028832560988168) (lf 8264916047727113371672) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1126004372998013082) (lf 630578718649188360) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305037) (lf 130849266565180) (lf 15101305037) (lf 15101305037)) (lf 3424567)) (node (node (lf 1351717) (lf 1144027563506122780) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 7674512144379207122956) (lf 125907571875973) (lf 125907571875973)) (lf 7047258185) (lf 3195253)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 8264961087021922041886) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 6567806579146423091212) (lf 57729796874249) (lf 57729796874249)) (lf 16040943819)) (node (node (lf 9597722763) (lf 918841538850160698) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723173) (lf 7822320301741961707564) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750412305) (lf 114359947362364) (lf 53331750412305) (lf 53331750412305)) (lf 17114783975)) (node (node (lf 114909770817677) (lf 7527109330774125920272) (lf 114909770817677) (lf 114909770817677)) (node (lf 16443023509) (lf 9150593976835685220424) (lf 16443023509) (lf 16443023509)) (node (lf 8120901717) (lf 936842186350624810) (lf 8120901717) (lf 8120901717)) (lf 3260685)) (node (node (lf 837756402512576650) (lf 8265069170114444247064) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405495) (lf 6494001586253917896712) (lf 106115691405495) (lf 106115691405495)) (lf 1013431976714698912) (lf 3408201))) (node (node (node (lf 13221568645) (lf 1116982327987077144) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 9150593953745941037086) (lf 31338833158153) (lf 31338833158153)) (node (lf 5302231115) (lf 76973062160396) (lf 5302231115) (lf 5302231115)) (lf 140203773452495)) (node (node (lf 112711552835723) (lf 1144019869408149568) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819243175) (lf 9372062976718496792620) (lf 12819243175) (lf 12819243175)) (node (lf 114912858284177) (lf 8560054952304818077732) (lf 114912858284177) (lf 114912858284177)) (lf 136905574121688)) (node (node (lf 10182981046450943836164) (lf 9371954874934276915216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802505322675) (lf 9372063005305799114848) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711884953) (lf 936845484885508144) (lf 16711884953) (lf 16711884953)) (lf 3440925)) (node (node (lf 8191075032088930599054) (lf 1116985074618007580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819292319) (lf 801715504489578504) (lf 12819292319) (lf 12819292319)) (lf 1597603) (lf 3391829))) (node (node (node (lf 13356032135) (lf 878304192522305566) (lf 13356032135) (lf 13356032135)) (node (lf 1044931881915957412) (lf 8264979106917989695528) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827885064449117683724) (lf 8781695092272004923406) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 860209)) (node (node (lf 87420906365067) (lf 1117015863829921888) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071953479747289230) (lf 9150449853951027707962) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 64327135043605) (lf 1044925280483246116) (lf 64327135043605) (lf 64327135043605)) (lf 1999068)) (node (node (lf 12282159251) (lf 7084306412609045069848) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 127557509644348) (lf 66524279021593) (lf 66524279021593)) (node (lf 2056395) (lf 7248248888) (lf 2056395) (lf 2056395)) (lf 3260711)) (node (node (lf 1008894837821472912) (lf 1116994970222805020) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12953452704) (lf 8781587002582412951560) (lf 12953452704) (lf 12953452704)) (lf 16443547813) (lf 3473761))) (node (node (node (lf 92918464454789) (lf 954857689941966892) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538393350187) (lf 7822239236948668891180) (lf 33538393350187) (lf 33538393350187)) (node (lf 100949364644900102929432590) (lf 801734202898137130) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712114405)) (node (node (lf 44533509398541) (lf 6346391609265000529936) (lf 44533509398541) (lf 44533509398541)) (node (lf 106114751766673) (lf 8265060184905422045248) (lf 106114751766673) (lf 106114751766673)) (node (lf 680007) (lf 1044926379994841126) (lf 680007) (lf 680007)) (lf 991329)) (node (node (lf 119307817394313) (lf 9150404799263056248856) (lf 119307817394313) (lf 119307817394313)) (node (lf 33539064438813) (lf 720654014831771656) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810637) (lf 8781587035567761784900) (lf 1810637) (lf 1810637)) (lf 3244349)) (node (node (lf 10773348923200854310916) (lf 1117015860944044060) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 765699906978791436) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66527500509225) (lf 3342709))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 9371702681051725103134) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 6125057699778824273932) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108474212521)) (node (node (lf 110512261243017) (lf 1116999921515298860) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964965) (lf 7527109346167288709164) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 936842191719497770) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007269)) (node (node (lf 79724190736521) (lf 9150341744470226436112) (lf 79724190736521) (lf 79724190736521)) (node (lf 63225878470707) (lf 9150512907644345892928) (lf 63225878470707) (lf 63225878470707)) (node (lf 1777863) (lf 1071947978161750054) (lf 1777863) (lf 1777863)) (lf 3219847)) (node (node (lf 972865490711117960) (lf 9371783742546483036184) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1564735) (lf 7674512142180183867400) (lf 1564735) (lf 1564735)) (lf 1843423) (lf 3375425))) (node (node (node (lf 1409359877) (lf 954852740864573456) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 8264979101420431556638) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 792710503989641228) (lf 128107132035269) (lf 128107132035269)) (lf 7315693613)) (node (node (lf 13624500363) (lf 1144021520219095098) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 8265060173910305767468) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 1071964474192019524) (lf 6510223437) (lf 6510223437)) (lf 8121147509)) (node (node (lf 6493974569610265067656) (lf 7822284257551779889168) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16375906452) (lf 9150593979034708475980) (lf 16375906452) (lf 16375906452)) (node (lf 5973286937) (lf 855777394937020458) (lf 5973286937) (lf 5973286937)) (lf 3440913)) (node (node (lf 10478164998020038606860) (lf 9150593950447406153752) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115691372703) (lf 747672312182259720) (lf 106115691372703) (lf 106115691372703)) (lf 942183) (lf 3375437))) (node (node (node (lf 13221666949) (lf 107214866432028) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 7084324435803647606824) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893197963) (lf 7231979437793722482700) (lf 13893197963) (lf 13893197963)) (lf 7449976937)) (node (node (lf 918813498284261508) (lf 1008918479804039244) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468623) (lf 9150449851752004452406) (lf 16040468623) (lf 16040468623)) (node (lf 123709085524113) (lf 7010555471708161441828) (lf 123709085524113) (lf 123709085524113)) (lf 2056435)) (node (node (lf 954846693886673028) (lf 918817891967795224) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220062870) (lf 950356287794053132) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 679963) (lf 8781532981377116962864) (lf 679963) (lf 679963)) (lf 3440927)) (node (node (lf 88521357598865) (lf 900814488306286620) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581121) (lf 1044909887320424456) (lf 1581121) (lf 1581121)) (lf 7047258149) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 837761900606865448) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736881380184383522) (lf 9150485872852442087464) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 121510062301325) (lf 1071944682177413140) (lf 121510062301325) (lf 121510062301325)) (lf 16577896691)) (node (node (lf 13892722831) (lf 6346364587667236257808) (lf 13892722831) (lf 13892722831)) (node (lf 3288702993) (lf 8265096210403906191418) (lf 3288702993) (lf 3288702993)) (node (lf 134704738771141) (lf 1044925280752042020) (lf 134704738771141) (lf 134704738771141)) (lf 140204578889919)) (node (node (lf 1253401) (lf 6715389545532692463640) (lf 1253401) (lf 1253401)) (node (lf 67624193466427) (lf 5239505895649074839560) (lf 67624193466427) (lf 67624193466427)) (node (lf 6510321749) (lf 107759387836476) (lf 6510321749) (lf 6510321749)) (lf 3195179)) (node (node (lf 319523) (lf 1116998268757737500) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 639588116927201292) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 10847144904496058220550) (lf 7379472335485979164702) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 15503777927) (lf 738667308461096972) (lf 15503777927) (lf 15503777927)) (lf 1049465172316979368)) (node (node (lf 7379454317793767399558) (lf 927848737836482614) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538393350181) (lf 7379562415175108132908) (lf 33538393350181) (lf 33538393350181)) (node (lf 53331750412365) (lf 96767761154096) (lf 53331750412365) (lf 53331750412365)) (lf 8121147447)) (node (node (lf 114908697059465) (lf 7084324422609508073488) (lf 114908697059465) (lf 114908697059465)) (node (lf 12550856883) (lf 9371900858127027437632) (lf 12550856883) (lf 12550856883)) (node (lf 2023623) (lf 8560090984400371990570) (lf 2023623) (lf 2023623)) (lf 3350935)) (node (node (lf 2080595987) (lf 9371810764144247308312) (lf 2080595987) (lf 2080595987)) (node (lf 69823350956087) (lf 1071944681372106760) (lf 69823350956087) (lf 69823350956087)) (lf 1843297) (lf 3547567))) (node (node (node (lf 2483134469) (lf 1144021517400522768) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 9371810767442782191646) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 792710507479302156) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 8523735147)) (node (node (lf 15944059559941) (lf 927848738507571264) (lf 15944059559941) (lf 15944059559941)) (node (lf 96768634470540) (lf 9150512896649229615148) (lf 96768634470540) (lf 96768634470540)) (node (lf 53331750363153) (lf 747687702123823140) (lf 53331750363153) (lf 53331750363153)) (lf 66528306077753)) (node (node (lf 12013707411) (lf 9150485859658302554128) (lf 12013707411) (lf 12013707411)) (node (lf 34638441930791) (lf 9371900865823608832078) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711885013) (lf 8560090987698906873904) (lf 16711885013) (lf 16711885013)) (lf 3375385)) (node (node (lf 10551960982613777399830) (lf 819741997224149020) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 7674611221371986198536) (lf 140200686117023) (lf 140200686117023)) (lf 1925349) (lf 3539277))) (node (node (node (lf 4764803079) (lf 136350381572124) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 8264916056523206393896) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 738668411462385678) (lf 42336231399437) (lf 42336231399437)) (lf 909393)) (node (node (lf 918828891648401540) (lf 1008919579315667022) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819193999) (lf 9150539923744552026166) (lf 12819193999) (lf 12819193999)) (node (lf 1008921229322158224) (lf 8560090981101837107236) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16846315707)) (node (node (lf 3691192343) (lf 6346391613663047041048) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 116007872856076) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 855781789896474674) (lf 1810643) (lf 1810643)) (lf 3178789)) (node (node (lf 123705863954577) (lf 1008900880973791260) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362575921) (lf 1044909887320457224) (lf 4362575921) (lf 4362575921)) (lf 7852564549) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 837764099630121004) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550774955) (lf 9371954888128416448552) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 7674701299961603538964) (lf 990904631520952460) (lf 990904631520952460)) (lf 16846315699)) (node (node (lf 9346855575561) (lf 9150269686876188377104) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362477585) (lf 9371954898024021098554) (lf 4362477585) (lf 4362477585)) (node (lf 9003002018649834406036) (lf 765703203366191142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9408965512754617893054)) (node (node (lf 10330573011789929414664) (lf 7527046284777389129752) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855786745484361882) (lf 6272523563778688778248) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241820701) (lf 1071971067906097212) (lf 6241820701) (lf 6241820701)) (lf 3195187)) (node (node (lf 1368227) (lf 1008918473160097820) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 6272559594774731063308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577781927) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 9371720695450234617886) (lf 11342766215) (lf 11342766215)) (node (lf 57729259986953) (lf 747674507984289804) (lf 57729259986953) (lf 57729259986953)) (lf 7315742763)) (node (node (lf 2885787659) (lf 1144021519950659638) (lf 2885787659) (lf 2885787659)) (node (lf 59927477755949) (lf 8265006130714777223212) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465225) (lf 127554087092280) (lf 5436465225) (lf 5436465225)) (lf 16712130791)) (node (node (lf 97316510998665) (lf 7084369458605781860368) (lf 97316510998665) (lf 97316510998665)) (node (lf 12013838485) (lf 7822347338732888768584) (lf 12013838485) (lf 12013838485)) (node (lf 1777753) (lf 93465736577066) (lf 1777753) (lf 1777753)) (lf 3326217)) (node (node (lf 12550660251) (lf 8265060162915189489688) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705567) (lf 738665109706276872) (lf 69823216705567) (lf 69823216705567)) (lf 1013431976714764496) (lf 3293509))) (node (node (node (lf 4630814725) (lf 1008889885857439768) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241161) (lf 8265096195010743402526) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769480) (lf 801717706734059532) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8523735119)) (node (node (lf 42334217805837) (lf 1008913531800387648) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243179) (lf 9371900847131911159852) (lf 12819243179) (lf 12819243179)) (node (lf 123709085573325) (lf 765702100364902436) (lf 123709085573325) (lf 123709085573325)) (lf 136905708437720)) (node (node (lf 46731190542357) (lf 9150539902853831098384) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 9150593983432754987092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 96764271460400) (lf 15101272217) (lf 15101272217)) (lf 3522841)) (node (node (lf 88521357615247) (lf 864783491727163420) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819325087) (lf 7674638242969750470664) (lf 12819325087) (lf 12819325087)) (lf 1892547) (lf 3457359))) (node (node (node (lf 11208302727) (lf 774708756708950046) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 7379517376979811090472) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 7674701296663068655630) (lf 59928551661581) (lf 59928551661581)) (lf 893009)) (node (node (lf 43432789794823) (lf 1117009266760155220) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583335) (lf 9372062982216054931510) (lf 16040583335) (lf 16040583335)) (node (lf 1728707) (lf 855774093315112996) (lf 1728707) (lf 1728707)) (lf 16779215068)) (node (node (lf 10268893319) (lf 9371657641756916432920) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 122606553235492) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056415) (lf 855781792983531570) (lf 2056415) (lf 2056415)) (lf 3162407)) (node (node (lf 123708011454617) (lf 1144014369366392860) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953567392) (lf 7674728314962298044424) (lf 12953567392) (lf 12953567392)) (lf 15638241477) (lf 3375457))) (node (node (node (lf 110511187370119) (lf 878307491996762156) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633913990596238000266) (lf 7379517379178834346028) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465414) (lf 765703206855852070) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1675405039932047444)) (node (node (lf 44533509398543) (lf 837748699420655632) (lf 44533509398543) (lf 44533509398543)) (node (lf 11879653521) (lf 9150485886046581620800) (lf 11879653521) (lf 11879653521)) (node (lf 729159) (lf 801731996895559718) (lf 729159) (lf 729159)) (lf 1040481)) (node (node (lf 10330573028832560971784) (lf 9150359763266782461976) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126002723126591642) (lf 7010393326728413020168) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843421) (lf 1099009158747635772) (lf 1843421) (lf 1843421)) (lf 3277113)) (node (node (lf 10773348923201055662114) (lf 1008922871206674460) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 125908377247941) (lf 666609717912698892) (lf 125908377247941) (lf 125908377247941)) (lf 8121032777) (lf 3228021)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 9150404802561591132190) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485877828) (lf 765688906225369100) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943787)) (node (node (lf 10403029131) (lf 927848738104918074) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 8265042159511796252716) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436465169) (lf 127554087092284) (lf 5436465169) (lf 5436465169)) (lf 17114783927)) (node (node (lf 114910844559501) (lf 8264979093723850162192) (lf 114910844559501) (lf 114910844559501)) (node (lf 11946721428) (lf 9372062992111659581512) (lf 11946721428) (lf 11946721428)) (node (lf 5973385241) (lf 1044928579018129450) (lf 5973385241) (lf 5973385241)) (lf 3293453)) (node (node (lf 33537050976269) (lf 9150512885654113337368) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575611) (lf 747672308692598792) (lf 12953575611) (lf 12953575611)) (lf 1013431976446263456) (lf 3424585))) (node (node (node (lf 10000375941) (lf 1116999920173121560) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999397) (lf 9371954882630858309662) (lf 57728185999397) (lf 57728185999397)) (node (lf 99740291179273090748661770) (lf 855760899175579660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114718439)) (node (node (lf 112709673787525) (lf 1144021520621748288) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879637135) (lf 8264979114614571089974) (lf 11879637135) (lf 11879637135)) (node (lf 123709085573265) (lf 765702103854563364) (lf 123709085573265) (lf 123709085573265)) (lf 2056315)) (node (node (lf 10268876947) (lf 9372062961325334003728) (lf 10268876947) (lf 10268876947)) (node (lf 855784546461073558) (lf 950373879711924232) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778333) (lf 1044931877553012784) (lf 778333) (lf 778333)) (lf 3473693)) (node (node (lf 8191210140627843104918) (lf 1144006672784883740) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325175) (lf 7674647250169005228040) (lf 17114325175) (lf 17114325175)) (lf 8929278100447367282850) (lf 3424597))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560081976655523119240) (lf 7822284270745919422504) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947084) (lf 765699907515662356) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 663601)) (node (node (lf 113809185431691) (lf 1117015865977405536) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176328683662) (lf 9371810782835944980538) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 102762974726248130400632900) (lf 90167201726500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2089087)) (node (node (lf 10671546503) (lf 7379454317788934766616) (lf 10671546503) (lf 10671546503)) (node (lf 11511308769138242404392) (lf 127558314950716) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1663131) (lf 936856480001851448) (lf 1663131) (lf 1663131)) (lf 3309863)) (node (node (lf 1008911880453079192) (lf 1144016568389681180) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 565315) (lf 9002947931467330224136) (lf 565315) (lf 565315)) (lf 15369543845) (lf 3514795))) (node (node (node (lf 110512261111941) (lf 954870334929666092) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941055131661) (lf 8264961094718503436332) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405532717199) (lf 93469226237994) (lf 131405532717199) (lf 131405532717199)) (lf 16712114389)) (node (node (lf 44533509398537) (lf 9150296708473952649232) (lf 44533509398537) (lf 44533509398537)) (node (lf 106114751733905) (lf 9150503900445091135552) (lf 106114751733905) (lf 106114751733905)) (node (lf 974919) (lf 91266713321510) (lf 974919) (lf 974919)) (lf 991297)) (node (node (lf 720660063086346376) (lf 9371765728147973521432) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738221912093) (lf 6493893499862860808200) (lf 35738221912093) (lf 35738221912093)) (node (lf 794719) (lf 9002947964452679057476) (lf 794719) (lf 794719)) (lf 3277117)) (node (node (lf 11611218085) (lf 1144037459110920220) (lf 11611218085) (lf 11611218085)) (node (lf 8412670170696942895236) (lf 87970325921804) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108807751456828358694338600) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p22017 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc406874f0ba307dc2e68bda86370c6c2e8477f8fde1dfa6ebc6811bab1b1436b4dd3813609a23f5c5e30fd537462b984ee9b831a6429c86090d71361e0168b99056a0adc5d18bd5044e0b4a5ebc57b0dad000e3ab876500051fde0168b99050607943fb826517ba026c1638b8085470a8c3a747978faa1e5a2e8c5d117bd29262f085fe8ffb00b45cc829d17b5000e1b2826704ca169400182128ff30f7c26e83ee8c57026c31547f78c32361a315c02d17320a3c0f282690fee18641b2862b17b91df63a987ff0efa0e0a3fbc1e504f609923f6c22717891c3e5db823917890cae1958bc48d7b1c3c3fe46b58d6a142435e419b8336066401247eb83d21d5c3b2820f0f27000c13447838afa1b5a3b6cbdd05b62e0239bc61917b91c6e169805117aa1c6c107471f83ce0834107833500a22f541678b808e37178c1688bdc85a7079c197820d0416178c0288bdd05a62e021f8c3df0b9e13741f847118a5a13ba385cbb717b60a5c5e64709901a1db236ec7110e6d1b5636a85530db910061f184008c1f179c30747078bce1832382c7ef0ff118ae16b8bd4805b00b41c24439901a1d5a1c2cbdb0cb22eda184c7090eb5087e30b8266817716fc012821f0b7e0094350809782c60d1a022c80f0ecd00b604b8439012e02ec022802c817707a409e4045827a0d945e6402d808a2e1c0168097049a373c5eb830917be13742e78bc503da02ec0058093040e17645ec8bdb056a1abc5d7861704da1d943828384817701140168097049a373c5eb830917be2f140f680bb0082081c2ec8bd90d5e2e1c26e85cf006a0f7c33b87f90e161e541f88b8d0896046c06344578e0e0e0a05dc045005a025c1268dcf01762f32184c097049a01145c3802d178a07b42ee820700820c645bc8bbf179a067c096836306560f24184876d0e0a1dec1c08289027b0ad45d74097979a115c5ea813d17be025c1b18319177d025e5d1845717aa025c5d78bc507920cbc0f382bb05722f745c085e300a2084c3ad87090f060e6e371839a812f00b45e2845717aa0f245d1832f027a2f7c2ee81e7008a2e1c0f68365012e2de402082070446095418c8bd9177e1784096862a812f067c04b828907021c1e13282a30ef518ae184876f0e0e1d641064457979a04f45ef85dd1746079c0228b87005a2f140f68457056e2ebc1448b790082081c12a831917b22efc2f0812d065a0da4184876f0e0e1d641118dcb0c470b0c5c044579b82115c311813d17be2e8c0168bc506322efc196836914ea0ec4542413d808a2e1c01681ed179a18ac5ec82550bb2373c1038bd70082137409e8b788e330f8c02485df07f918ae3298bda88e30f8c02485df07fd115e15b8bae870b1fcc33b413d833e04f205dcb79170e067c05d8bd6854720343b2413d979a173c5e28dc10d5a19dc3fb87090efa0e141508bda81772f6c05d845705422722022cbdb008a00b45e281ed027a2de418b831d179a2efc5ef81eb0cc6172415182070b5e17645ec86af0cea1fcc38287570eda00145d1847106160d841b48baf014209da238c32b08730af45ea400583d608d419680048547198c0f58439178904f609e8baf008a00b45e28317063a2f345df8bdf054207ac33185c90546373c21cc223049a09545d18bd9065a1abc33a87f30e0a1d5c3b680058872001418642a397be2efc054802d178a07b45eb80bb08ae0a8c103824d04aa2e8c5ec832d0d5e29e45548699068a142c35c42a3805a2f142ec820317b2292411a8205856a2e8a09ec097051a1e4c5e640bb8afa11c2016c71b17ae177c5ed8bcd05522de41518baf040a025c30b82790f262e1c09e8bbf06322f7c2e48b87005a067c04b861704f22cfc38c862b01761fb43ea871e8e330f8c22583fd080214b4135c57b09dd04f6016819f07c6025c0f48369025a09ac3b287050e321cb405d813d0896136c20047938c2e07a418b831d178a2efc5ef83690b92198c13587650ed21c14384877b0fe61dc41c18675069e0c2a38dc2a916f20a8c5d7809717b6185c0f48bcd04f2172c22b871b177e0da413587eb0ec91c6e01883df062e0c645c38bdf033e137405d83f10e361ffc3c947eb8e0a1fac3154dcf83da01242ef82068c470f4c5c640a78c46029c13b4dcd8ae614ac2cc4dcb83d201441074dc98e46371e40a87429b8b175c3054dc38a0a1d1c40487c692b70d641a7835b12b537065e683cd178936fe02685e1041d36f652885fb154118563f887a08c2718542d686129b77161c29a859a9b73161c25b8441090536de05082a501891b4630e86448d9f1b4436785be9b6b364c0e28195004910e62f08210886710e428384328c3b187430d85629b6714ec0c14db18a7606126d7c8110f7936b62b784e1034636ae3df8da990121cf26d3c56b0346164439d88110fb1369621e845a8dcf162c28a86e70ac5368e2c48409088212d42414da18d9609bc1ba4d9f8812161c25d84829b3b1b343764d9b8b0e13042ba85969b331b2c36d4d97973a2ecc11a8bb89b2b05d41b8c743102a1cba0c3c74b0fbe20720bfc1870a1605fa1b7c3710ac20dba6c9c15b032607126c8c5d50c150de66c889db06f2273a6c8c37b06fe2a226c7c585031614fa6c6c197037d14fe1c68d8a89eb134c27a853f09c5362e0a881ae9b132f745ed864b176d361e0f4836504cd) (ReplayFast.packedGroup 6 0x16344b48a738eca29443808a469497163437b896985a6293a406ca4f0b36154c2aa86eb0a2606fa3fec58d077636320a1c14309dd1fde36386d68fdb1a6435b47eb85f20f523efc4230f7f14040b747bd80d205ba3c0c58d0f011e4e0c980248f1b148425785908f030e846c6421389aa084a3bec4d51ba11d363c7874c8ef715d426285988eeb20243ba47718fb61dbe40487328edb15dc6cc47698a0a1cbc40a87c48ecf162c1d781bf0ac21baa315c62b0e851d9634086d48eb713542bc84ee8eaf135427744eb87e613aa3a9c4d509d506960c6837b03491d2e0d2873785aa1cc2133c18b029a099c0d7409186e205c2047c08f0012024238fc6c50e3715dc36b470f8c7618fc2df470b8c86292a195c13709a60caa33ec6950cf3162c36286ea8cdb0c3c1b9462b902a1f5a311c58d074e05840df4195832a03740de44578a3e134c22b4619902a204a1dac0ef03450d261d981611b19087610e8348819f0ed406745f18b0e0e022f7c585071606440d743db85f20f6a2e8c4250b531ef42d2c8110f39168e40487be88af138c0b883c98f7a2044398439b8d9a1a542c583a30dd50e163de88110e890e0629a82d28657138c3df88090e7a069218dc5e70dd10c2e0698102861319e433e85be85b71e3429f82d98fbe1d2a16ac8110e750b4e2bb859a8547062c6c78267834a09963a188150e7108e60aa8d8c843f161c6e642138af614bc277420d8d2a081634181fd8a5e1ada0fcc5230b2107de01b81f8827b111c6cf410b8be217bc28a40cf8d9a032e34f86ea805f00bc1c2405d8e121d3a017c05d005e2f540018bbf005a2e640f285a501962e8c19a80cf17ba0aec1638baf17020dac02882130eb2203c3b387f71799033e0018bbf005e2f5406783631799033e0168b9903ca032c5d185a500062efc0178bd5066a18645d782b9170201441098759101e1dbc2d4830a81970ad41608737175d01760178bd500062efc02e832b005e2f540018bbf005a2e640f280cb17ba0aec16082c7175e2e8c5c0836b00a2026c13687690ffe1d6c3f6820a8197169c0178bd500062efc0168b9903ca178c5d182b5057e2ebc5c0836b013609b43b487ff0ee20c2a02ecbdb019601745ee40cb805e2f540018bbf005a2e640f282bb05820b1c5d78ba31702032c19a80510ed20c2410940cb83ca0dac143821e80bb19245ed405b82160312017c05b005a2e64387802f00b700b45cc81e500b62e8c15e82c905ae0b545db8baf17ba2e0413d85a30ed21ffc3a985a080b72f3402d8baf005a2e64141805b175e00b45cc85a105461d3c5c0880d05b617445ee405b80062efc0168b99056e0b445db8bdd0bc61c7c3ab880d0e9e032c2d04003805a2e640f28bc500062edc11c80cf00b61d3c406875700ba2e8c09e8bd503ee2ebc167871b170107de09e8bd500ba2e8c067805b0e9e20345e2802d1732000c5db82390ba20a8c3b6413d80ba2e8c067805b0e9e20343b28757178a00b45cc8003176e08e40f2832f05a608341058baf0b4a1e4a067c0030e15032e1478bcc80bb000c02e8baf059a362202ec003176e00b45cc827b00b61d3c40687651b120b645c0862b1799016e5e2802d1732000c5db82390b41000e09e8003056e2ebc02d802d17320af41618ba305462e0202dc003005f2f140168b99044e0af45d14003979a1ff400140158196002c0674003802a0c3c02d82f500b60f1c00a836100062f343be85a080070d840018bc503e600b45cc8227047e2e8c5ec85ed04420ad417c800900262ebc13287690eca1ffc40687530ef60f1c1b0802d173207945e68381018a2de4017819f03fa0c6c5c3405b97aa000c5e281f3005a2e6459f8b4103ee08145e683c914ea291c1a8832f06a608fc4b58ba315322f6429e85ed04420b0402e805b17ba145434a86e3153509965e2802d173207941138ba3057e2e0404d8264840b0c3c00a41f7802a2f540018bc503ee2e8c197830f178a0f2c53a41f78446188c5d7801506c200b45cc81e504a22f642e382c117ba186413387690ffe1d4c0fb401597aa000c5e2801504462f341e487fd0b421d3c406875705ea2a141b28456802b00545ea8003178a00b45cc81e50cda089c1028ba3175e0afc5c0809b179a0f243fe836512d209941a887670582203c5ee8781073519b65ea80030cda2ebc5e687fd06ca2912336c623027b1ff45e6401597aa2f343fe813d002a2ebc3118205978a00b45cc8227040900563fe8bc50792000c0168b9903ca2cfc5a08365148a089c11f8ba317b217b415f8b8101360994160876717ba203c3c0801506520e6a00aca4503e629cc1108353002a017402d8a8b062a14f43368514827b0bd45e687fd178a2f541e48003150a0d945d7813d0446188e2d0874f101a1d5c311413d978a000c3fe83c9005a2e645238a85044e0d9409e8ba28c47361c5e244579b0e2eba001cbc500062ebc0168b9903ca09e45ed85cd054a2de401781fd0e9e20343ab8d8680072f140168b9904f2115c5d1822700060a8c31145d18c321faa22bcbc5005a2e645e6827903ca0afc15e8b8117aa026c22b45a38c32374a2d0c02d173207942e8445787920d9422b42a380a207942d1820f0b4216940fb82a31ba5168e0f287570eb22034407874f0ece07dc2d18dd2800700b45cc822704f207945ea832f179a)) (q (ReplayFast.packedGroup 6 0x73c6cb89128e2315bc09b81a486b30e041ac853d0a6e1c0c6ef435984d637c413586c50b160e04385871106b21f7a388c3810e220dec13587030d8a162c38582eb1bbe0b4c0e58dcd07160f443c388150e86363c37f858b0f411c46386838105b71bfc545426b87021c3438582db1c2609ac29785350a721e3c6d4426b8e160e0416d8e13185a0e0416d870b0e1a384c70b837b0e061be44bc8abb05d609ac5ec83d084d725a43c3878b102a20243a187331bd22a0c6c78a17039e2454033881304d605b216dc3811bd60b6c29e85370e210b6e1c0870b1c2a0b6c1a586f917750b6e1c0870d1bd6385470b837b031a1c2c70c8abb05d62f7450b8585071637a41e882db1505386637c83809c2f1be45464e158702384e37c86ff157937d636486c70b7d09ae099826a9bd71c0c1c0479f90121e7a6d4ca9f15122acc4ba8bb580da0d5c409478f8f1e0d5c37d89788f1f1e3c37d8bb484d709ac55b4c2d86960d5c6f4896697b30e245ddcde915051e3e37d8a8c8e831e3c3a04a539542294c55a4bb592f22a8c55b8a5380da204e2b7813702da1cdc0d247df86961e865298a808e232f6455c43818e1637ac5da896b0fbe2a5c2c385770a6a165c24583811b36131c25d8a91002a243c1808a930ae202cc21e806705da04145b88725085a204461687a90ca6117a1c0c7df152e37ac2bb8dd70e162a3c2fd8bb512d601b46f587df152e14d42bb85870b2e1c345428a9b070215bc2b88a95152219fc26284b7121e0c040478a9305da18dc3698bbb0d9236a45dc43818b0e0e0429a8e130d82160c2fd896b00da149c2bb85870b2e122c0c6839506a21a440a787110e5e1ccc39a881510121fc43e688130e4e1e843728df5084610943288637039e13f4549890f0a9612dc082844f15211f7e5da896b1bd61c2c2bf856b0a4638542978539152a2a3c09b806d095a17ec0fc87db10121e7c39987de9c2b37ac37b8a9b1bcf1a546f34bb5976a37ac6f8c6951bdf14f46f34bb59bd614f4386870b15361bdc54b85870aee0e042cb8bdd03aa2834487830105da37c4547806b0bf637a45428a9b17ba28341cb858707020754487853d0aee165c245818d078a29d45da8dd902f61d0c1358815152a146c6f74e139bd229d2708c6810d6937ae54c86fd152e15dc6f58a9b1c1f1b1436c4a538d3e294a706c3eb0849382e54a81438a62050a065c58d0782032a270c4d309c1382605981a69c0f0ee43754e0586b20d5c4bb4e038ade380609b84569bff01ac082470d8e1a37f62bb8dfb8d961b626fcc79f10121c9a6fbc6f1153537d64b585870b36165c0ed848b098e12fc5478a9300da37ce20284229be3122c2c28d9b09762a44549863701a610f45ed8ded08f537be3cd87230846040c0828403080a03440598a931b722a426f6c7b10e4537ae3788a98868315c41a04de98d32379e34086b69bcb1a5435b4de387d6107a6c5c5851bb2362c54d838717a937862be857b15220fac54a470d8eca374c3868ddf8dfe2ae2386c7031ba5001e00387d50e19050e34481429bbb019c0ba4ddb922a02cc5554a79921602cc53c4dd98b0a0e646c540cf8b16033a6e9ca971ba31bf454c4dcd942a1bfc506472b8f1e1caa6d8c76f0e4d1ec640a87b09b53179c322466d8d9619b26cbc70b05d2365c2998d9b002a309c05986ff1551365e385808f1766019c035896c9b1315dc6c3c6cb02ef1a04369416d82ee13ec0b64cf5839e243a5eec577136b161c0e589b484d7135413544f7893a15ac2bf843d17b61c8c39488150fe21ec43ee847909ee1642275c4d509d52f6e059849302012f6637a8aba97af1bcc54d4bd58b161a54375471182e205d4099813700da2a5454784d50af61a24388426b8cfe09aa5e6c0e303c529ce28f8a72828713542bd8142970f05542c681c7037a06140c080dd170d2ede67a82491b2d2ebe09b8a9504271a041094ba38afa1b625c3c13f00e5294e1df86ea948b13540a1470b8e162e1c52983a914892e663998da903452cfe33886d6828305140a0802494a316340b081970389293e2fb8422868302cc0d1433f867e144c1a04a4d8ade04dc0a6845694971a7c33c43738aa615541b944ef89aa1a2427743498b1a0d22523c5871369290e0418db080f736bc402407380f601cc01243a98b161b1434f83a90dd5280e26983eb09bd1dce40a8772936b14dc2cd49598c762032481c4050f8b20543e28504901b1a6c34e85be8f6f1fc43db470b948626d44068a451496280c5238903167e293c0eb89590eca29441aa8529167e293c2c38151031616145c38a530d8a29340b8872f102a1d0c6c581ad070e034c38586ec970f1d943788a50970301a40ba4a478eca29440ec8a46949b04dc5268b418d122f5a525c76514a20744523c6fd149d291652387650dfe2942406c9b514861d94528880d140616140c581511496145c59f8a4f0a6e14ac4ac8a4d06aa04dc2b7817108ae1cbc33888150e8615dc6c58d9907262912539c13702e1292e59f8a4f12d3161c169480d936a1d94528880d0a12142c28b8969149e14dc2958959149a15bc09b8a4b0ece1bc45294a4b948625640a7876514a20d540b8873110221cec52381a5148a1ff437a8a5292d3142c284876514a229cc379876714a520362c68a4b14a625a41d7880d167f1d9437e8a5092d3) (q (ReplayFast.packedGroup 6 0x107a05fc96b0cca2a5c29180be8ccb1fa4031412b8ea6044602383fc817f2714031896b0fc601841c08665151e02fc088812b0806101454984830aa2157433f86d282571fd46ce40bf8702018c03089c50fc625ac6ce87d90f52199454780bf0b1e077c54887ff080610542028a9301ca120c095843b0152116a3ffc38100c627143f1896b1b3a199454787f58fb61e7c29786830d6a17cc20f83e90af61d4a332c52f0c1210dc287867f0d7102fe4e280630fc601841c0896b017e2a3c29386648fc714bc2b586928ccb018c29786650d271f8c54b466580c20e0403180bf151e163c0ef85ab12d636743ed879f0af214bc198c6830ea60fa420f85f3066117d60718a508b57100c2028a9301ca110424143318cfe1ad205fc3f30c6102b629781330d061d5a031c9c512d62a5428f856f026e018c0568121024a02fc54885ab0b222a5c0e784c7141a2a3c0a683eb02de063e1e484e0817f02b4092812100c627144b58a95026e15bc28f8381098a130c25c8a97151e2a4c6ce84050fb61e7c3b7842302de17cc0a78261042a29d2056c063138a25ac54a81370ade147c1c080ad15221a4c0428a8f07d613843e087c30c2a1b743df8420815b0cc403189c512d62a5409b856f0a3e0e046ce87d90fb636bc3cf876f09c605bc3388501029e29d46e08a8f00cb37342114063938a25ac54a81370ade147c26986a510ea21c403080bf15221a4c09285ab0b222a5c0e784c7097e28345478a930b0a062c0a6806300ca0fac202843d0f1a138405687bb0f821f0c6e387b10f921f1430a86dd08ee199420f8a730bea063a2d5ca9112d62a5409b856f0a3e0e043ec8daf09c2138c2d583eb0ce22a3c3f8c5390c1210d43f7c50f0d711a4e4e2896b026e15bc28f83810d2613843dd87c31b5e371c3a087d90b222a5c0e78a0d0316053431ac1ad0346034405486348d270fa41f58631151d02fe4e2896b152a02fc2628a97026e15bc28f8d9d0fb236bc271867117b215f46ea40bf817e0cc654b8535021315d42c440bf80c227144b58a95026e15bc28f84d3070215fc2c78d9d03be1f5c3ec87db1b5e1dbc27083e90c622a3c20a8693015202fc08483ed031a2a145288a75029e29cc3e283310d222a6c1dd8d93028e31ba349c38100c2163c0ef80e30c6b0bdc09546318c1210ca2d5c3810b56098c30485d707f116ae10182010801063e31a86370c6216ac34987cd0662001c0c787428fd314bc3f14381870227123f2c35119e91f8e2b985888fab16046d442678b0a099a195c56f06551f4e2c68db48f1b134c6d643ed8afe369a186c57f0f1907de2e981f684d308dc6df41b18b0a06c2105c1e7041507ae0f5830c841f079c10741e983d209a2136c1e904d90f7e1ef83ec87df0f7c1f744e589a6139223cc58108f1138e26984e289bf134c26f41b58b0a06d20d6c585035906ce2c281b28dcb160c372447d8b0211f223bc58108ed11ee2c0847a83f707940fd44078ffe101a3e8c80f0fe91e4640787908ea3203c3a847ad8fe21eb2394c7f10e511d8e3f887628f3320243cc47cf9012201a3e3c8110f8d1ea640887a88f9320543e447858f0a1fa2390c7d50e411c563ea87148d271fbc34947778fde1dda349c8010d2516ae3f185aa8f9b1f942d5454b8fa6152a3e5c7d10a951f263e6854a8f8f1f3c2a545058f9214123d2c7cb0a091e663e38504887f1e9421f44078f32101a703c5e10423079c1084e0582a206be2c281ae9b3b148c2c8c57f0b2113ae296857909d514fe2c2853e8637162c18d477b8b0e1dea169c58b05a50fc601a83f08b3b162c6ce43f987c60fe21ffc3e307fd04c626c8130840f07b4103422183de08822cdc5870b3916662c3859a8b2f161c2cc45898b0e165a279c4d509e513b626a84ec89e31354278444987ce11221fdc3e307f50ff61f183fc89071624241459f8b0e167a13bc1f104ed12162c484848903162424044878b12121a244c58909111bbe2c586ee8dd3162c37446ed8b161bb25dfc003177d0c560f98314838716340e141bd8b1a06f26c6c58d1b1906fe2c681be838316340e046eb8b161baa409c533102529461d98a50814f07c40534d9b8a66366a6c9c58d1b2537ae04786131771377e0738db89b9b17cc35a4dbd82c20ef40e2c58d0389102e20585149b5306b42a484789b2f102425e843699eb053c0fcc5230afe05d43b881f8985b11042364bd98dee2a6a5eac14f06710c6e34e831a97771b1406541958b1a0652529c351029e115a409c5870aea13042cc47fd8f3a1cc40b78501029a108c50684b119e91f7e33886b48b4b16943d447a182b2060a3c5c58b0d9a381a3c4c5a9083d01ee03d86b28e7705543fe47338e9605b2386c44106b315d425b846885b7072c1a442398b0e072c11c426b8e161c341c083591bd60b6c135852f0a6a14e46d4426b84d61b1416d87330e160e0416d826b06b230b43628bd5070e1c346f582eb0f160dec1e8878910221cec34a89750e222acc3c7c67f0d6d1e2e54487338aee05da16dcdeb06b20e04386870b1c0a0b6c399878b0dfe2ae4299852b14a51e2e37f89768e670e0438582eb1bd60d64135858b0dfe25dc55c857705a6165c39981db098e04840928613154236f40368bb88e6737ac55c81cf06021cca3a1c585029a06ba399cdeb15721c2c1c083591c0a) (ReplayFast.packedGroup 6 0x2a4c04285390c12365a087c137152a15e4056409787d6138422c80658f5a1f02018c56d02b5000e0018065012e131454884c7151e12fc549896b0a4e043c54c85f7006210144e28571028a056e1f5878909c100c60998577006227120a2ca95025714ac4b44127883e169422c410f80ca000c2f8407d880a293a032ca970dfa019203ac15b004901964b58a970a46025c001838110e621dc54c812b028a1f6c3b7806500c201d403e810f02de05240a68a0d032a1e4c0de4065952e04ac0328a95153225ac2918097028a1f6c3cf83810662049c33f857b100d05a62af8488824f19fc3fa4065953227142b5896b0a46025c0a287db0f3e1f646d7838109c6138433883e90fe22a3c1f58a9109722a4c202806512d62a640a287d91b5e148c4e2856b09c20e04271867107d21fc4547800310e621dc20d812702d214b464b412787022a644b58523012e05143ed876f0fb236bc4e2856b09c619c427083e90fe22a3c1f58a9109722a4c20285cf09a61f5c3d88dc70afe000c0b887c5024e1984506814b15361a44277414b878619f2093c18b024e02a41f641459b3a15942b381451529049e3ea80d105ee049a0a2c67f0dee1fa4369412b953225ac0998baf1389025e04b85770006166c04b41299b5e1e6420a84e0812f16841b38a9512d62a5c291814b00060e04631812b15320d5453a89c50d261f5c3ed8dc70ede025c506814d025201840b74097828a21cc43b8096825716840018c6306ce2a544b58a970a460e044398877138a1a4c3ed876f02562e340b78075029205345068195028104ae4b58a970006052c1b38a950b42271434987db0f3e1f5c6e385230afe0e040308169025228342bd852f0d0604ac5478b530ea60fa42d587c5083e1a2c318c5f30d7116ae54786830a5e105c2d588011951168654b86fd0b410c4618881308b4304cc1b38a9504262a621b3ca9712d6148c1b385a10296159c2c887d91b5e04822d0ca97153216841b3856712d6148c0018381171a164404287d90fb62a3c6d7879f0ede138c0b786710a0201922d0ca9906ce2a5c2b3896b0a46000c1c0887310ee01842c887d91b5e138c270867107d218c4547841b195214b630086051bc213ce6fa86d689df0e04111867506be1af43bc412983160fb40d680a901a204a2223c44109010e0e2bb859a86cf25ac09b89c483f3152423c414b80063252031c5a90841000e00189c512d6018c54c85290702052c1aa8a75102a164c0e784c5098e12fc2ca8a0d15222a3c549818b0bee101431a87430e8e1e7c20f83e907d62a540c7c6890ea5052e00189c512d6018c54c8529102a164c0e784c5098e12fc2ca8a0d15222a3c549818b029a10f4202805d152a02540b8872f1b8e1ec40d78477070e18b431b8a9b01731b143764095826613ba02ec571026e29cc1f5818e805b001c3e64003938a25ac0318a990a520e044388003039e15dc506818b029a00b41aa8a750c6a1d0c3a3876f02de04cc018c137152a14ac277402d8006271443880631532203c0e78a0d031625ac0a6852902ea1cbc6e381af035a1cc46d782d50ede16142bb80ed0702134c2b7813709c21ccc1e081a307d200c408a8085012a2a3c1f58a91017211ac38e843b0efe1f2c1b38382800721c44e2896b00c62a642948381152e15ac34987d90fb636bc3cf876f03f20d54223816f0a02052c02e8a950d12000c0428a8f0d62108a001c003005a0c8202ec22309c619cc3578423151e02145df85a100ba07aa223c96b00c62a6454b81f906aa29d44e286930fb61e7c0ef88710a520e044398877026604dc54a857b0d121d5c27985070a5a0fa45478421084a10142d586af15261c645ef80e509060c9403a807d088e0c4401241f992d6271434987db0ede1e7c2b5887100c62a64294838103f205b42808133026e2a54344857b09e62f141f4808508422a3a438c9c500c62a6440a81cf141a203c354c96b029a062c2c280610a520e04269856f026e0f04539835514ea21c454786350e861d143a68daf09c2138c20a86a90f4918d61c3863514962a6a438c5770fc714cc2c44635870e0e5c3f18a848783062c39787311b8e0b5431a4097812e2f5a06ec5d707f9025e0b083c10d3e025c3e980dd0281191e3238476902b018c6e94811879205ba407c4f115291fbe10a8346812f086404b44f18ae614ac2c444378bee1092090c6ad09c5043636286e8817f10f423b40638702018c086880f021a049409080bf00c627144b585230d261f6c3cf876f086e14bc1c08133015a15e434184f107d21fd45478719084a17cc13146938ad63672086c0630a5e043434947e3842a1996187833e821b271403187e3017e25ac2918d9d0fb61e7c3b7810d086f19940b7410d92d6271403187e31b3a1f6c3cf8523017e14bc1c08133015a15442bc868309e20fa40958a8f0e3210841928403080a000c549810d090504ae04286090fde10da05fc063070202fc095880f952e15cc26284c7101319fc403c52f0d6a20063a987570c0a04423ffcd8b1bb21fa63628a9a8257018c3f4852f070219fc3fa86b50c0a084c2bd812a8feb182435a4665870225ac280814f14ea1a0c2bd8dc10cca2a3a3f4c9c500c602fc4b585230ad636743ed879f066314bc2bc84c309722a3c54984050661199629786990d061d4c35c83e90be6)))) (q (q (ReplayFast.packedGroup 6 0x34c0d6475783221d5a291c14f029a242c0e68a0884d709ac4b98523156509ae28f851912e9021e03387e480071fd4001853712d21fd400181d5121e27143f48a910166072c5068537095615dc0438a8f04d62a6437885250bee2a6c70586c50ae2062c1f5878d02661ecc3a2879d083e10942808061035e060c1c385130dd51ece6d78b3f09bd09ae04387f50aee1fa44e2826b1012021c54787f50aee1fa400181d5138a09ac4878a91016600540e58a0d0a6e2a541f58e111b0e1a046f48605150a379453a83f907260f14623408780061fd429b85770b121fa40ea89c504d6243c54884ab016615c40e58a0d031612ec0438a93087a034c3f781490a0236cc23c813309d61eca3f7c4ab087a034c0d687450e921ea43db845f0c9211ea3f4c0030fea27140e58a0d031616140ea890f0a6e15d46cd8589151e122c25b8a93080a034c3f48a990a4a1bc454d86c510ee1a2c34f8b5314e91fa600187f5138a09ac0e58a0d03aa243c29b85750b1212dc54980d31b362a3c202848b03161fa423e87b90e9a1ffc0d881ad14ea0e1c0a486990fdd2d4e0a88163035a1e643a485450f6e11e243bc6e90dd618b41c3887708f92a5e0c58dd8949f062c0d7426581a609924b5c4df00ca118243bc7b90e9a06c243ac7391b8e1ec4399c7330359192e5ed864b08bd04a6269858502a237643a281290e8d21ce04e80c490e31b3437748158bd63642408c4090901203e21e87c88303144c0c048078086176c1ff480181a606c205fc405017d1fd654b87f51ba11ff631585908feb2a5c37b8a9b1be2000a3f8c08102fd1fa6316863715361f7e36286950dd11f5635f86d28f9b18142df47cb8bbe10023dfc0871b651e4e25485908f1f144c0c247798ef2138a3c4c4e10ef336bc3ec85908e67140423c463f8726064470243ed8a9206b2056c4090999025631f863b0611000e05680950006243c1f684b109562a3c4098a9087db02b404a85770e66025405685f1153215dc3bc896b0006243c4e28a95026e1e2454780690bee1744548859b096e2a4c20284230f3a1e8c6d786dd07d91e2604a80ad0aee0fda275c2d503450e062ba8dba82831dc434940ad952e37441c08a950af625ac4e28003121e2a5c25986930fb61f64291867f0a5e02b43a983e90f122a442758a8f00d205023c4c0b308fd1dfe362869f077e1baa339c14f06aa29ca1c0ca971ba225ac54b8523138a04dc2b58003121e12cc34987d91b5e13841f484e30ce21f6c3b7879f0ce625ac1c087f11b82018453a814f02dd19ce547806907fa17cc3394779812a25ac2918529152e17c454c45d187d615b42e884e082831e7c3b781408eaf0e5c3a147338a56166238ec14d01a605bc35ec76f02c51aee28981be8a0b1014069850502c51aa640884e28a0b1e7c21143fd884a108c26e87be87ef14cc2cc41458aba11ba087c03d01150256282848b0006243c4b581450b2616540878a9107fa2a6429483f7152a27142b880b3012a1aa439f82d50f5a1aec54984bb151e01a42fb87fc8d7736941f4818e87ef25ac1fe8a990a52043c5488505028a164c001890f0ada271405981370d521cf42d184e30ce214140a283fd1532164c1fb46b98f5a1cfa210c6c507861baa1fec10f0a0a05142ca85930702108454a82130cfe1d4c02386b50c1218141fe44218006243c0878a91028a271405985710a0a164c4b58137084219cc39e86a98346063436c86cb150919ce4b5851f0b461f7c2714421828a27144b581370a3e000c487810f152202cc282848b070217cc3048a8f00d20fac23f87fc821f14140a285930916000c487896b098212dc5478a9300d2149c202810f153217dc211879d0f4636bc36e89c507da2a5434483f78da61b146fb43ed826e15bc090c12102d9043e28281450b2a164c4398877021e2a5433f875307ee1b4c6fa86970f1d043e4b58145138a043c28284c1151e12dc54984050b02149c001890f00d2134c1f6868b0d3229d40a7842087db05144e2856f12d6043c28284c1151e000c48780690b2a0fb2330c3bb0c6b1b3437543ed8a4e1adc35d86710be60fb427145ab8dd61ba41c3862d036611ec2d4c7b70e9116866fa85628aff17cc211452d88d2010c1ff450592d605142bb84ef1532000c4e281db0de213c454d8a950d8a15bc09b80cb14ea053c1aa8b3f08ad11fe2b882d50f52068c2a4845a88b300fc062427384e60dd2224c5050c2a108a210c76902dd0fb66d787fc8783065c0e24311807211aa10cc4250b52137a0aec15d0621058e3a387b50fa9051600181e2828314bc109867f02661d4c0b783e90a02108209ec61d08fe1122070c14f06aa05d206fc40508f1000e001848b028a0e0c22c8a91028a27142b8896b039e28340a6800309160e044398877094612445478a930a6602142048d970c122a6429480df0aee0fb454a8095078205c41aa8a750d121d5c0a081630432038402f40df81be04f222cc1450006122c2ba859b028a15d4001848b08b22a4c220852d022a11b2296c003091605142ba84ef15320fb440744ef8a6a162222cc1450006125c6cd8a8e87db25ac2948145039e28340a689c50006122c1c0856f0d5204dc1e0816e86cf05340c581ac828b05146e943318fae371c0d64145952e000c0a2838084cb068c0adc26503590516256849b151e) (ReplayFast.packedGroup 6 0xdd62a9855506e923f62af81c491e737d436c4141828229ca473c6eb10ff2564376487d8aba11a242dc197038121662aa8da090af0e840e044558a3215ac3a28dc705aa36bc3eb81a309c211542c845e58a3215bc25485e490ab00e406346478de226a2137c6f1127909ae137836e82bf053c135407582be01d204bc4a3087a191c04b46b58aea1ad240ec0b317d9024609b851f03160242401c4bf0b351fbe28e852513211fb6378894c8fcb1a3c34689d68ecf0eac07181c28d771aec2cc85090a161d9a35dc5550aa60ebc35d83af0dd51dce0a7858112051dc63cf86ab083d167e29984c70b3d11262c08405089101ee28e807b09c51c762b7814f1c011ade0c587428d6b13142cd46a78a5201a40704697952a06d2319c56d07d625aa048c15101223812304c4050c1118ae28585988c3309ec149828f1a41105e14182871a81104e3788aee82e7134c20987bb0f8636bc3e286dd100a05cc20b86b289eb0534048874289cb1bc44bf44158de22692209c4d309ea139420a81730e5e1b743e2880b0825105620a841b0f8a200c359460980d21c722a5c151029e2552291c5eb0bd21452279c14d012111d61f08df488af1ea422f444f8ada117c03284e2880f1bc456a43e18baa1b521dac3eb09c10c1e346868f15a909ae0a68a1e84cb0b540d3415b829a1d5c3a386ad0ede29ca094c62b1285013e1ae806702d900b6479800304d600b44b9804f14fa0ea455b86f105b22ad2027c57703a228440a681d9122221f443f804f153a149c034862f156e2a5c3788747156a1dbc0ba83510d021c2c54286b4809f062c2998d9b0b122a9425d857101661fbc556402d800609ac0e881d911e600b40ad86f1009e0b644bb404f809e0b6450a404f8a3e04dc2bb856f029a0c1c05586711b3204a454582650eae2a840278746860f244c16cc5351bd1056e01683a90aee15bc26981d103b225e448a8a17026e147c0558585031605343048671157a1b5c35f86ad0d4e29cc39787311b8e1f243e282d5035a100c23a81a301a22ac46dc8dda825314d43f640ab829a062c28f81370ade1aa427187bb0f86371c3a083b50359013e3b787bc805b15bc26981d103b215dc016896711ce253c0a885850c5e25e43488a970e8a1d1c6d7804f0de225b44bb851b09de1e642028971096e25bc1f5805309bd026628d8096809f062c2998d9b0b1225bc25d80b30fde25c2016c5770ade07440ec81370a3e0c1c378804f141223f450a814f0a6a00b43548a5300d21c2c0558a0e805b361c505885910aa216c42b851f0ce200b41a886b70d6a1c2c34b860509e5013e28f81370aee15bc0c5814d009e242c0ad8a8114ee14d40348523173205ba027c14d0316160c28f81370ade134c34883991bb21d143a382d90e9a0b546d7876f0f3220740d184e309c205bc1f086710252013c36b86bf0a961b9404c844f080d0c1e0e883070c5e285a183c51f026e15dc2b781d9029a1864352830708ae2a0c0ad86c514ee01a459f86a888af053409b856f06aa19cc22b872f0ce2371c6cc863f1baa2a32183c1370ade0c1c48a84570d8a2cfa317c5771c1d056e0a6818b0a66162429184bb0346056c53d4619829a147c09b85770ade18643048a8104ca2a8403486a902de19c43978d991b8e18fc5454265831614cc6cd8589155212ec0598265155d056e069815a8c1305340c5851f026e15dc2b781d90a6a13bc31786091bb62aac0d1878d07d61ce45518dc709761f940d6462f8cfa1b541c38671035e0e1427146198aee076470789148a4729e42ba8d9b0b1229dc24584b700d2148c53d46098aea366c2c48aa3091612dc0348ab10a47101438e426b84d62acc3b28a8e84d7000c3b2826b075210fe548890f1571101e31b86330c5e101c21f433980820312135c76504d623cc19c89750dfa25da19cc0030672073429183070c1204dc2b784b30bcb250c3ec8daf00a6138a291c1370ade148c53f814f00a6115a291c6fd1502244c0a784b30ee10ce600181dd01da148c2f283390c1329fc1aa8ab8867304dc2b786fd142a2a040c583510e160bfc1ea8387035e1d146e38daf0fae138c33883388bcb04dc2b7817108ae1cbc3b786711b8e1f6c19c8a130b9f062c3a183870fd50ce62c886fd1522129c362878315510c1e485835512250c1617c80af874a0f52055c6091c21014e33886d4805b0e54360818d0d22160c0a781370ade134c0b8872f0e621dcc30c87c505aa36bc19b83390dca068c2708305060e014c2f2862f015e02ac2e7802c95370bfc1ea4a998afa2a9a54ac5a908f92a4e34386d48ee305c43b88942939b1dbc0b7420980c2082413049cb86ba37724e4c3e70ac5104e20986b2938f01ac08149c5873e0f524a1c5670b2123ce00189c51286273447989d10aee383c4d6c6f113a523ce2bb81d1135a076447985351c1e274c4e38de91381271e2bb84ef0916147c34883991b0e270c3ab86c10e8e0b643cf881d0dca193431b89cb097612dc4e389c900d238324e2c9c5139d2a1636b86050c0237d24e2c003150a2712548c6fd0dee2af2547c6fd15692a1637b89d3075a19f253ac2c107a9283628981c4938b1bf44e8490f8de22aea336c1970cd9202610a825c8c07180c30385be8fff371c3ab47f585ea0f523f4c2b506dd0fb606983ed08f51f960698ab08f67)) (q (ReplayFast.packedGroup 6 0x8c00f84a7119215f45294a5787c60bec5a086c511c5285e0c6832a942314f426b83e50d32283e0ac851493b30ebc00b4129825206ba1cdc68107c60bec008802307520e6c6f88315028e0c8a4e1c53d1bc927062df88790eca237a43cc6ff0dfa1bc447088b7012f0eb400b4031880a15c429383eb026e138401887bb0f62025a276c57309d913a627483fe8f9b18043e6432b8a3e0caa30dc5e70c3616fa134c53705a5085e43c8b4d168a0a745a841e783ce09a202fc21700bd26e62ec894f8082081a4a1c1910e8522062ec825710f700ec103487990f20a7c14d8b628e2b1c543aa487996aa0a845ab486f8cf616fa110c2c90559015e02b822090d71e7c6f9415d827e0572434c6f31375219e0c386e49087148457948218cc619d2385c9bb0df626fa34dc04d0bc5084602682108cff01442f1c5e3041d18ce04e80ea8b67062c2b581a28b4314644a1454d8aae153436c43758f0a1d8217fc53703aa1dea17dc52f0af619fc3a9425f8afa168211dc4290bae00f41ff41a989c636ac1a040cd8a3618ca00ecc29198a0a7c6a040178cf21a6c33e801d11121b1436c857d0aee005c37683a90fea0f5417980110046007c2d880cd040e0aec1ba8315129e06a4443422586a2380a0d4c6fd1105007636285b3001e007436c857b0afa100200ec1f103da07bc2d980170cf21a7428785090cfa06a400e82fd05560f640ec8115023a10c4305825f044a08ec434401d803a2a6c33e8885002e19e434e896f0e1617e4112401d83e207cc0f680170d8a253c36c800f003a15f406641a98cf21a7433e81a90fea25ba0d4c1f103e60dbc0f6801705fe0bec0d48ccf1aa23554687828306ca21ba17dc1f103da0bec15641a983e207b4007801d03e6005c33e88670192253c410888510f6210c05981a890cf07c40f681f3002e19f419a894f110a17dc43c8d9b0dfa220219ac00f003a031217fc1f103da003c00e81f3002e0bfc13c80c5129d0bfe00b82250cba005c11281f103e60dbc0f68867066a330c66582ff05e621ba433c1f103e60dbc00b88670e1621ac4dc82f31a5921ae33e886b03e6005c3588d4e937307c40f9836505e6342219ac22503de07cc1158334844b07c40f9836f03da07bc6678cf91aa23554687828306ca21bc433822505e634ba4b5c5db0da925662fc89b8848317dc4dc423b848208ec1188247172109064ac824104562e724acc95917292226549887e825f0c9c097831490ff19e4362887e850b0a144448c21050e3042444c28d12d50a166218cdf050a3482422c84505120a6c65f4845984a0a0c6094335847e33da17fcccd06ca32d200bc6c514120c0c33e86d90aee0dcc00b8a7914121b141ea86d90cf21bb417f86d506060dcc34389d905820cd200bca090d8a1b642be83a90cfa19e437682ff0daa15dc18183730d0e211400a89d914ae222447b833506d60d8c00b8d21053e0f541268cb89113282436286d90afa0ea433e86790dda0bfc36a857706060dcc3438845002a276453a8c19182a0a2c60b484593b22a6c00b833514f221143148ae30dfa2b92422ccef1a0a0a241458283183232c402089c0866b283c676836319d5005e34e82210c76005a17fc6c514120c0c33c86ed0cfa0ea417f86d90daa15f41b9868713b218ec19a869d11120dac1b18d21108a2a6c30686531351270654d8206908b0d8c1b58015138630840f689c11232211440648899112222c40649c3802a0dac1b18c211a4232e414f89c09223244456042ff93860bfc1ea82f9142d0bfe33c86c50dda282418186d906e61b5434389d90afa1a7433e8a57002a0bfc54d896f040e29ea17fca570cf21a7433e804114220bfc4b78a7b9a4a338c1418d6094ef007c00880cc93b307c430f89d904ed285e50486c50db215f400a830306e615dc376867d0752285c1ea82bb14ee308c1b48a7995161bf45444a77857629da50bca090afa00541d48a789387282418186c50dda0ea41ea86d90afa0dcc15d8a17002a295c4e18a79987e27041968d589387194c4e14a7793820cb448683691a29270e00a8d2718960da4486c90d138602cc5434a5794ae29dc6938289189529de14582a11845295e6b18d19051a30fa50bc6c50dda28241ea82bb0daa1a1c33c850f0a1219f41d482ff14f2285c52b8ce519ae0a2c65d4a578be6373c1038041007629dc21a832d046a29642fb8a5694f31c2c11a8237045629e4103803b178529e63298ce494ef34546ac82891875294e0ce856290d321ac37e8868802f005c00c880c942f285c68c8285187e046c64c4a1785360a0c611811b190528465088a1719ca0a5c66b4a17851e0a4c6b14a11998e351414e8d38941f0da41b58d0094170bec1ea4a0985e60f524ecc01f10191de628c8778938329e44e049a993520dac1b18d1e935335841b48d2492ff07240df41298a3204a24b9c0b3020925c625b8588923b075c4b448f791ee02dc058891c92df0f84306496d826e179247bc8f7016a276248cc0b7016224624b5c29f19710996132874492cf15ec34286d292b308dc656494f929e25641438285186d2566668828d1819253e6888cb5053e3072488c6fd157d06a661886b1186906860d085430351243e2f486a288af115c3ec490b8e921edc3a3858501a610143cc854508f113ae3a280b30ae213aa481c52902e1) (q (ReplayFast.packedGroup 6 0x7545234b818a4e2e02335c0d305d219aa5b1c1d7148d29be3d88dc703162d8a072c4bf01c914be29786f90e062cf2297c52f1621291651e86f1147d28360f681ef04b51c5638a81e492b3074c53d47ff8eb629b437b8a708eb71bf43788a6e8b4f10e438482110b4e07aa0f3c5c503ce18861ef85318f221d6200ec01d0eb502960528a0c89f713ec2808422852714c4522415b8a3e15bc0ad87ff16a10a463108276851f0e9c1eb401d852600741478291188500761498c2f05360072149c29d053e0a4c614475b92b21d6c60582a100391d6e14b875a92b33324609829519bd1cce3d88dc70e65192e6f68bda8abf15ec6ea41bd92b2266a072c0e50abe073c2a88555090614440de447b887a124c06985710166062c0d6847b0e8a1d243d487290c95121620d83de832703b424284b115e901ce5c3819300e52afe09b84f4938f04dc13343ed8dee2c3a174c7b11b8e0fb203cc2e9138d017e03c805e8abf073c2af44df8a32137a1dac51b076905ce293817287fb149c1fe41a98ade06a2485c4991215086628d821880bb147c02e46a98a3e1aa2018c4910061023e5c6808f005d299e27f86e493931c0c49549258e061bdc49647cd8e062c1a23dc0d3157e11ea3adc2991821098e3e682628db70f9c1f1846e81f32fa407c8c528b7f241c0348a668acf190c073452f8dee2c521a8c6f7135506ce03381b2810f12cc04341f98a5e1d6a0d9c35102e906c63d88dc701a606cc0d8850103f110de1f5843689731b6c33d85bf0d0e1b6a256c4d71391121625684b3124901de03b8db281cf039c25c84410909137e2b384de972b1e443f343ed81a60fb4280847c902301a401744b5888212d44084b918772239a5c6c3a50fe91e4e2b4879296c710f4399c0d30e652b6e1be8ada96af1b142d44187830e06d25aac5230c191e3e284878e84e7066c139802496a70df4001421d876208725a8c13709c52d361be8aac8da70a1c64045cd805217340fd44e986363644369434f869e0d6c4bd413f86363642023c04709d104c609f8130968b1a243be426b861e09aa59fc3b905a6142433c4ae583e607c41b74ae386fe2ab256ac3b90b392afe3dc874d03592aee31680be8a8305346ca81ac833302cc1f5878c8263066409841a78a82069a10fc4c5043d2ab62b880b7034d2a1654281b0954f0ee442c480183222002552c0b1034d09ae1d8826a8c170fac30580bf891a02fa43ac0d3087a21d40d3460b8c162a7628e856d09bd102e350840a90df1a1c4374a9b8946378a3d7c4ab016a1ebc54747cb8a661f2a3bec52b0ef91ebe080872b0f5d2a4e39181028cd71c8c080466580d219aa10ac2150cc92a4609984ec951f12ac05a862908bd2a166e4810088670bc4219470f85e21c3a27ec58509f916a634f86e889fb10f406984930b5206b427e87c70e891f2e25d85888e1f08541b246a38d0e19ec387460b8f6e1f022ebc5b70b761a8c12043fb8b6216dc30543f980921f2a01ec3fb07f21c6401e85d704c516d64b583f88b5f0c6c4b743278b5e16d4306432183fe0c9a097c12f0641180e31482e7016a30ba230c2630c062a1222ec45d0a821182546ca8d072e0e4c56a4a8d95de0e6455f42ab83fe0aaa542c26304b617b46c840dd884e03724afca6b05da24e21a1c5090a160d0a4acc9a507d626522edc5dd0552253a200c5db0086100219ec14d0f650cee19e833b0a2920261d1859c886707fc40440ad886a02b421947e9890a122420484d0873b0e7418783d50fd20cfa2d4c43d01a606b42d484788ccb0ec433245fd999209ec686440d8d1e1a34564436583fe096a189c3131a4e355c1b48d6286270c4c69083631a210c4e1b583651aa509061f284d70a29054e4ac85fd048104c6189815302610606284818080bf103402f466b894617dc2e8431f864e0c7c335831490b70edc42d462b92d2142421041c3876e36320e0c1c103861554315459782c20ef40e1448781ce190c243455f897e165c283850b0906157c0de43b58ada0ed2486c5f90bee257a47bc8f71219272e2b88e0892ff14a44e545d18a3617423bcc5291509105e2b3877884f709ec20b40e18a5203822b9c58b0ae513a62ed84e892e315d44b847ef82aa25fa3b3c5290fdd19b60e68766876714d46f241f7876619b20f2c1e503ed1e2628c85670f1104f60aa813c89db14ac276491d8a6e247235dc1d10d7513be2bb84ee950f1b2c5a0413d83921e02052c563014a04f2542c68f06aa1aca3eec4a908c21f742d04195832e1634365857d0ac501ce0e38155030a0654039457389ae0f9429e86950a290d661f183e706b1130e29585730ea502161f183e50b6e16c429984c7085e10c4042860c8107130c0414a8384a6081a53ec5610db102be17980ae94f70bf41ee47ff8ffe1eea53cc1f5050a0a744224a57894a0332507c69f141d2706365856290030e5c40044578ad2123c21e84570b411f763d687dc81070f8c1f280830a7610c222ac4550e021bec471445591761bcc45f439b8b7e0f8c43c89c10e061bdc1cd88bb117e0bec33e86811be21b1445983871066212422a83c310bd115609b818b0e86115436b857d11590e6e2df8a5707361d944714a758a7a37a2529c25513710e6e1cd8017075e0e8c1c386c50752162c44a88d9114a218c0a88a53032204a2529c3e709ae) (ReplayFast.packedGroup 6 0x25dc1c3860186ea0f3409d45df8c0a18046fa81768b93062c195455f8aa213762ae86d8887f154c312420587d634ca0fec1fd0eca10fa0fec1fd0e0615020fec55f15721a540fe8205156507f62af8ab90d8a07f40658a7f13b2000c26e8a891be225d44e785a7869a169a2d6c7710f69169e0a785798e221cdc5394485805612120feca1309ba2a2436285790d2a19f46f88681070e25d44e781fd1bca250c55985390e8a04dc54f8daf076a2a6436b45799572157e37f8541812e000a27ac6890abd13761d180030dfe2ae4229c6950f15107600c802302ca09021f7c93517410dd60c5851f157d06ce0a781b2865b007c011819d09590ca6338871e862f1bc455542e98de22ada149c3c7049b2e54016421183b2200a0fcc0d305d22a4a0f5c06703cf06442a0413b8ade271a096c5710f1d0376034863081b3062c27a40718a4a242a02bc0511b960364390875e8077119406e40018da6000460540058ac61b143684001800a0004140828b04f22f7c64d8c8f1b9e095464f80350caa327201ac11f08ca0052013c039022e21ca002c00105020a2c3698c0b191e00141298255049a2e2c64f8c79083600ac31481e6800b1b4c6058bdf00020a2c13c89b90ca6327a000cc7f0da631c401d8411004e32142e58071025a323413c8bdf190201044dc8297040e322463d85ad0d5e00d462f831718fa198c33a87f30ff610e43848797000a31dc09d83df000200ac0f58b890652015a09dc027190a09e45ef8c81052e31ec22584531626321a01ac9b9191200d426e412d84f21774103804117bd01c60138c85007610443698c710446320414b8c7b04a609345c48c77005601343ca86d4804f1b4c63882790bbe009c5c489471819009e63f86d318e209e46e78223007610440388c8d063a0c6462f8c8118fa009c0b58297025a31ec1268c77009a1c4a038c6d318e209e46e7807118ee093460640718b921b4c63882791b9e088c01d8411009a04ec62f802702d601c438b878519020a5c63d825519121abc524413b8b921b4c63882791b9e088c01d8411062e320463e8297065a31ec12a8c890d5e17841ba8e0680771b4c638803b17123034382822304aa09346448c7718fe17042f083ef190a177c02483ff09b604ec64686af03f20c5c63e832d0cee084421c87f283f301242ef813b191a1abc1ff87190af20a4c62f81f902d6264c20e8c8708ca2f7a09dc0490bbe0ffc26d80470632317c63e802702d604b409d85a70e590fbe60686d318e21c1412a8c89049a31dc2f0803b1712013463f82230056106c1f78c8d0f2b0c7418c8c5f18fa05ac096871380e2169c38943ef8836170435783ef0bfe317c3f383170fa2208463e47058da631c413c8705191226e45ef47058da631c4382831d0da91c1601d8b890da631c413c8dcf190a106c0158c0d18be2f7c26ecdcf190a172c2ed8c8d09ba1fe43ca870517d219da01dc03b181b31ec14b8c8080771b4c63882790076094c5ef81171819305612c84290119304e0458c1180260312606c08d018930162be846897fb05ac63f405b813a016a5efcbdf18022ff41458c04981731c463a828b18e52a0e54186d3853a1b4a541cc8b050632824a3c03b15050dd61ba85fe91d723ac05a80b711c923ae47580b1128d24ce49980b1016a27c2604cc890512327a5f4c6af18fd2f7e5ef8c8b051232825efc2a1051a3202499c933016e23e25ecc2790029165e069818b01620b9408081a78e461c9439982d5034d11460e78596889b113422881008b2f038c2cb4091871a0d3404842678ade04dc1c5837b04cd01d603a851497af101424c847c979b0edc11c4bc58afa37ea270c13709c10ece34083b28c6b1a5431a4bc383b236ea5dfc56f16a115262a4844e975f1a2426141a9826e147c0d44b8382662d123c0c1d10f02142c29e4b558aea12dc23548758ade04dc0d1485b8ce21db229ec1d112d101ce29e8072830317cc0c042e385c637fa3c7c18b0166124c43a46ef8102060a325c0e310b517162ec8b54867f07cc0f7833e890b17142424479887a192c23c45d198ba316420d8b828a230f0c07486ef0aba15842448511038906060c0878f026601842e84b958d121b520b7c0ef02dd283e1c6838b158106d63478151072614940698191121606d24e1c58b141d24e62bb85888c6310142c0852709a604dc2b786a902de19c439787350f8a185434586311be524de2bb8a4684f724dc30c827b1a1524de6628cdf050232e249ac23d046632ba2d7c6c50b5d08661f582188d2f101424c80d30d2d1cee24f82e88b87071c39d43ef804e170c20d84dd07de2e542ff485783a2215a1d1c3a3002d249e1d68a08904f209c4938935012e24e249ac7650de224da414c1971385209e41387031269209e41483c70df224e437f89370be2209c0ed482990521bfc49b49c3876e3682414c14b0df224e2413c9c31052209c04ac695012a04320b8c14f06aa05c2012c0bd018600920dfc1bf179a07125a9c37b16a52e76229841907bd2c4e08f80148a5f14bc37f86fd0de22c4a422c6510cbe19646c1408d8026002c04647158026002c0444285850a2114150828b181100ce38a8033006e31aa38acc69006a336209dc12d027507ae33181ea80df00ac38a806e83f7171c0fd45a7865a169a5ccc22703f51f8e26387e2970f))))) (q (q (q (ReplayFast.packedGroup 6 0x31c30244ed8b1613b20b9c1b90eca056c43c891d06c21bc40b984eb10a505ce38286f106c2004401181470aee13ac42088db026e05cc1fb83fb118a17dc6324173826e14a41b084eb0aee161c0e881d902e620bc055833d0d5a13ca275c5770b0e13aa336c06916f1188e285866c82e705cc43244ed93b205ca1d7c4ed075e1fba276c62309d91cde37a88e08e5b071c0aa8a42831f0f8c2bd818e8893163c28241b98a0a1d940dc84490f1e1bfc2c3836107c6214441f85770d8a0cb40658895069a053c2bc8baf11b113b60aa85d6889306e43b284490df2238a224c6ff03710db60e786b483d714a41ae81ea83731d9445d83610b7216ec2de85b70b6206e41cd86f10b0e22fc18ac57702e506e60dc88250eca22ec2dc85bb0b7a16dc2d880e3062a0e6c0e781c0862b0f0c38b424d89da0c7426141b98eca22ec1b0815b00220064076849f0e5a162c39b878f106614a42bb86c5065a032c446868f029e06e46cd83fb1156022c03485f7168611220dcc8bb10661b142c583610aee0cb4065888d06aa008c2dd831510920f9c26b8563031203b42c08011003e22b4063843d016630c45a4824d17fe06e461d424d8ae20db41b1824c8f1f0d843b8c58b0aee1b145ee832c8e6f1d9443c88ba8e5b1d9445d87178de222fa23ec0d30d82127c23e433d83220cf21edc1cd07560f6a142c00314f20a12389c7fd149d1c2632486968c0b034c30240dd81ba22aa27ec14d09f911f63a6881f0e921edc31b839714ce11f2332c575148d15ce0aa857283771a540dd866485f70f8c17d46af8c6e319a17dc2fb11a91a661a68578837719f40dd85f08d070f8c34184c284831b2c256415b8d32056c45785b90b7616f42db85b10dfe0e6c37c88d10b0e234c29a85f10d8a1a5433e857704821abc0dd832c8d5f033c330841c8d33056c45786990df2234a34cc6991be2234234cc15b0dfe22ba256c58d032e12b20adc15b0d961d944688709106a1c4c44783550e2e2334357872d0ce21a644678587095a212c0cb8a4d10c11abe3b288d102b60e8c46985770d5d1cb66cc815a8e2f2a1c0ad4713873a056a384c15b0746234c3b288d1123a1abe37988ce82b71a6446785870aee056c46984eb8d7605ce362832c82b71d944688699119e247441a852902b6223c0a783550aee1a3c01185bb062a227c0088583072a212c27580d910c2074409583f7119a051c46081730ce20c8a34cc76511a2025c34c415b82b61abc467415b923a20d444f876511a2212c38288cd0752234c0ad886103a20a3a382c3e3175d1abe3b283a911a61bcc46846998de6234a332c5870a6a0902331ca831815150634c858d02c20902282c5b90b7616f42db85b1073513ae1f18133026e13b446644e9831613ac52744e186fa2a9223cc55514f90c5e365831688eb1c8c5ed437388ea1b6218bc3730db10a4e0a68662849b1f2439c89ca83fb063429383eb016604dc3c641f98d8a13a20e1c0d305de11ec280847882db1e9c22f402d82aa070a001c1f90de207f42bb802d03f2150455183f70dfe000c48e82928243053423d402d83f21a942a08e1302da059c12681fd005a15dc0fe8a47024100b60fe857703fa166c0fc86f103fa04ac01681f90a82274c55b8ab1026e12fc25b89150cca0c5a174c0690a4a053428286b10d5d00b6202802d02da1c1424c806902ce07e4352854103fa1c2403182e902560a4c270470983f215044d6470582da00b420281f90a4a15040fe870513a6245437f85f7092e000c20f81d90f3a04ac35a8daf156e2aac09b83b48e0b1bc40fc43c98aee2e1a090c1f90a8204820b6c1f90de215040b68978805b07f41f48baf03f215040b6802d135905b60fe81f90d4a15040b681d709c105b649b81fc805b07e42a0802d02431bc44bc402d83f2150417481f90a8207f41f5812100d20f24016816d062e13143788914879307e435285411c25048624b812082db0e0c0fe412183f204dc2b78525024237cc35886ab02da0f245a841218f3a1e8c6d786dd02410c5e0fc8541062d07e62a081fd03f21d9438281d109c3384c00140638ade149c03184e08e0b1d942a08e1303f2000c1d583d683f31d940fc46d3880a18dc0698a950f65151e48587990a8e1eca35ec0d1150907e650a81f9172a2ad233ac5270f7907e62a08abd03fa136c37c80030aee24744bb802d0cea053428f83f709162a8435e8aa9098a12dc4898aaf00d2141431b865d03f11af62a08abd03fa136c37c8003123a00b42bb83f7154219d44bb89d107d6147c0c5813700621e3455780b3097e244a357c0d3093210140a686bd17011a2e0a6805c8cef15d45b1460581662f822a0c6050a8119d60fe84f1005a166a331c52700d21412302c7650c0909962b880b30316099429f46058dfe181450a86c513a2221c4428663156a259c1e188e68cc707f45ee89770d8a032c5408655869a18c60a783291c05181637f89d109ea2ad43028387071a292c540460583fa15dc37f86050b12122c16986c5078e18c45258a81012225dc0ea89130caa2d4c6fe8a8a8c6307f42bb86ff0c0a162424582d30d8a18c409d897703aa244c32a877f150119560c581fd0a7e05443a282d513962aa46cd897115422abc28d890b080a034c34588768c631bfc1e38b5307722a2a302c1fd0a1214ac29b8679156a) (ReplayFast.packedGroup 6 0x23540fb889106aa014c38e4089811200b20b9c02d0b1a00643528155031e05cc0ca853705b6175a0cac173005a063c09e844900321cdc45b4173805a063c09e81550892056c1dd85c304720f0441588b701a205cc44182e50d9a12b42b283e709ae0654463843d0f5d063e0168449000a228c29b81cb05a600144538019031e1bd444c418f8b1a14dc0e586a5075e15545b141418af60902071c3bb032e1e2c28981be805b00b442f80dd8dfe0062016c00510ba00641d186f110c9006601680050032037442e40198a0a15dc00c8d8701c6006428285350b0e00b4002815b1132211c0c5891d10621a0c450851f0ade04dc2bb8bc3065a162441186bf091613f4304889d1b36226a071c0190a0a0b6407140eb8b0e0f9c26b85771381038e282802d0032037407180050df2229a071c5350b0e1a543b8841c81bb14146c4801881070e643488867152d00b62248019000a056c00883e709ae007c2c68083005a0374451882b01c620ec2b98a1111c222441c7884d032a231c063849301660edc2668c4881c7112404180dd000a228c01683c70032059c0f1884d02ce20ac00883e709ae008c00f82fb09b604dc0ca8147118e031c40e40dd803200b400281bb0df2229c044c577048100b604180190a0a14d429e800511320224016883302b600442dc80230b6e212434188b3028e04dc1db8635117e19143574089904a056c24f85350a82223400288990022008c00f81cb10661a0c0a38849029e22cc09b80891b36031c45680b3085e2fd2044c833104a14d406e40838032020c2f88083000a112432588a28107073c2824081870e293a00cc00507ce135c452808900320654431401990a2020c040883f029a022400c83e300220f9c011818b0892237c262877b0aea087c409851708d623640a388c3015204dc3c6887518c61cf420c89cc8107020441f81ab0112006400288a510a2038c04183a303bd020e0c583e307ce13142ba81d908d622ec05480c1110e0dfc04187391b8e363c3bf889481070f8c43a808281c7238c040883f011200641f183e70316112446f84c50aea076423588bb015203041c888870e860dfc3a2813b05aa020e46c8a91034102060448019000a22940ad82ff0106237c4618521092a02040e988bb10a215ac2c887d71b8e038c22a4081800a229400c808905fe237c0ad808311861254290808110a215ac2c887d71b8e038c1d188ba81c7363c0678894810300640448083118616dc2d8808110da1844071408180320224041808111c6230c0ad83e30b7216dc1fd86450c6e329c655841b171d0226282808907920062071c8e302b616e42db86450c6e17ec655408982b6006400288a5107e022446f80e31192123c42886930fb21ea416a87d71b8e15a421e864b10c6062c0a088951b1e03ac45d414190a2232400885b1042a09ac103888714ee02dc556845f053a2fe2071c83f1192056c00c808911be123c42886930fae371c07181cd0b9e218a075c8c9091e1a4c3eb8dc7152e0e8c47140e39192056c00288a50032022446f848f03be065c45d883f11be21442fa80e3076e22540e2814f069a142c0a0818f11b10226428883f1192021446180310e0a236200cc005114a056c008801f105a06e441f885106c222ec24f80890032232406381c30166218c1a48895069a2ffa00cc08902b6001445281b9066220b441f8011003e006440988c3011601a4218886301d6162a218c3e709ae0652044c361000a22940dc83e709ae076c0ca81b906c2076c41688bb02b60014452833105de127c4288011003e232406380b308ae14cc044842f8b260902044c3e300220f9400c8c2b086210bc12c808888af214441688c90166004400f80c702b606e424f883f0032230c04584cb0cd90d861988019003e0d8407580050f0222921b0c15b000a22944168331093a06e441f885108ae218c0a6818b035a1d243db836108f6238c4648d9b1012230c3168bd686c31b7c428818b037220fc0a6882d0662056c2dc85b70c8a127c23d86370da6316c1b088c8893b0344069886308af065c42b4331800a22941988863032e115c068882d076e071428588df037220fc1f384d7032a063c42888c912da236222bc33110c620b40dc883f11be056c24e8005114a0f9c26b8195048220a442888c90af6221c34980b309ee23643ec813708ae0b5414b81a0866320b40dc883f11be056c24e80d3029a21440c583310d2506e6282815b0372218c00c801f01d613043328851105a004400f84f3119113060ad8005114a1304316863715aa238a260c1b910c621440c581d7117620b429b815b01a6006400f80eb000a22942dc84d707ca16dc2608645093e070c4e183b9119222540a8838d0d2e0d8462b44c190a220b406983e305de127c0e1873b18b6232439184c10206230c1fd80610ba10d8626088c2837300144528449179a237a0b9c6cd095a0eec42c40058b7216ec2de85b70b620e6c0ad876502e606e4002886313b2238c31b85b90b6e191448e853d03a214cc1fd88c3025623641f180110032329c65583eb083623245c786b5011500163b2817310a216e42dd85bd0b6e16c41cd801f004606ac1b0819d03721d940b9815b00220f9c26b85b70b0e2474382857709d620fc46c8147000a238c09b86370eae319c23e81d91059162e0698b7c89e7)) (q (ReplayFast.packedGroup 6 0xea40fc8acb06aa325a090c1e70aee023c1bb8121130228940a6847b104e2f0c57486f106fd04860f385770242254404b8187134a2f0c20e882682430a3c04783770ae20e44413809702421d94174439183ce0e060ec82f907b907060e883ab01d20702174c6c109fa0ba2090c12114750ba63788a38852728ec31f8ad0851f062c0c68a2484eb0e7c3f541eb8fd213320f3c76503d6025c1c840e7831a2d32047c765089609d4047867703d5023e14985751bf60a4c047838101ce025c0c340e7852615d4047859b096e122c2cc85170d6a209c1c08d9b01ce025c0f3828f0de22c6459680690c6e106c06882b387560702147cb1b16762cbc03485f71be61e8c36e86a7051e2b420f3c3810321039e04782930d6a209c2ba859b096e0e046cd81e7012e039c5748b2d167611f419e41e795c2079c58b42938eca112c13a81eb966e1bc404b8b38811f2f1404740e785d210da047c0e71b3607640e88827011e2b844c88a3103ce2c5c1598b190de2025c58d41e7867a11f40b98b1a811f039c0e881d91b360a4c25b8441056625c428385171b72034404b8187011e06462248a38830f10544d1408f904e01a40a681e7011e061c3788ae8830f06443608397030d023e41380690d1a1a4456784b1011d079e5758b3b03ce07ac1aa83fb15a10a4e3b28292883b11f4400429381ce076441381d108aa268c51c8b2d0962149c03480d3083a0a4a22ac0e703b2209c0e88097082a10dc17484498de228ea21bc6f1165d10c60698405093221da073c44b04ea039c51b844b04ea276459c842f8de21d9459b40e7889609d44fb8ae70356077404b8b390d8210bc595830501ce2b343168082885f1b0431b8083060a2b3220ec64d083712c42028bd70f6a1ee43cf872b0846197408143fb971a29aa06ec15901b90fb61d383d487931bc44fc43bb812e27ea1dbc82714d6257c6ff43b1831a138213ac37707620e3c13a83848763025c1d7c76507231bf437b8b3a84eb15f46eb41738afa383a06ec6cb07620c3c06e836f04ea05ca1c7c391071d0e66244800487231bec1f6438f8e062c3a1c2c7030dfa2c321bfc09715d50b663f0872b05b10dde1c2837706fd065e366819685d312641744385964a1bc43b28b2286ff025c57d4197832e16341dd8661014a16721bbc3770e062c821bbc6f90c5e2c921b0c46509e10c2618486d486b72fc45b8816b184d0d66365837684fb0df452e411d823a0f7213dc00304f60d641ad827d052e32fa1adccc9051632ca1acc27b0c320a742fe421d843a000a14cc29906b2309c14b8c3c86b30a8414a8d36853334c461c82991ab90d5e050834985221b62140ca8d143a289c1ca8a3e810305340d087bb07aa371c04042158ada085213fc999164627c451a81a1070a1ada10fc37d142d087610e8281069209fc10f43498502348414a8c2485030a5c14c828118410d1e4b286f312c50cfe25183eb08b90cc637e8a40865b006c00680c4862b1bcc4ed42fb87d612843c440f385c203fc07980f8810b02144b4424999222e2c1248c9e85cb1bc448442e38de2281a0abc15714da1bdc00b8a7082af005c3ad407782ae01da16dcdaf0341061e24084830c5a03440c386e485b302c417142b38a6a25c2135ca0f143e0e2451441858a26142409281230309098e131895b06ae0d2c4be40a58a1a0292088c4c302221df2131c26312ba256c4b1426384c629541aa8a6284c70d344ad8a58848f15f423642458bb2095430640c78db215f4063424397962eac1b58bbc84830304236421b84360d1a0e5cb37039628e211cc7e303b508de156827b000508c625b84410a5a30b2117c29916c108b62ad854f0db1087e13e8c42843b087410f8c1b051630a210fc2a1051a342a10ecc2f1a1a0a246a041e383c62c0210ac51b1405078e37f8b2883a73114670829f1ae9070e0e18d4b0ca635320e1c6490c9a35220a0c2e7028106fe3668b9082d3128c0b441718a5205c20ddc3a309d906e62e58b9c8343147c5df41958552294a0c7c35900090626131846082e715f425c40bb867e02ea0b4c51d086d056e17387ae81d715a43ee40998ada026206ec6a10439032e2b58712811300e44394071803a0acc001402d805a01c45db824504862e92038c02d173e33c41238cfc805b00b4038822f04622f1a038c02d176608dc69a402d845a08d41198bb88033190c0aa83c301d214440e2850f02d100160658071003216e42db80890c8a037400286f110a500162bb8005005a00640ad8a470022008c382814701d622fc41988b30c6e04dc63340eb8e0a15dc6cc839d0ce21bc444b884111b6033e1aa8a4c811301c459f8004810b1424086407181ba05cc0448005005a00640ad88b70e2e212407581890d4a1604067888d0d1e05440388825079202143828833115622cc3b3840509a61da433940718f6611ec4568d9b00e222aa0b9c6fd0031022600c86fd011105060588100811300141d186cb005a02244708577123a076442986d70e0a210441786710156236a044c6f10031001601681ab0032001404488990892228c2c386f5062a229a065c8790031022600c8879000a00642758140805b0064002802d089205cc04488a30196050637888a68197211c41886bb11320d6c38286c501962284318888a811300642248173011220ec0168141109a) (q (ReplayFast.packedGroup 6 0x6440b083bd0366001c3b281770ade134c1e38af1135624fc0c6837b0e220cac39c867101d206dc58f40e98aee03a46cd8b3503c61f540cb41b7800e06643b28af10e221cfc394873d0ede1e7c177837b031a0cac0348bb509620ff40828a710be602c42198abc836705dc2bb8b87033205dc0c88451034b1be43b2800715e226ac1338a4083231be43b2800715e206444d541999bfa05da0cbc581101d06462d38ad6830f062c0c68a2882ef001c3b283c70a5d04ee14f8c00821b1294035897281c7118c00a40a58aea08c2048c4ab0a3601ac2fd83eb12e637e4212408585e20aaa03cc49f0a3601ac03c85fb007b21ac39340078efe18bc00340198a360662003c7030122001c00c803d0ade2b4c51e818b1b1e1d146e382d50f0e0294576837b034a04cc3628ba3164e272c49d8ad3147a0e3446f88dd010a29b41a582eb07a1021619080850d460432052c091154e37ea048c7030032001c0018ad3147a062c6c7874505aa2b8c0b98b26810b142428986ee803300f40038703003200141e188dd111100f63bf800701c625f40bb8985027625540488577078e02940fc89930d8a363c6e3878706f61d342c2854b071206340c383d104c600f40ed88ef05a6021428486430862267a01ec9930a36136c26982f70322266401e83eb1a75064636280d5098a159c284899f0cf21ba4202849705ae1e941998cf2830f20f441f865d0ca20a3a09dc00701c620f441f81c10121038e048818702ee001c0af826b032204ec0714191800e0dec32a8ac0830f001c04883c30d8a15dc33c86ed0d3a18ec3218005030e224c25c41878caa02420bbcdfd0121053e2ba84b71859038e50f8699145102460718007029e02441c3860102ed024652580e3000e061c0a7809102ef1c0c51e40e39776001c0bb83c701c505de0bb81870b4e053a0c3c70315a505de3818aec82db1544312414f8e06269a070c49301c104e6156827a826b051c19241098cae34f206fc2f10005017668186531a09001e6f8805d000e14d41e3814b03b60b4a003c14b02121c0c4a9800701bd04260a5814e81af194c20f405d82960ecc02e8109029e035a084c70301bf19f41c386010d8a265c2be817681af1c0c4a940d5898a042202ec05d01aa1c0c1d9895281ab01741d98007878e077c33e87df0d2a1c0c229898306f61c0c41b883903161614362856f09a60efc32182d112f626746c78151054610f42488745026a04e42d587c705aa035406b86c301ce001c3b581e91901017633e83870c02053c27784c7097e114c02e877f01bd053e33e83870c021a54381878b077e289c2d38a1c80bb053c1a6805d0af2288a06fca1b0062286203fc0690932040a02fc08f02da2c340db808f02da017c03f80df0b1e072c13440df961a06dc5868187159e14dc4b481d5104e037c6fe8ae881bf24e424586c50aee363c3a487b70e8a0b540c588d911ae0dec4e58377032e25c46cd88e7165a2c64069843101be144c286850f087611e4373418783662c3203fc08f02da01fc586416d8dfe023c0b6862f032105b63788b0e814b08e41fb405f80be079c052805f030e05b446c88d70df22cec0e0c6c50786065c473416d80be07040c38a39031614fc3a487b7014a15dc047829315d21be459d8b3f07721e2c0ed859d0a121f8c0b6862d12722c6459684c5017e0dda149c18b0a7e371c3c3838d11b2235c1a6857706f60f4437c82ef0cba194459d88270fc607e4147c71f0d4635ca0f3c6ff1345070602f818703662b3a0dbc6f9167506ce37c877f1675065e343871e830f1bfc02f40e981d223f46cf40a580be023c03fc3850dfe2cda02fc08f13122c340c38ac3032215dc3788b0f00fe0ddc02f8197145606cc41381db014a0fdc57941b38aee053c3f18af30bee06cc3a387b5149e0e1c0b6859d15762c0a0d9c7cf10b61de202fc07f06ee023c58686f1161e06440c38ac3131214a40db882709560294579805f14be019c0d982ed0e6a1ca44b940a58bee1a9c36e880b014906de56c8577161a1f8c57985f7036e073c31541b7961a28ac31f87470f9e0296194877880ff023c58686f1161e06442bb81871312366c0fc8bc5161a366c57985f70d8a15dc2c38ac30a522b6403f88270d4e01a4258872f0e6a371c30a863f00fa108c5158b03080612dc2208db90b362d940db856280ff1b1445988b1098a24e4284810d0d461e0a02fc533011e112c2bb8587116622c416981db0d8a10841e188e70a26143c3768607014a06dc02f87d300fe0fd421a4191811e2c3437e8b0a830f023c58686f10efe2c3a0b6c3b9097e190c243850f10e10486090848280fb14a4034807c811f05b404786f7123a10ba0b6c08f012e24741d78b38811f023c1dd808f0eca0f22090c0d11b8e0d9a070c0b30ae210f4537816c811f023c6fe81e6811f079c07081d10aee0fdc1c1808f0242070426541218c4614f2070c0e1012e2bac378876515d1038607080970eca061a070c12103ce023c14780970eca15dc14987cb01c20642149c437165903860708b1b0de22c62070c377104e12ac2b8806901c22cec36087570e8a1d2416a8729076225cc0018651015e020c56740e1904e01a41bb84ab01661bc41748ad105260dc407042e9829a209c1fd8b8d12fe36c41db428f8aee07645e1859f04222c5c59685f7086e) (ReplayFast.packedGroup 6 0x37a014c00d005200ec68282bb0c92341a01dc2551a0a0a8c06f4029801a037c00682f7001a095401482850076310c6ae825917a20ae412a829f01de0bd412a828505760adc0e982eb07960cbc371891716ae24b2014c00d01be003412c803b17a2095466f80291aba088c13c80e300b6010c6b385d317321d3c21c82c70d3635d2071c03b01c6042608d8ca081c700ec62a800d04b22f4412a8cdf00523574111810905ea038a084c2bb1b6e35d4021867f1ace1d642e987511731038e13c8015066a00ec006825917a209546ae822302760ccc2338109194100ee00680df001a095401d82850c920aec0e9403b801a0954324803b05720b1c195403b801a095412c8649022e189c31482790446051415d80a10666035c670811f0076038c014801508b235a42338c6d0b9a1d543cb83df07e210446bb84cf0baa12242f581f90db10516006825504b2192408b865704460a1c155811f06560bd409dc279066a0b1411a83cb047e1a9443c852f07c221fa08bc2ef05762f4a084c0d703c20b7c1e185df0a5d00de13381091a810036006803700eb098c1478d40806f1d9400681e90bce25ba013c07503b900360068097022d003608b82f30276009c6e7800d0afa048c36c400d8daa04ec34081450ffe045c17c80270daa17744a381eb040e003400483190d021534001831d08f2045c0ab817d06b2069401b41eb982e30e41198b74834b0a3418988f682fb13441e982c5074a0b0c1d5817f06fe07ac0b2842b0ab2171209dc11705e6009c14281f108f2051408b80030572085c09d857d0db21b6c2ad855d02460aec4b582f904be0dfc21385eb0912133a09dc003004e0a140a2813b02af0ae415d855f03d5051636a81170d020dda091c5530289045e36a86810a5e087436286d90aa215f41a58117024604941248156822f133432187e9058602e2037c55d048d00de6758d1304662eaa019c1e117bd009e01982f9004e0a9400a857d1bf60d5a019c027054a0c0408d811702ae0e0c1bd4027804e046c01982fd04b900ce01381170236047c01b8279055203041bd80330d8a1b5436c857b069610040198117023603b410e83e10fbe183c2088b8b18f231cc64d804d00dd00de1908027804e0bcc01382a902ae08ac10e803702f71b54340852e82af00cc01b808d84d6001c53086fd14c500de3ef82c50cf900ce0be800714c21bdc53240278706000c1748037006a055c01c8027018a0ac438a808d00a20b4c2f0822b041e198c329875902f6337c3a8803303f5055e00182e906020f1c17781a5058608d41a68156834b000c17782e906020f1c1a681a5058a08d40abc1570d4a0a1c11fc04d065e082c3ae877706bd0696001823f060100de1a580370072031400a8445182a301201bc00305560ba400a844b06020bbc026838501ea198c15883d310e60b1c11a8287069a010c19782af041600dc29881a4870b0c041a689050dee025c48443838bb61b52000c1e100010236216808c86ff0dfc6b886491ae50dfe32686531ae90a1e6898d5d050e334a1bdcc79171608a4639437786660d2c2f382f512dd08fe11f82de869b0d341f78cfa869b0d34114893519a50d365cb822717810d2e1a58d6d0ca635aa1a5c6570cb635c2199c3331ade19246b643338c9e195c6ba423f87a6198a115c23f0456356c1138cdc865733841438d22806f35d466f803717a10abe1578d66865335c468f828d18810c962e085c719bd0b4e1698d708643046c12e42ef972e2f441438baa845708ac11f42ab855635b211acd1919ae0a1c6b1422b846a08ac669429f98aa2f9c14f8c4c85d7335c6b1829f187d04ee092813a85d30a8c68242d399ba0a1c68f42b198aa31341438c50847f340c657823f19f50a161588284855f33641438d1a855734741438cda854732bc1438cea85271b1c1f0861a851f194c69f417d8e1626da0bcc17d02f2145213dc1ed03e208da139c86f0da909ae4de89b70e0226ea134c9bd10d226fa133c6590cbe35b2132c5d90e0d098e32c865d1ae101d62c6807484bb000400142398afa23ca024c041009211ba118c3f9084e13c210ec5af0a5d086e157821c83f307c4367829083d307a46a086491a8507a632c86511ae900de2e980370452013420c86210bc5079e6d7821483bf2bf458583eb15e9072e17983dc8063001c57f8af700622c1a000c001194104ee650813b18e5070601c8c12821b0bb4086409d870e02720dcc3ab03a20f6204ec6a104350226044809d0672096a0dbc1ff04b902fe30585ad017d06ce3388320836301a40358964820f124c5374089820e02220d2c02b0371066604789e28077010c01d4189941a06220c8cae504e5015e04d8056800f1bfc003876502ef2e5402f412d8df226aa074c0690932041206bc3e507ce0e6203cc3210005001e37c8177000e1d940748537127206645ee818703662bc4520893f01ae01e459440d786f6122c0bb8765000e02cc09689cb166a1ce439e873f0976371c3cf87ad163e17bc28d83eb067e140406b40798332001c3b2817701d22f7429b8939036624fc0c882ef14822bc41c5837b0916366c25b8b1f166a034c0d8859700f21c8c55e8a71020601843874191800e1d945208af107160dec0c38177078e0f1456b815104ca2ca46cd84b71ac62c7c3848b3481d306640d286f90332)))) (q (q (ReplayFast.packedGroup 6 0x2c7c2d981050a76368c204813300c22ca400a80770c522a3c075819108760fa43f4804b04ca10d2039c7650072023c28c802b0b1e032c0a280730752005c1c380c71221032e2c7811f00061d9401c808f0a3200ac04b80af015a056c1c980c782a212cc06540ad8dee0cc2046c39f1411021e3ed876f0fb20b543eb8dc7031604dc0a6836702de21d201cc7650072163c04383a30019021e13a803880e71bf45144039812e00e43b281448073163c08f8003011e163c37b86fd00721d9400682fd12b200a40298080807300ac3b28a408057021c0a186fd005603b40b6808702aa15ac2c780070eca2c34297817315fe00e428c85e50f2614ec09987d90fc21efc6d7872b011a16bc176810300c202b41f4805309bd00e62c7813b032616443ec8daf00a6031a015c16d010e00ac2c7872d007237c4492402b8b1e05b40ce85b50b1e00040b68087000e00ac6f8892b161a2bfc57b81c7094e0fac2d082fb0fb204cc0cf87a90fe20cfc3098653194500ae2c7852f00560e3c0ab8e111bde071c03984a7030106763b2817d82e614ba0bdc56b095e0b64186416d8756021c0e483d682b71bdc37e8ad682970eac1ea41458dee05f2043c15b0eca052c04380070d8a05cc5a0814500be04dc36a8671094e105a0adc765010e163c29741578dee2c020a5c087000e056c04380070296055a081c4a912e504061818322810f2764043408583fe034408081030152018404282cb04b5021e2c783ab02f615ac3b286fd0dee1fd41ed816d001a29c40438ad6817f15b410c40b5891a02fa04fc491016900de1a780368067027c01941998a362a6a035c35500d50656118871881230bb4048407d896201f20bec6fd15e105ee3b2802882db1bdc37e80010ad607dc3b283a702c20fb4578800d05c20df42598abd1b3a282c3f08a710e56019c08180d108f207120b1c5f309f5047e1be800081cf02dc0738629023d045624f811482b71bf44c641578dee263a0a2c6fd15fd01ce45588a900e505064d98007145d04ee28c8842825b068404740b585ce02d4069843d0202056c39185430e6502fe1f5851b080a02fa08fc6b9067d0476096898c823303344c941178b0a05443478dc30c7d0456069818b0162069c0a0410f880a14942c281510d1e151c0b141098de226ca07ecaf90de22bda07dc6f1130d038e0e882b281bf1be45004063880a01a424c806281b7043c18840c795fe2bdc10a8b0c80b301646dc40a1867a372404dc49f0615024e50089dd072e26c2044c14d031615bc09b874b14e501d6519806911fd01ae3478bd480bb12c4408405781ee03f45b3405181f62f92026c05f03310116022806700d6264a022c92f00da23ba021c5bf12c501060d88a688077001c37f870313f900e601c86fd139100e649486ff127500de4c58355158900ce196819c8057249449486f91279009e32389a6801b009c00640298dfa0d42013c6f70dfa24fa006c26f1275000600680290002009c1278074804f00ac0068027000100a60198001005200aa019c00d00ea1d9410e402b801a07a2014c00d05ae0f52013c2cd046d003600082b500020b041bf800d050a00040f785ed0bb20afc06b824506e637d40b68308801b00340848001058200a4179802680530004160837f00020afc0f780d7002a17b42be8372801b0004160800d06fd009e00082bd017205ea006c0010582003401382f30005009e0ca8649065500260048c10801b00341608000801b000415f80d704a217b40f7821d07c237d4184816d0db10006000800d043600cc1ea82d103d100363b2800d000201d2006c02b005200cc000827b001a095c11b80a100720f7408a83d50daa031c0b9855b0aae19a40138b8d0756010c48781dd085a20540bc402787c610a411d803b09ce20542f48179004d00ae01480330002003403a8257046e0f74050811510a900a60148033000204740008036805300040068261005200d4015800d005207fc02040438afa21f436c4041800200342ec827b0672022400f82dd0bce08e201dc3f31b8900d605082a7067100ce0198765000214bc36280710daa177410d827b03d201d430f85e7006900ce3b28001006600ec08c80368077000400682610066000429786c50daa09ec18d8d9103d200dc25e80050c7609ca01ac39b0cce0b4437540338a5e1b1436c857d000200340198855014208dc12b8074805700ac00a4033801a000429786c50db215f41b28014805700041b2800c8053003412d80018052017400682f7000200a415d837e800300a4015800d05ea0034000828504a600a411180351ae234846218c5517a21784077805705e206ac0198002806b194c19480de80030004014802b858e0dfa000c029001a00ac62a82f5044634846b885e11b961d643c8800104a60aa45e88015089612146b38035069500061118d211ae217846e587610f0a1d7c39087590ea2014466f83250696000420885ff0d4a14bc36282f10db2119c00a40019a42026c26784d108e6119406d8d67035600040f2402b8052003401d865304a6010c02682a9002a112c02080c5013e028c049800303da088c5ae8b5f1a3e356c30b834b06fe189c01a8467058a18746b285631ac200ac197820b0eb201143c8826d07be26a42088d51099e19bc32082030735010e3298bce807700a4006865305a6) (q (ReplayFast.packedGroup 6 0x2eb41b783630261011601180030512002c01686d50d020c6418e812f008a05165fe8c5e825f008c001828900161b542ee887b0d020c74097817f18be31fc0cf894b129225041a9804f128904be005802d0daa1a0418c804587a6007600b836f0039002e01186d50bba081c00580450aee37ec1a4411981d602c403b40458daa1a0408783a3008a008c0018275001a02c403940458daa043c1d1802d056a0c6402283d3062d011601186d50bba253c43d831d02fe2ffc5b58bed17f608cc022410f8daa1a0404b801c808b1b54344808f0d020c741348137021d0076011801d000500b64e283d500461b542ee82070016253c43d86810d12000c10d82770522025c16483270db200b42bb82690002005413e4043808a010a07dc0fb1309045e576837d13f90236320810880970a04046804b0261043e4b08015042613d41a34005800a064a012c0050049042e002829281bb001406e4109800a21ba081c005037d036600286a281af00140cd4095800a0252064c0051be90316002880c8177001405d40af921a264c2fd8962814b0a8466a8cb104662e6a050c29d01422f241138ba6814308f41148cfe803f007c14e8b7b047a30f200fcb6d180e08cc607401d80e6047c0a240118022339c1418d2880230a741458cbc800b00742dc85bb0b7a16dc2d8839b015e1bc4002818f014900162bb80050022007c01182110376031405088ca815f1d940c788c8814b1d9446486ff115900762d885b70eca16f42dd85b9073615dc00e80a5000e22ec3788e0f117d02963b288510dfe212200ec0050aee112c008801f0b62008c10880c90db237ec00e8291040e0bd410d4041879e000200ec003050a010400e40a1800a0f8c1f38b54811b050c00a408595fa001c4f7408182160d1203ac6510cb23612027c04f0752163c03a801514ea01ca03ac143009d01ae0358be30542313a035c29d05362faa027c3a90b1e0e94182876507ae01cc01581dc80830aec15c80d68073010448440238eca013c03a806b00460bf44ac8a7b07aa07341c38039134e28f435b87451b5e04b436a403980460bf41ea838714f607344ac804f00ea01ac04b80af015a009c1838407029a1adc294808106aa1d1c02f80d90eea1a2401c408181021ab41ba404f8eca013c03ac02303b229ea035c06b172a0052035c7650b1e025c039404f924e01ca025c10f13ae0e4c4d940238eca012c01181d10395008e5ca82f307aa0e1c05780970096008c046808f0aee247436a86d90ce21a1c35f804f00ea09fc0358187016606a44be89551356021404184ab0f96192408c406b93ba26c40aa806b12861f2c3a281e713d901d66cd80a500d615bc042813702be02ac03a408592fa25544d5899f0c6e020a035c9dd140226c40aa89f308fa250a027c10111fe0204477404b80d602bc011808d012e003403980ad033a040c0c38585072638143a287490e52072c0ee8143011e0054269856f167a1b04041847d0f8e18b4328864f166210ec179804b096a1b540e18815163a184c04284888097064459340238046025c04680a1123a15dc17980af03720424025804f05c607fc0978689025a0694047404f809e2e54047404f81422474011809705e606e4025817500ce0d742948109015e15dc046856f026e013c39887351b5e1d8c09684e3025e1aac0fa82ed049502860118097015a01ae179814a8047008c2bb891d012e023417980af07aa0e1c05081ff025e19c4344808f00d602040b480c680d704ec08087e50fda05bc4a1814d06aa01ac3a340a185e60f541c380af0046247404b80a101d6032c294811706aa1bc452d40a1812e008c17983d5070e05b40578577123a06ac04680a1031606040b4c4e50de205a20b6c101018e0b94294835d022f0dd40b680d88047025c0d5808d00e6072c0ee8143011e1bf417980af07aa104c203863f0e8e1f3c3a28daf09a6147408b8403060e15bc36a86710cf6138c099802302f21ffc0ff8221036d05e631f87470f9e0d4c2fc86b2804719c42a685f3121e1acc1a987ff03fe0c7c156802309b209c40bc8188834f04dc2a481a8834b1f0c36e86730de22882063c00d123a031a0cec15b15a505d6378890080d714a43e7876f0eea1acc4bf817500d617cc10480ea832715ec479412f8fee04ba096c6710d1204b20b4c57702a2261c4a6863f0e8a1d1c6d7879f0326266c274847b026626845a287cb011e06f44ca8169153a06cc0d841939b361b544ca86890d0e06d405289a080eb01d435440858962194404241918fd202cc35e40ad815a29120bdc9230de224820a2c14502f506060a6897f06e206ba0bdc41315d905be37889d682db04cc5a2808e82af04ec4ee41558fda252a081caf10dee2bb2050c7ed020204ec37880670446040c4d985f9014227d43e58dea82771bc44ef413193be0c544ee410f872e0e544d7410385da23ea080c8fb00531bc447c40278052009a075c9bd0de226fa065c9630de22592063c6f111e1021e069810e80ef0b94483407380e6280437b89fc80e71bf437889fe80971bc44ab40398266040419b401580561d9403983a3015a062c365803901da023c28c856b0b1e12cc37e86f70b42238c3eb87d90fc2021c6e382d50f521cac014839d0262056c7028151070e1ecc0d683d5166a03443fa8a0905c21ffc001817b0162) (ReplayFast.packedGroup 6 0x1bc40338b0f0d4a03f401281e30ce208546d788050f76371c1f5852f0b6a011c25189e90aee01bc07f8b87039e12fc4c78a2f0b1235e43bc86b70a16184c6c8809d159101be37886a5004a078c37f80fd00ce2c3c33882150f8218540cc84030f5a1ca425183eb008e27a42b8852f117a15dc05980cd09ba116c32c844d0db20344364808d0911019e3528025011614ba023c6a50dfe03f437889e9004a078c2b8852f1612011c02ac08b00bd011e202843d0a4a128c1f5802d816a192409340258de21bfc00e86a50a5e161c45e8577178a2e8c23c8d9b15be156c36386c90daa03f402380a9017a00b4061892d00b22c2402a898f0a6e26d451781b5159205640ae81090d0e009405d86a10102103c19d40599b361c3425b84f1100d015625886a50a5e1bfc378807d0f361e8c02a872b0ca203a2023c6a50dfe14bc6cd80fd0a4a1b5433886f1178a2b7c23c8ba313d215dc0a7812300de2c241f4804709161314202841f0f361e743d18daf0dba1cac02c812b148e2c3c0d0898e80b31bc437f892d0d4a14bc2bb80550ca201644c789b5145e06d404d8ac900c2019a02cc92d02ce1a9c03f81db01b62b2202ac7b1080a14945eb873b08ee034451785451b7a2f742068ac90ee6263a00ec6f10d4a00740f186290daa19c429785770dfe27a405b8055125a12ac02c89b5145e027c58487cb01fa0334043c14300bd016637886a5003a078c37f86d500aa24b425589e9016e18a4338898f0a521a240d38b0e80ab1bc437f89e9016e18a433886a50a5e15dc0af401d8daa19c4352852f0dfe1bc44f4805501fe0bfc26280d506da263c2788a2f161e053402c81a1019e0df43dd8ac915be371c187801d149d015637886ff13d21a942978d9b01fa149445e857700aa263c29b89b512e228bc5848115010e0df456480dd15bd015625882e7016201540348105007a2c220b0c1a11b5621d20afc7e301fa128c066868900990226034892c80b327a435286b5039e07542628a2f131e0164044414183da07c409c406d9256127c58340678a6e1e8201cc03900da24c40338994814b02940a0828b053a3302097c6d90d9604ba077c2ef01de0a741418bb080db00e40d8806d01e5056e584892d09262c020a0c32b014904b62a8843e81ff00a449640f997b2008a07bc67717b101d60e1865d00e903d630f813881e703cc014809711e103ce474800711c900a63b280290df21bc4495402981e6008c3b286d50ce21a24413802901ea15dc6fd86f111de087c49040f58d120054413802311da24ec08f812d123e1f0c1ce86dd0ce6246a079c91d0eca1b7c00640f181e22d2c5a78297168d03c6078822f16b103c614a82a116b50286050823481df2e4c1458b9a81db008c1c08bd8814b34ac6ba828319d1004600882d2803f007c1a6406b80d60a7a050c0a105160a0c67240a199760a74693401f803e028405240db81a236f2064c0231bf605140384065876a019419f4093879a0002043c499010d022e022809280bb032436c405993d21ab4278836d009a17240a0405795ee001c4f64051850e014465b829d1a2d0146141828b19a900be028802f01e2015c5bf405181de0142015c9e700562c4202bc0f300ad01562ba841101da059c22084b700ba015406d808a80ab015402c40af8b1a02ba078c0f701e22dc2077c0f501dd014607c80ff00a1055e2518af482ab1c0c4f04095812a3792077c0f301f203bc61540c7818e2b6c4f240038482000a012c0250005008e011800282a709e40e0414b84f20cd2004c279001100ce13c8032828b09e41ab413b84f20ce2098c2790659016e13c805a825f09e414841198866000a088c2791101040613c8872814f09e405340c38186000a07dc2710005031e13c8378817b02f400140c180c215fa057c1610815024e3448110808b25ac34284c2805b0304001401d870e0d0a00bc19d02b6101a005c0230daa17744a7887b063a00b4022809300160f4c5ff8b6b02d62fb2005c01700161b5434083190039024e00b800b0daa1a0418c801d00461b542ee802d07a61a0443d831d02fe005c04b8026802f011401680230daa17744a7887b0d020c7448e8577002e0f4c5ff8b6b17da0fdc309816b015e300a00bc91d018e011400580230daa1a2404785dd129e21ec3408319063a000c00b83d706de0744049815506fa03ea049c10116e62dbc5b48b7706d204dc09d809282030e04011800302020a2c5fb81370261040660f816b17dd031e022800b005a008c36a85dd129e21ec3408319063a00046008c21186630e45f98b75123a0f4c0b5801706de30fc1b580fa808b002c01680230daa177443d8681063a000c0228001123a15dc06383d307ee2e2c6308c910c2605ac0578c08818f247401186d50d12023c2ee887b0d020c643388003002e0dbc1c08119020202c40bd8a17018e23ba080c36f02ae04040aa806704850116005802d00461b543408319063a000c1448045025e0df4058819f18be0f4c0ec801706de05ea097c12f008a15dc48e802300060a24005802d0daa1a0418e814b07a60fdc0a286131296054c644414b825e011448e86d50d02005c1c08155026303ac0338100825f008c00182890542002c36a85dd10f62ec2022c02300060a24005802d0daa177443d868106320c740228b89170a2ea41e9819f002e))) (q (ReplayFast.packedGroup 6 0x2c3fa82f50012086c16880750fea002417a802504360e7c011810f0402080c1ee8b8d0026006c0184013873e043c10d82cf004604440ca824d05a20a640eb83ab028e004c29a8595005e03cc021884506b5004e078858703da00d400981650a4600a201ac0310435009600487f5073e0bd40118025073e043c6cd857508de2e542384025814e086a004c7f5073e043c100820305ea0f740eb83ad07562e340118101027600240988bd9014605942ba8d9b02a6011c1ff846917b215d401a85870b2a12dc1168049049e148c01282dc8093098416b8074808f0d84126404391d624cc1aa891911ea180c4ea403f938a043a01cc0d300710046023866300220a1201ccb310de22cca008c049008e15f409c8e0f17460f4c08d86cb0daa02840048131007200fc18f804f00220b1c05286e30086074402c863280872bbc08f89fe8073011c09c811b026201241e980a10daa2e8c36585610eca15f4707805b00220c7c0218b630fde012a008c0470272046c0a580490daa2e8c364810907a61d940278011123a366c0a9803901dd004602886cb0002045c3588011021617b416f40458d02011436b40498afa383c001404782e6008c00140438d12051a019c8b9000e213a012c00902821b44322803301ae009407a403985ea00e407b80228073008c5ec80971b3600e43b286f101f219dc6cd804280571a1c0158689161900ae0158049008e28b44f3818b0a5e18ec297869f158e05442878b1101720e1c094848b094e126c57f84470f99012629788b9018a011e29786c50dd222e406c40458d8a000a01ec12509a100c62bb812e805315dc02e4005800a2792012c443009100760aa80848033129c0ab40058dfa279a001c765000a14bc00c8007162a15dc012811d0daa1b64338855d0d962b7400e80ff005205dc3f18031142e13141be80028053001c07284bf145a13c43ab804d05b61d1200ec019000a001c2978577003a1b643658add031a195c3298659004a0474014803d160e1f2c07e8069020a1c9439382d50f3e1dbc43a84fb00be011433a403d80520014012811d0032001c2978577003a1b643658add031a1b5433886570ca6196401e80571b362bfc0d48054807b149c034803d01d100a60028025023a006429780070aee1b6436a80a901662bfc6cd8060803b0014012811d0032001c58a852f003a02a4023802901662bfc5d18d9b0daa0186091814f01fa0fa4583806300ab1a2402f4047800a009408e852f0032001c2bb87e301fa011c58380e5097e28b42788589009a141c09b805515fe128c1da80990f7610ec09040558aee12fc2c485071bbd011e0028025023a0064003852f0aee1f8c07e8527162a160c202804701aa0db42958a2d009a05340c584d30daa19c40d087bb1b8e1f143708742808f11cc0028025023a006429785770fc600c402a401d804a00642978005000e2c5408e801d02ed01165c1852e803b15dc00381370a3e011402b87cb1b361f8c583806d15fe00a421e844f003a19c40c68060808b04dc2b7800700ca2bfc36a867103421f043e186150e521b743a08045005212c40348675020a197427d4045800e0db4516818b034500960a180050032001c58a852f0aee2e1c0148bdd145a14dc49c848b004a2bfc0238b070f9603f402286290166017c52b80e70ce201863b68adc808f02cc31b80e10cb219aa022c019000a001c2978577008a37ec56e4045803200140038b150a5e15dc5c38029004a2bfc0598bdd145a0e5c022864d0c92011c3a287a9067e021a023c0b3000e2f74516818b035e1404043833f0b4a0662022c0050032001c58a86c10a5e2f7451683970aee2e1c014802515fe062c29b89390916020c5638159008a06bc28186e5102e206440d82d50f3e1ca41a0810d0266298c0c1811900c2058a022c0050032001c58a86c10a5e2f74516857701062b1c0ac8397170e00a40128aff031614dc49c848b0e8a1d1c3a4874d05aa1e7c394881f06820434372813314c613e427f818301820462012c019000e14bc29b8005162a15dc5c3802917ba28b46cd897101fa2c1c31b80d317ae1ee43a68bc510022b7200cc00501be279c002c6f10dfe27a437886a50a5e1bfc00285f715f2366c0f185770f962c2421e87e3125a1aac358865b0c9a194c0708571016628bc22f8bdd0f4e1eac4c787b10ede168c23b81a10a02017c5c18902800b1a9429785770dfe1bc44f4802503c600643e587e3161224b4002898f136a28bc07080d3020e196423a40058de21bfc4f486a5004a078c297857700321f8c49680b307ee1f2c0ad8533117a059c0ed804700be13540228005015e2b243448b450ea604cc1f4817108fe1cc2023c6a50a5e15dc00c87e307ee059c0ed86f10dfe24b43e58b0913d200940f18571026e00740c68adf03ee1db42068ac90ce20d5403d401d826e134c2b8834103521ce433881970d7e1c6a00cc6f10d4a00940f186ff13d214bc2bb80fd0946011c0338b0f0b6a0fac037871b0d962b7c03e801901fe2e1c0e784bf131e28bc6bf86ad0d15006637886ff0d4a14bc4f4802503c603f40338b0f00de1c6c3658adf031a0074048801914ca04cc03c407d8b36291c25f898f03fa24b2037c6ff0de2019c58780470d4a00940f180fd094614bc2bb8671017e01bc2cd8a47097e02244c7406f8dfe) (q (ReplayFast.packedGroup 4 0x1b1400686390c7a0422006c0090dd216a46be8d47030a00da005c009000a001c0ef85b5002600446c08009116a18e431e81090da90016004800716162bf400c8af50c92001402980cc800b002400886c50c5a1ba42878649000e077c58585b50eca001457e801915ea00040cf80b3013224a421d800b001a3292009c009000e2bf43b280050ae22c4457a85f70a4a0064582843d080a2e5458581df0059001e381800700221bfc00a8013041a27f200ac009003a128c4f540138012005c00a85b50126001c00e89f707d6004a00bc009002a16d40498041000e007410289f6802b001c4f540139abe00f464940118012000a006c4c902261222005cd7b0c9235f2004c00900160be401f400b870200260048023001a002c142400d8022043c00480230d962e8c5ec8071001a004c15c806a8027004408783a1027a002401186cb17462f640388dfb0af6023c36a867107461d9406883c114a2004a006c011021e1b2c5d18dfb0af615443b2800900462f64038810f07460aec15c8073001a02b43f4806b002a00e2008c0090046025c48e8577172a1d9436a8dfb0ce2004401880c9028a0ad417a82b90e2a007c07180eb00ee023c06580b102c202ac0c68a0480230024142801101d9004e0a482f5004e01cc00b82250ffd002e0088bd88013) (ReplayFast.packedGroup 3 0x12000c3178009000a05f40004005801200042be8044800300240018005000214e46f340018076000400580090006000400380050a720252003c0090d8a07cc007802103da00cc6f88681168204d2000c6fd00121b5400186c5000222d400380c70d0e036437480c51c1e03ec0964007801222d43438102800b001437e8765000e002e36a80090055001600886c51682002400980070eca2c4457a85f70a4a2bf400c80110d8a16d458581df000a002c32c86d50ce208543e08daf0c2a201420f84ff0d660034268813f1af1003600488b51622))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22017 : (runProg 6 (evenMask 217) (s22017,get4 s22017 0) p22017).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h94 h118 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s22017 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3855,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z923 90),(R Z5191 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1782,(R (R Z6923 u16 16) u94 94),Z1782,Z1782⟩,Z2663⟩,⟨⟨Z184,Z4350,Z184,Z184⟩,⟨Z1099,Z5451,Z1099,Z1099⟩,⟨Z2043,(R (R Z7323 u16 16) u94 94),Z2043,Z2043⟩,(R u126 (R u90 Z2985 90) 126)⟩,⟨⟨(R Z377 u16 16),Z4783,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1253 u120 120),Z5767,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u43 Z2223 43),(R Z7531 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u64 Z3283 64)⟩,⟨⟨(R Z614 u92 92),Z5006,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1540 u26 26),Z6742,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7827 u118 118),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z5257,Z986,Z986⟩,⟨Z1859,(R Z6962 u94 94),Z1859,Z1859⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z226 65),Z4532,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1115,Z5478,Z1115,Z1115⟩,⟨Z2060,(R (R (R Z7366 u16 16) u94 94) u118 118),Z2060,Z2060⟩,(R u107 Z3045 107)⟩,⟨⟨Z397,Z4856,Z397,Z397⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5823,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2247 43),(R (R Z7601 u94 94) u118 118),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3388⟩,⟨⟨(R Z692 u16 16),Z5041,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1601,(R Z6797 u94 94),Z1601,Z1601⟩,(R u49 Z2490 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z5311,Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R Z7004 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u87 Z2832 87)⟩,⟨⟨Z289,Z4596,Z289,Z289⟩,⟨(R u87 Z1181 87),Z5660,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2086,Z7420,Z2086,Z2086⟩,(R u45 Z3121 45)⟩,⟨⟨(R u90 Z495 90),(R Z4905 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1408 u92 92),Z6008,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),(R (R Z7656 u94 94) u118 118),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3458⟩,⟨⟨Z774,(R Z5090 u78 78),Z774,Z774⟩,⟨Z1617,(R (R Z6839 u92 92) u94 94),Z1617,Z1617⟩,(R u49 Z2523 49),Z3712⟩⟩,⟨⟨⟨Z141,Z4228,Z141,Z141⟩,⟨(R Z1040 u92 92),Z5377,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1969,(R (R Z7179 u16 16) u94 94),Z1969,Z1969⟩,(R u49 Z2895 49)⟩,⟨⟨Z333,Z4708,Z333,Z333⟩,⟨Z1201,Z5719,Z1201,Z1201⟩,⟨Z2177,(R Z7458 u94 94),Z2177,Z2177⟩,(R u64 Z3218 64)⟩,⟨⟨(R u107 Z557 107),Z4947,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1466,(R (R Z6586 u94 94) u118 118),Z1466,Z1466⟩,⟨(R u109 Z2327 109),(R Z7771 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3506⟩,⟨⟨(R Z827 u78 78),(R Z5149 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6885 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2579 49),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z5210,Z936,Z936⟩,⟨(R u107 Z1815 107),Z6933,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2674⟩,⟨⟨Z188,Z4470,Z188,Z188⟩,⟨Z1103,Z5459,Z1103,Z1103⟩,⟨Z2048,(R Z7327 u16 16),Z2048,Z2048⟩,(R u126 (R u90 Z2991 90) 126)⟩,⟨⟨Z381,Z4798,Z381,Z381⟩,⟨(R Z1275 u26 26),Z5773,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2229 107),Z7567,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3322⟩,⟨⟨Z618,Z5015,Z618,Z618⟩,⟨Z1573,(R Z6766 u16 16),Z1573,Z1573⟩,(R u109 (R u107 Z2419 107) 109),Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z5265,Z992,Z992⟩,⟨Z1879,(R Z6973 u94 94),Z1879,Z1879⟩,(R u56 Z2750 56)⟩,⟨⟨Z247,Z4554,Z247,Z247⟩,⟨Z1133,Z5485,Z1133,Z1133⟩,⟨Z2064,(R Z7383 u16 16),Z2064,Z2064⟩,Z3056⟩,⟨⟨Z401,Z4863,Z401,Z401⟩,⟨Z1360,Z5836,Z1360,Z1360⟩,⟨(R u43 Z2252 43),(R Z7623 u118 118),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3395⟩,⟨⟨(R Z697 u16 16),Z5050,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1605,Z6807,Z1605,Z1605⟩,(R u49 Z2499 49),Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4152 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1009,Z5319,Z1009,Z1009⟩,⟨Z1939,Z7010,Z1939,Z1939⟩,(R u64 (R u56 Z2842 56) 64)⟩,⟨⟨Z296,Z4640,Z296,Z296⟩,⟨(R u87 Z1185 87),Z5671,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2096 u120 120),(R Z7430 u118 118),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨Z512,(R Z4916 u78 78),Z512,Z512⟩,⟨Z1412,(R Z6061 u92 92),Z1412,Z1412⟩,⟨(R u45 Z2310 45),(R Z7678 u118 118),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3464⟩,⟨⟨Z809,(R Z5094 u78 78),Z809,Z809⟩,⟨Z1626,(R (R Z6844 u92 92) u118 118),Z1626,Z1626⟩,(R u49 Z2527 49),Z3721⟩⟩,⟨⟨⟨Z159,Z4294,Z159,Z159⟩,⟨(R Z1065 u23 23),Z5389,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z1990 u118 118),(R Z7193 u94 94),(R Z1990 u118 118),(R Z1990 u118 118)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u87 Z346 87),Z4741,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1218,Z5740,Z1218,Z1218⟩,⟨Z2201,(R Z7483 u118 118),Z2201,Z2201⟩,(R Z3258 u128 128)⟩,⟨⟨Z573,Z4955,Z573,Z573⟩,⟨Z1471,Z6714,Z1471,Z1471⟩,⟨(R u45 Z2331 45),(R Z7779 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5156 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z6895,Z1731,Z1731⟩,(R u113 Z2603 113),Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z5216,Z960,Z960⟩,⟨Z1837,(R Z6937 u94 94),Z1837,Z1837⟩,Z2678⟩,⟨⟨Z193,Z4496,Z193,Z193⟩,⟨Z1107,Z5465,Z1107,Z1107⟩,⟨(R u56 Z2052 56),(R (R (R Z7353 u16 16) u92 92) u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u43 Z3018 43)⟩,⟨⟨Z387,Z4807,Z387,Z387⟩,⟨(R u90 Z1283 90),Z5780,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2239 107),(R Z7584 u118 118),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3339⟩,⟨⟨(R u45 Z634 45),Z5023,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1582,Z6779,Z1582,Z1582⟩,(R Z2457 u16 16),Z3633⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4080,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z996,Z5279,Z996,Z996⟩,⟨Z1885,(R Z6982 u92 92),Z1885,Z1885⟩,(R u56 Z2790 56)⟩,⟨⟨Z261,Z4566,Z261,Z261⟩,⟨(R (R Z1146 u94 94) u118 118),Z5493,(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨(R u56 Z2068 56),(R Z7407 u118 118),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u64 Z3070 64)⟩,⟨⟨Z455,Z4875,Z455,Z455⟩,⟨Z1367,Z5844,Z1367,Z1367⟩,⟨(R u107 Z2272 107),(R (R Z7643 u92 92) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3433⟩,⟨⟨(R Z748 u16 16),(R Z5070 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1609 87),(R Z6814 u118 118),(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2509 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4180 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1022,Z5324,Z1022,Z1022⟩,⟨Z1953,(R Z7098 u94 94),Z1953,Z1953⟩,(R u64 (R u56 Z2849 56) 64)⟩,⟨⟨Z300,Z4664,Z300,Z300⟩,⟨(R u87 Z1189 87),Z5697,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z2101 u120 120),(R Z7440 u118 118),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u43 Z531 43),Z4931,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1421,(R Z6088 u118 118),Z1421,Z1421⟩,⟨(R u109 Z2315 109),(R Z7700 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3489⟩,⟨⟨Z813,(R Z5099 u78 78),Z813,Z813⟩,⟨(R Z1646 u16 16),(R (R Z6852 u94 94) u118 118),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u49 Z2531 49),Z3737⟩⟩,⟨⟨⟨Z165,Z4329,Z165,Z165⟩,⟨(R u87 Z1072 87),Z5416,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1995 u118 118),(R Z7294 u16 16),(R Z1995 u118 118),(R Z1995 u118 118)⟩,Z2946⟩,⟨⟨Z357,Z4750,Z357,Z357⟩,⟨(R u87 Z1228 87),Z5751,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2205,(R Z7502 u92 92),Z2205,Z2205⟩,(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨(R Z588 u16 16),Z4959,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1514 u94 94),Z6719,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2338 45),(R (R Z7787 u94 94) u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3557⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5169 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z6905,Z1756,Z1756⟩,(R u113 Z2617 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5249,Z970,Z970⟩,⟨Z1850,(R Z6955 u118 118),Z1850,Z1850⟩,(R u49 Z2694 49)⟩,⟨⟨(R u1 Z201 1),Z4516,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1111,Z5470,Z1111,Z1111⟩,⟨Z2056,(R (R Z7362 u16 16) u94 94),Z2056,Z2056⟩,(R u107 Z3035 107)⟩,⟨⟨Z392,Z4841,Z392,Z392⟩,⟨(R u90 Z1342 90),Z5804,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2243 43),(R Z7597 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3372⟩,⟨⟨(R u109 Z663 109),Z5033,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1591,Z6787,Z1591,Z1591⟩,Z2483,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1000,Z5300,Z1000,Z1000⟩,⟨Z1889,(R (R Z6992 u92 92) u94 94),Z1889,Z1889⟩,Z2827⟩,⟨⟨Z270,Z4578,Z270,Z270⟩,⟨(R u87 Z1177 87),Z5500,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2079,(R Z7414 u94 94),Z2079,Z2079⟩,(R Z3102 u92 92)⟩,⟨⟨Z477,Z4893,Z477,Z477⟩,⟨Z1385,Z5856,Z1385,Z1385⟩,⟨(R u107 Z2276 107),(R Z7652 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3451⟩,⟨⟨Z753,(R Z5079 u78 78),Z753,Z753⟩,⟨(R u87 Z1613 87),Z6824,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2516 113),Z3688⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4195,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1034,Z5360,Z1034,Z1034⟩,⟨Z1964,Z7155,Z1964,Z1964⟩,(R u64 (R u56 Z2855 56) 64)⟩,⟨⟨(R Z321 u23 23),Z4684,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),Z5711,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7454 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R u126 (R (R Z3208 u94 94) u118 118) 126) u128 128)⟩,⟨⟨(R u107 Z548 107),Z4937,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1431,(R Z6458 u94 94),Z1431,Z1431⟩,⟨(R u109 Z2322 109),(R (R Z7733 u92 92) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3500⟩,⟨⟨Z823,(R Z5140 u78 78),Z823,Z823⟩,⟨(R (R Z1675 u94 94) u128 128),Z6869,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R u113 Z2552 113),Z3759⟩⟩,⟨⟨⟨Z177,Z4334,Z177,Z177⟩,⟨Z1095,Z5446,Z1095,Z1095⟩,⟨Z2018,(R (R Z7311 u16 16) u94 94),Z2018,Z2018⟩,(R u126 Z2973 126)⟩,⟨⟨Z365,(R Z4765 u78 78),Z365,Z365⟩,⟨(R u87 Z1235 87),Z5760,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u43 Z2213 43),Z7517,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z596,Z4965,Z596,Z596⟩,⟨Z1521,Z6725,Z1521,Z1521⟩,⟨(R u109 Z2360 109),Z7818,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3587⟩,⟨⟨Z906,(R Z5180 u78 78),Z906,Z906⟩,⟨Z1778,(R Z6917 u16 16),Z1778,Z1778⟩,(R u56 Z2646 56),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u90 Z924 90),Z5193,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1784,(R Z6927 u16 16),Z1784,Z1784⟩,Z2664⟩,⟨⟨Z185,Z4352,Z185,Z185⟩,⟨Z1100,Z5453,Z1100,Z1100⟩,⟨Z2044,(R Z7324 u16 16),Z2044,Z2044⟩,(R u90 Z2988 90)⟩,⟨⟨(R Z378 u16 16),Z4784,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,Z5768,Z1254,Z1254⟩,⟨(R u43 Z2224 43),(R Z7534 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R Z615 u92 92),Z5007,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1541 u26 26) u62 62),Z6745,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7837 u118 118),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5259,Z989,Z989⟩,⟨Z1862,Z6963,Z1862,Z1862⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z227 65),Z4536,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1122,Z5480,Z1122,Z1122⟩,⟨(R u56 Z2061 56),(R Z7378 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,Z3047⟩,⟨⟨Z398,Z4858,Z398,Z398⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5825,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2249 43),(R Z7602 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3392⟩,⟨⟨(R Z693 u16 16),Z5044,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1602,Z6800,Z1602,Z1602⟩,(R u49 Z2491 49),Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4130 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,Z5315,Z1006,Z1006⟩,⟨(R u109 Z1924 109),(R (R Z7005 u94 94) u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u87 Z2833 87)⟩,⟨⟨Z292,Z4612,Z292,Z292⟩,⟨(R u87 Z1182 87),Z5666,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2088,Z7423,Z2088,Z2088⟩,(R u45 Z3125 45)⟩,⟨⟨(R u90 Z501 90),(R Z4906 u78 78),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1409 u92 92),Z6009,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2301 45),(R Z7657 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3460⟩,⟨⟨Z775,(R Z5091 u78 78),Z775,Z775⟩,⟨(R u87 Z1618 87),(R Z6840 u92 92),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2524 49),Z3715⟩⟩,⟨⟨⟨Z150,Z4244,Z150,Z150⟩,⟨(R Z1041 u92 92),Z5379,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1973,(R Z7182 u16 16),Z1973,Z1973⟩,(R u49 Z2902 49)⟩,⟨⟨(R u87 Z334 87),Z4728,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1213,Z5727,Z1213,Z1213⟩,⟨Z2178,Z7463,Z2178,Z2178⟩,(R u64 Z3220 64)⟩,⟨⟨(R u107 Z558 107),Z4949,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1467,(R (R Z6588 u94 94) u118 118),Z1467,Z1467⟩,⟨(R u109 Z2328 109),(R (R Z7772 u94 94) u118 118),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3512⟩,⟨⟨(R Z829 u78 78),(R Z5151 u78 78),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6886,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2588 49),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z957 u23 23),Z5211,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1818 107),Z6934,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R Z2675 u120 120)⟩,⟨⟨Z189,Z4472,Z189,Z189⟩,⟨Z1104,Z5461,Z1104,Z1104⟩,⟨Z2049,(R (R Z7328 u16 16) u118 118),Z2049,Z2049⟩,Z2999⟩,⟨⟨Z382,Z4801,Z382,Z382⟩,⟨(R Z1276 u26 26),Z5774,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2230 107),(R Z7569 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3324⟩,⟨⟨(R u45 Z622 45),Z5016,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1575,(R (R Z6770 u16 16) u94 94),Z1575,Z1575⟩,(R u109 (R u107 Z2420 107) 109),Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,Z5271,Z993,Z993⟩,⟨Z1880,Z6976,Z1880,Z1880⟩,(R Z2759 u62 62)⟩,⟨⟨Z249,Z4556,Z249,Z249⟩,⟨(R Z1142 u94 94),Z5487,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u56 Z2065 56),(R Z7389 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u64 Z3063 64)⟩,⟨⟨Z402,Z4865,Z402,Z402⟩,⟨Z1361,Z5838,Z1361,Z1361⟩,⟨(R u107 Z2269 107),(R Z7627 u118 118),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3399⟩,⟨⟨Z724,Z5055,Z724,Z724⟩,⟨(R u87 Z1606 87),(R Z6809 u94 94),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u49 Z2505 49),Z3674⟩⟩,⟨⟨⟨Z87,(R Z4164 u78 78),Z87,Z87⟩,⟨Z1015,Z5320,Z1015,Z1015⟩,⟨Z1943,(R Z7012 u118 118),Z1943,Z1943⟩,(R u56 Z2844 56)⟩,⟨⟨(R Z297 u78 78),Z4648,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1186 87),Z5687,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2098 u120 120),(R Z7435 u94 94),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u43 Z516 43),(R Z4918 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1418,(R Z6066 u94 94),Z1418,Z1418⟩,⟨(R u45 Z2312 45),Z7679,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3465⟩,⟨⟨Z810,(R Z5095 u78 78),Z810,Z810⟩,⟨(R u64 Z1632 64),(R Z6848 u94 94),(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R u49 Z2528 49),Z3724⟩⟩,⟨⟨⟨Z160,Z4302,Z160,Z160⟩,⟨Z1067,Z5407,Z1067,Z1067⟩,⟨Z1991,(R Z7258 u94 94),Z1991,Z1991⟩,(R u113 Z2928 113)⟩,⟨⟨Z348,Z4743,Z348,Z348⟩,⟨(R u56 Z1219 56),Z5742,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2202,(R Z7492 u94 94),Z2202,Z2202⟩,(R Z3260 u128 128)⟩,⟨⟨Z579,Z4956,Z579,Z579⟩,⟨Z1477,(R Z6715 u16 16),Z1477,Z1477⟩,⟨(R u45 Z2333 45),(R Z7782 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3524⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,(R Z6897 u118 118),Z1742,Z1742⟩,(R u113 Z2604 113),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z962 u23 23),Z5217,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1840,(R Z6942 u118 118),Z1840,Z1840⟩,(R Z2679 u120 120)⟩,⟨⟨Z194,Z4502,Z194,Z194⟩,⟨Z1108,Z5466,Z1108,Z1108⟩,⟨Z2053,(R (R Z7355 u16 16) u92 92),Z2053,Z2053⟩,Z3021⟩,⟨⟨Z388,Z4810,Z388,Z388⟩,⟨(R u90 Z1286 90),Z5782,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2240 107),(R (R Z7588 u92 92) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3351⟩,⟨⟨(R u109 Z657 109),Z5026,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1584,Z6780,Z1584,Z1584⟩,Z2476,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4084,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z997,Z5282,Z997,Z997⟩,⟨Z1886,(R Z6983 u94 94),Z1886,Z1886⟩,(R u56 Z2792 56)⟩,⟨⟨Z262,Z4568,Z262,Z262⟩,⟨(R (R Z1147 u94 94) u118 118),Z5494,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨(R u56 Z2069 56),Z7411,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3076⟩,⟨⟨Z459,Z4880,Z459,Z459⟩,⟨Z1369,Z5846,Z1369,Z1369⟩,⟨(R u107 Z2273 107),(R Z7645 u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3434⟩,⟨⟨(R Z749 u16 16),(R Z5072 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1610,(R Z6819 u92 92),Z1610,Z1610⟩,(R u113 Z2510 113),Z3682⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4188 u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1027,Z5326,Z1027,Z1027⟩,⟨Z1955,Z7112,Z1955,Z1955⟩,(R u64 (R u56 Z2851 56) 64)⟩,⟨⟨Z309,Z4672,Z309,Z309⟩,⟨(R u87 Z1190 87),Z5699,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7444 u92 92) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R u126 (R Z3205 u118 118) 126) u128 128)⟩,⟨⟨(R u107 Z542 107),Z4932,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1422,(R Z6269 u16 16),Z1422,Z1422⟩,⟨(R u109 Z2316 109),(R (R Z7701 u94 94) u118 118),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3491⟩,⟨⟨Z820,(R Z5101 u78 78),Z820,Z820⟩,⟨Z1659,(R Z6853 u94 94),Z1659,Z1659⟩,(R u49 Z2532 49),Z3741⟩⟩,⟨⟨⟨Z172,Z4330,Z172,Z172⟩,⟨(R u87 Z1082 87),Z5443,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1996,(R (R Z7298 u16 16) u94 94),Z1996,Z1996⟩,Z2949⟩,⟨⟨Z359,(R Z4753 u78 78),Z359,Z359⟩,⟨(R u87 Z1229 87),Z5755,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2206,Z7506,Z2206,Z2206⟩,(R u64 Z3270 64)⟩,⟨⟨Z589,Z4960,Z589,Z589⟩,⟨(R Z1515 u94 94),Z6720,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2356 109),(R Z7788 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,(R Z6908 u94 94),Z1768,Z1768⟩,Z2628,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,Z5251,Z971,Z971⟩,⟨Z1853,Z6959,Z1853,Z1853⟩,(R u113 Z2718 113)⟩,⟨⟨(R u1 Z206 1),Z4520,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1112,Z5472,Z1112,Z1112⟩,⟨(R u56 Z2057 56),(R (R Z7363 u16 16) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u107 Z3037 107)⟩,⟨⟨Z393,Z4844,Z393,Z393⟩,⟨(R u90 Z1343 90),Z5806,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2244 43),(R Z7598 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3375⟩,⟨⟨(R u109 Z664 109),Z5035,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1594 u23 23),(R Z6789 u118 118),(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R Z2484 u128 128),Z3652⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1002,Z5302,Z1002,Z1002⟩,⟨Z1890,(R Z6993 u92 92),Z1890,Z1890⟩,(R u87 Z2828 87)⟩,⟨⟨Z272,Z4580,Z272,Z272⟩,⟨(R u87 Z1178 87),Z5502,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2080,Z7415,Z2080,Z2080⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R Z483 u26 26),Z4895,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1398,Z5861,Z1398,Z1398⟩,⟨(R u107 Z2277 107),(R Z7653 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3452⟩,⟨⟨Z756,(R Z5083 u78 78),Z756,Z756⟩,⟨Z1614,Z6826,Z1614,Z1614⟩,(R u113 Z2518 113),Z3707⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4196,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1036 u92 92),Z5362,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1965,Z7160,Z1965,Z1965⟩,(R u64 (R u56 Z2857 56) 64)⟩,⟨⟨(R Z326 u23 23),Z4692,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1194 87),Z5712,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2155,(R Z7455 u94 94),Z2155,Z2155⟩,(R u126 (R (R Z3209 u94 94) u118 118) 126)⟩,⟨⟨(R u107 Z551 107),Z4940,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1432,(R Z6478 u118 118),Z1432,Z1432⟩,⟨(R u109 Z2323 109),(R (R Z7736 u92 92) u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3501⟩,⟨⟨(R Z824 u78 78),(R Z5143 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z6870 u118 118),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2556 113),Z3760⟩⟩,⟨⟨⟨Z178,Z4338,Z178,Z178⟩,⟨Z1096,Z5447,Z1096,Z1096⟩,⟨Z2020,(R Z7320 u16 16),Z2020,Z2020⟩,(R u126 (R u90 Z2979 90) 126)⟩,⟨⟨Z366,(R Z4767 u78 78),Z366,Z366⟩,⟨Z1238,Z5762,Z1238,Z1238⟩,⟨(R u43 Z2214 43),(R (R Z7522 u92 92) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 Z3274 64)⟩,⟨⟨Z602,Z4997,Z602,Z602⟩,⟨Z1522,(R Z6727 u118 118),Z1522,Z1522⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7819 u118 118),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3598⟩,⟨⟨(R Z907 u26 26),(R Z5182 u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1779,(R Z6918 u16 16),Z1779,Z1779⟩,(R u56 Z2647 56),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3859,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z926 90),Z5197,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u43 Z1789 43),(R (R Z6928 u16 16) u118 118),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2669⟩,⟨⟨Z186,Z4358,Z186,Z186⟩,⟨Z1101,Z5454,Z1101,Z1101⟩,⟨Z2046,(R Z7325 u16 16),Z2046,Z2046⟩,(R u126 Z2989 126)⟩,⟨⟨(R Z379 u16 16),Z4794,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1266,Z5769,Z1266,Z1266⟩,⟨(R u43 Z2225 43),(R (R Z7535 u94 94) u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3318⟩,⟨⟨(R Z616 u92 92),Z5009,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1545 u26 26) u62 62),Z6751,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7843 u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4012,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,Z5262,Z990,Z990⟩,⟨Z1863,(R Z6967 u118 118),Z1863,Z1863⟩,(R Z2731 u118 118)⟩,⟨⟨(R u65 Z233 65),Z4544,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1124,Z5482,Z1124,Z1124⟩,⟨Z2062,(R (R Z7379 u16 16) u118 118),Z2062,Z2062⟩,Z3052⟩,⟨⟨Z399,Z4859,Z399,Z399⟩,⟨(R (R u90 Z1357 90) u92 92),Z5827,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2250 43),Z7607,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3393⟩,⟨⟨(R Z694 u16 16),Z5046,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u87 Z1603 87),Z6801,(R u87 Z1603 87),(R u87 Z1603 87)⟩,(R u49 Z2495 49),Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4144 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1007,Z5316,Z1007,Z1007⟩,⟨(R u109 Z1925 109),(R Z7006 u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2834 u120 120)⟩,⟨⟨(R Z294 u78 78),Z4620,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1183 87),Z5667,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2090,(R Z7425 u94 94),Z2090,Z2090⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u90 Z505 90),(R Z4909 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1410 u92 92),Z6044,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2306 45),(R Z7663 u118 118),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3462⟩,⟨⟨Z776,(R Z5092 u78 78),Z776,Z776⟩,⟨Z1621,(R Z6842 u92 92),Z1621,Z1621⟩,(R u49 Z2525 49),Z3716⟩⟩,⟨⟨⟨Z156,Z4252,Z156,Z156⟩,⟨(R Z1063 u23 23),Z5381,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1982,(R Z7183 u16 16),Z1982,Z1982⟩,(R u49 Z2904 49)⟩,⟨⟨Z335,(R Z4733 u78 78),Z335,Z335⟩,⟨Z1215,Z5729,Z1215,Z1215⟩,⟨Z2179,(R Z7464 u118 118),Z2179,Z2179⟩,Z3237⟩,⟨⟨Z559,Z4951,Z559,Z559⟩,⟨Z1468,Z6654,Z1468,Z1468⟩,⟨Z2329,(R Z7777 u94 94),Z2329,Z2329⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5152 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6889,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2591 49),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z958 u23 23),Z5212,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1819 107),Z6935,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2676 u120 120)⟩,⟨⟨Z190,Z4476,Z190,Z190⟩,⟨Z1105,Z5463,Z1105,Z1105⟩,⟨Z2050,(R Z7330 u16 16),Z2050,Z2050⟩,(R u43 Z3005 43)⟩,⟨⟨Z384,Z4802,Z384,Z384⟩,⟨(R Z1278 u26 26),Z5776,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2233 107),(R Z7574 u118 118),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3325⟩,⟨⟨(R u45 Z628 45),Z5018,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1578,(R Z6773 u16 16),Z1578,Z1578⟩,(R u109 (R u107 Z2421 107) 109),Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4040,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z994,Z5274,Z994,Z994⟩,⟨Z1882,Z6977,Z1882,Z1882⟩,Z2787⟩,⟨⟨Z256,Z4560,Z256,Z256⟩,⟨(R (R Z1143 u94 94) u118 118),Z5488,(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨(R u56 Z2066 56),Z7399,(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u64 Z3065 64)⟩,⟨⟨(R u1 Z414 1),Z4867,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,Z5840,Z1362,Z1362⟩,⟨(R u107 Z2270 107),(R Z7634 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3412⟩,⟨⟨(R Z746 u16 16),(R Z5058 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1607 87),Z6810,(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u113 Z2506 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4172 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1016,Z5321,Z1016,Z1016⟩,⟨Z1946,(R Z7073 u94 94),Z1946,Z1946⟩,(R u64 (R u56 Z2845 56) 64)⟩,⟨⟨(R Z298 u78 78),Z4652,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1187 87),Z5693,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2099 u120 120),Z7436,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u43 Z519 43),(R Z4920 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1419,(R Z6068 u94 94),Z1419,Z1419⟩,⟨(R u109 Z2313 109),(R Z7682 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩,⟨⟨Z811,(R Z5096 u78 78),Z811,Z811⟩,⟨(R u64 Z1638 64),(R Z6850 u94 94),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u49 Z2529 49),Z3733⟩⟩,⟨⟨⟨Z161,Z4304,Z161,Z161⟩,⟨(R Z1068 u23 23),Z5409,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z1993 u118 118),(R Z7262 u94 94),(R Z1993 u118 118),(R Z1993 u118 118)⟩,(R u113 Z2934 113)⟩,⟨⟨Z353,Z4746,Z353,Z353⟩,⟨(R u56 Z1220 56),Z5744,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2203,Z7493,Z2203,Z2203⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z586 u16 16),Z4957,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1479,Z6716,Z1479,Z1479⟩,⟨(R u45 Z2334 45),(R (R Z7783 u94 94) u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3553⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5162 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,(R Z6901 u16 16),Z1754,Z1754⟩,(R u113 Z2605 113),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z967 87),Z5219,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1841,Z6946,Z1841,Z1841⟩,(R Z2680 u120 120)⟩,⟨⟨(R u1 Z195 1),Z4504,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1109,Z5467,Z1109,Z1109⟩,⟨Z2054,(R (R Z7356 u16 16) u92 92),Z2054,Z2054⟩,(R u107 Z3031 107)⟩,⟨⟨Z390,Z4812,Z390,Z390⟩,⟨Z1306,Z5787,Z1306,Z1306⟩,⟨(R u107 Z2241 107),(R Z7589 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3357⟩,⟨⟨(R u109 Z659 109),Z5028,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1585,Z6781,Z1585,Z1585⟩,Z2479,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z998,Z5289,Z998,Z998⟩,⟨Z1887,Z6987,Z1887,Z1887⟩,(R u56 Z2793 56)⟩,⟨⟨Z263,Z4570,Z263,Z263⟩,⟨(R u87 Z1175 87),Z5496,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2076,Z7412,Z2076,Z2076⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z466,Z4889,Z466,Z466⟩,⟨Z1371,Z5851,Z1371,Z1371⟩,⟨(R u107 Z2274 107),(R Z7647 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3436⟩,⟨⟨Z750,(R Z5073 u78 78),Z750,Z750⟩,⟨Z1611,Z6821,Z1611,Z1611⟩,(R u113 Z2511 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4193,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,Z5353,Z1028,Z1028⟩,⟨Z1956,(R (R Z7141 u94 94) u118 118),Z1956,Z1956⟩,(R u56 Z2852 56)⟩,⟨⟨Z315,Z4676,Z315,Z315⟩,⟨(R u87 Z1191 87),Z5701,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7449 u92 92) u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R u126 (R (R Z3206 u94 94) u118 118) 126) u128 128)⟩,⟨⟨(R u107 Z545 107),Z4934,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1423,(R Z6316 u94 94),Z1423,Z1423⟩,⟨(R u109 Z2317 109),Z7707,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3495⟩,⟨⟨Z821,(R Z5130 u78 78),Z821,Z821⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z6857,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,(R u113 Z2550 113),Z3756⟩⟩,⟨⟨⟨Z173,Z4331,Z173,Z173⟩,⟨(R u87 Z1083 87),Z5444,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2009,(R (R Z7303 u16 16) u118 118),Z2009,Z2009⟩,(R (R Z2968 u26 26) u62 62)⟩,⟨⟨Z360,(R Z4756 u78 78),Z360,Z360⟩,⟨(R u87 Z1232 87),Z5756,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u43 Z2211 43),Z7507,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z590 u16 16),Z4961,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1516 u94 94),(R Z6722 u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2357 109),(R (R Z7791 u94 94) u118 118),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3575⟩,⟨⟨Z883,(R Z5177 u78 78),Z883,Z883⟩,⟨Z1773,Z6911,Z1773,Z1773⟩,(R u56 Z2640 56),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z980 87),Z5253,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1856,Z6960,Z1856,Z1856⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z221 65),Z4524,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1113,Z5475,Z1113,Z1113⟩,⟨Z2058,(R (R Z7364 u16 16) u94 94),Z2058,Z2058⟩,(R u107 Z3042 107)⟩,⟨⟨Z394,Z4851,Z394,Z394⟩,⟨(R u90 Z1353 90),Z5808,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2245 43),(R Z7599 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3376⟩,⟨⟨(R Z665 u78 78),Z5037,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1599,Z6794,Z1599,Z1599⟩,(R Z2485 u128 128),Z3653⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4110,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1003,Z5304,Z1003,Z1003⟩,⟨(R u45 Z1892 45),(R (R Z6997 u92 92) u118 118),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2830⟩,⟨⟨Z283,Z4586,Z283,Z283⟩,⟨(R u87 Z1179 87),Z5507,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2082,Z7418,Z2082,Z2082⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z484 u26 26),Z4897,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1399,Z5867,Z1399,Z1399⟩,⟨(R u107 Z2278 107),(R Z7654 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3454⟩,⟨⟨Z772,(R Z5085 u78 78),Z772,Z772⟩,⟨(R u87 Z1615 87),(R Z6830 u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2520 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1037 u92 92),Z5368,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1966,Z7164,Z1966,Z1966⟩,(R u64 (R u56 Z2858 56) 64)⟩,⟨⟨Z328,Z4698,Z328,Z328⟩,⟨(R u87 Z1197 87),Z5714,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2175,(R Z7456 u94 94),Z2175,Z2175⟩,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,⟨⟨(R u107 Z554 107),Z4942,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1433,(R Z6582 u94 94),Z1433,Z1433⟩,⟨(R u109 Z2325 109),(R (R (R Z7737 u92 92) u94 94) u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3503⟩,⟨⟨(R Z825 u78 78),(R Z5145 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z6871,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,(R u113 Z2557 113),Z3761⟩⟩,⟨⟨⟨Z179,Z4346,Z179,Z179⟩,⟨Z1097,Z5448,Z1097,Z1097⟩,⟨Z2021,(R Z7321 u16 16),Z2021,Z2021⟩,(R u126 Z2983 126)⟩,⟨⟨Z369,Z4769,Z369,Z369⟩,⟨Z1241,Z5763,Z1241,Z1241⟩,⟨(R u43 Z2216 43),(R Z7526 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨Z609,Z4999,Z609,Z609⟩,⟨Z1527,(R Z6732 u16 16),Z1527,Z1527⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7820,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3601⟩,⟨⟨(R Z908 u26 26),(R Z5184 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1780,(R Z6919 u16 16),Z1780,Z1780⟩,Z2648,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z5207,Z932,Z932⟩,⟨Z1807,Z6932,Z1807,Z1807⟩,Z2670⟩,⟨⟨Z187,Z4360,Z187,Z187⟩,⟨Z1102,Z5456,Z1102,Z1102⟩,⟨Z2047,(R Z7326 u16 16),Z2047,Z2047⟩,(R u126 (R u90 Z2990 90) 126)⟩,⟨⟨Z380,Z4796,Z380,Z380⟩,⟨Z1267,Z5771,Z1267,Z1267⟩,⟨(R u107 Z2228 107),(R Z7536 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3320⟩,⟨⟨(R Z617 u92 92),Z5011,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1572,Z6758,Z1572,Z1572⟩,(R u109 (R u107 Z2409 107) 109),Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4026,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z991,Z5263,Z991,Z991⟩,⟨Z1875,(R Z6972 u92 92),Z1875,Z1875⟩,(R u56 Z2747 56)⟩,⟨⟨(R u65 Z239 65),Z4552,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z5483,Z1127,Z1127⟩,⟨(R u56 Z2063 56),(R Z7380 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u64 Z3053 64)⟩,⟨⟨Z400,Z4862,Z400,Z400⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5829,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u43 Z2251 43),(R Z7608 u118 118),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3394⟩,⟨⟨(R Z695 u16 16),Z5048,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1604,(R Z6802 u118 118),Z1604,Z1604⟩,(R u49 Z2496 49),Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4148 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1008,Z5317,Z1008,Z1008⟩,⟨(R u109 Z1931 109),Z7009,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z295 u78 78),Z4632,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1184 87),Z5669,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2093,Z7426,Z2093,Z2093⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z507 u78 78),(R Z4913 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1411 u92 92),Z6054,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2308 45),Z7670,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3463⟩,⟨⟨Z808,(R Z5093 u78 78),Z808,Z808⟩,⟨Z1625,(R Z6843 u92 92),Z1625,Z1625⟩,(R u49 Z2526 49),Z3719⟩⟩,⟨⟨⟨Z158,Z4270,Z158,Z158⟩,⟨(R Z1064 u23 23),Z5387,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1984,(R Z7185 u16 16),Z1984,Z1984⟩,(R u113 Z2921 113)⟩,⟨⟨(R u87 Z336 87),Z4736,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1217 56),Z5738,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2195,(R Z7479 u118 118),Z2195,Z2195⟩,Z3250⟩,⟨⟨Z565,Z4954,Z565,Z565⟩,⟨Z1470,Z6713,Z1470,Z1470⟩,⟨(R u45 Z2330 45),(R (R Z7778 u94 94) u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5154 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6892 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2602 113),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z959 u23 23),Z5213,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1830 107),(R Z6936 u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R Z2677 u120 120)⟩,⟨⟨Z192,Z4488,Z192,Z192⟩,⟨Z1106,Z5464,Z1106,Z1106⟩,⟨Z2051,(R (R Z7334 u16 16) u94 94),Z2051,Z2051⟩,(R u43 Z3009 43)⟩,⟨⟨Z386,Z4803,Z386,Z386⟩,⟨(R u90 Z1281 90),Z5778,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2238 107),Z7583,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3328⟩,⟨⟨(R u45 Z631 45),Z5020,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1579,(R Z6776 u16 16),Z1579,Z1579⟩,Z2435,Z3620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4048,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,Z5276,Z995,Z995⟩,⟨Z1884,(R Z6978 u118 118),Z1884,Z1884⟩,(R u56 Z2789 56)⟩,⟨⟨Z258,Z4564,Z258,Z258⟩,⟨(R (R Z1145 u94 94) u118 118),Z5491,(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z2067,(R Z7402 u94 94),Z2067,Z2067⟩,Z3067⟩,⟨⟨(R u65 Z440 65),Z4873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1365,Z5842,Z1365,Z1365⟩,⟨(R u107 Z2271 107),Z7638,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3432⟩,⟨⟨(R Z747 u16 16),(R Z5061 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,Z6812,Z1608,Z1608⟩,(R u113 Z2507 113),Z3679⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4178 u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1019,Z5322,Z1019,Z1019⟩,⟨Z1950,(R Z7078 u118 118),Z1950,Z1950⟩,(R u64 (R u56 Z2848 56) 64)⟩,⟨⟨(R Z299 u78 78),Z4656,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1188 87),Z5695,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2100 u120 120),Z7439,(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z522 43),Z4922,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1420,(R Z6086 u118 118),Z1420,Z1420⟩,⟨(R u109 Z2314 109),(R Z7689 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩,⟨⟨Z812,(R Z5097 u78 78),Z812,Z812⟩,⟨(R u64 Z1640 64),(R Z6851 u94 94),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u49 Z2530 49),Z3735⟩⟩,⟨⟨⟨Z164,Z4326,Z164,Z164⟩,⟨(R u87 Z1070 87),Z5411,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R Z1994 u118 118),Z7266,(R Z1994 u118 118),(R Z1994 u118 118)⟩,(R u113 Z2937 113)⟩,⟨⟨Z354,Z4748,Z354,Z354⟩,⟨(R u56 Z1221 56),Z5746,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2204,(R Z7497 u118 118),Z2204,Z2204⟩,Z3263⟩,⟨⟨(R Z587 u16 16),Z4958,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1513 u94 94),Z6718,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2336 45),(R Z7784 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3555⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z6904,Z1755,Z1755⟩,(R u113 Z2616 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z968 87),Z5221,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1847,(R Z6950 u94 94),Z1847,Z1847⟩,(R u49 Z2688 49)⟩,⟨⟨(R u1 Z200 1),Z4512,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1110,Z5468,Z1110,Z1110⟩,⟨(R u56 Z2055 56),(R (R Z7357 u16 16) u92 92),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u107 Z3033 107)⟩,⟨⟨Z391,Z4839,Z391,Z391⟩,⟨(R u90 Z1341 90),Z5796,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2242,(R (R Z7593 u92 92) u118 118),Z2242,Z2242⟩,Z3359⟩,⟨⟨(R u109 Z660 109),Z5031,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1588,(R Z6784 u94 94),Z1588,Z1588⟩,(R Z2482 u128 128),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z999,Z5298,Z999,Z999⟩,⟨Z1888,(R Z6988 u118 118),Z1888,Z1888⟩,(R u56 Z2795 56)⟩,⟨⟨Z267,Z4572,Z267,Z267⟩,⟨(R u87 Z1176 87),Z5498,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2077,(R Z7413 u92 92),Z2077,Z2077⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z472,Z4891,Z472,Z472⟩,⟨Z1383,Z5854,Z1383,Z1383⟩,⟨(R u107 Z2275 107),(R (R Z7648 u92 92) u118 118),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3439⟩,⟨⟨Z752,(R Z5078 u78 78),Z752,Z752⟩,⟨(R u87 Z1612 87),Z6823,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2513 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4194,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,Z5354,Z1031,Z1031⟩,⟨Z1962,Z7146,Z1962,Z1962⟩,(R u64 (R u56 Z2854 56) 64)⟩,⟨⟨Z318,Z4682,Z318,Z318⟩,⟨(R u87 Z1192 87),Z5706,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7453 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩,⟨⟨(R u107 Z547 107),Z4936,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1430,(R Z6336 u118 118),Z1430,Z1430⟩,⟨(R u109 Z2320 109),(R Z7708 u118 118),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3498⟩,⟨⟨Z822,(R Z5137 u78 78),Z822,Z822⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z6863,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,(R u113 Z2551 113),Z3758⟩⟩,⟨⟨⟨Z176,Z4332,Z176,Z176⟩,⟨Z1093,Z5445,Z1093,Z1093⟩,⟨Z2017,(R Z7307 u16 16),Z2017,Z2017⟩,(R (R Z2972 u26 26) u62 62)⟩,⟨⟨Z363,(R Z4757 u78 78),Z363,Z363⟩,⟨(R u87 Z1233 87),Z5758,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u43 Z2212 43),(R Z7512 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨(R Z591 u16 16),Z4963,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1517 u94 94),Z6723,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7794 u94 94),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3585⟩,⟨⟨(R Z905 u26 26),(R Z5178 u78 78),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1774,(R Z6913 u118 118),Z1774,Z1774⟩,(R u56 Z2645 56),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z982,Z5255,Z982,Z982⟩,⟨Z1858,(R Z6961 u92 92),Z1858,Z1858⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z225 65),Z4528,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,Z5476,Z1114,Z1114⟩,⟨(R u56 Z2059 56),(R (R Z7365 u16 16) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u107 Z3044 107)⟩,⟨⟨Z395,Z4854,Z395,Z395⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5815,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2246 43),(R Z7600 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3378⟩,⟨⟨Z688,Z5039,Z688,Z688⟩,⟨(R u87 Z1600 87),(R Z6796 u92 92),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R Z2486 u128 128),Z3654⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4112,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1004,Z5306,Z1004,Z1004⟩,⟨Z1913,(R Z7001 u94 94),Z1913,Z1913⟩,(R u87 Z2831 87)⟩,⟨⟨Z286,Z4588,Z286,Z286⟩,⟨(R u87 Z1180 87),Z5658,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2084,(R Z7419 u118 118),Z2084,Z2084⟩,Z3105⟩,⟨⟨(R u90 Z488 90),Z4902,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1407 u92 92),Z6006,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2297 45),(R Z7655 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3455⟩,⟨⟨Z773,(R Z5087 u78 78),Z773,Z773⟩,⟨(R u87 Z1616 87),Z6833,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2521 113),Z3710⟩⟩,⟨⟨⟨Z139,Z4216,Z139,Z139⟩,⟨Z1038,Z5376,Z1038,Z1038⟩,⟨Z1967,(R Z7175 u16 16),Z1967,Z1967⟩,(R u64 (R u56 Z2860 56) 64)⟩,⟨⟨Z330,Z4700,Z330,Z330⟩,⟨(R u87 Z1200 87),Z5716,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2176,(R (R Z7457 u94 94) u118 118),Z2176,Z2176⟩,Z3211⟩,⟨⟨(R u107 Z556 107),Z4943,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1435 u26 26),(R Z6584 u94 94),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2326 109),(R Z7748 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3505⟩,⟨⟨(R Z826 u78 78),(R Z5147 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6872,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2558 113),Z3763⟩⟩,⟨⟨⟨Z183,Z4348,Z183,Z183⟩,⟨Z1098,Z5449,Z1098,Z1098⟩,⟨Z2038,(R (R Z7322 u16 16) u92 92),Z2038,Z2038⟩,(R u126 Z2984 126)⟩,⟨⟨Z372,Z4781,Z372,Z372⟩,⟨Z1244,Z5765,Z1244,Z1244⟩,⟨(R u43 Z2222 43),(R (R Z7527 u92 92) u118 118),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R Z612 u92 92),Z5001,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1533,Z6736,Z1533,Z1533⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7821,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3602⟩,⟨⟨(R u90 Z920 90),(R Z5186 u78 78),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1781,(R (R Z6922 u16 16) u92 92),Z1781,Z1781⟩,Z2652,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22017 ok22017)
