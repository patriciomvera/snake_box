import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s39539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 9445588747533616136242) (lf 57349)) (node (lf 6509797393) (lf 86871082516496) (lf 6509797393) (lf 6509797393)) (node (lf 69823216705591) (lf 846754800841752590) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892581) (lf 7231889365801174908940) (lf 1892581) (lf 1892581))) (node (node (lf 79791760605864921497911300) (lf 3309875) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 94565516541980) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638012103) (lf 1004399485335765034) (lf 15638012103) (lf 15638012103)) (node (lf 8255299691) (lf 6493992585651732906004) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593097067841052678) (lf 3473761) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 62125695672337) (lf 15033172008) (lf 62125695672337) (lf 62125695672337)) (node (lf 113263389507728) (lf 116011630952516) (lf 113263389507728) (lf 113263389507728)) (node (lf 68727329169461) (lf 6567833613938326896676) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954846693886673028) (lf 1335324) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307581975) (lf 123158993305676) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777817) (lf 6936768480020026228744) (lf 1777817) (lf 1777817)) (node (lf 70926889558077) (lf 9445831935316424818726) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1335443) (lf 3277077) (lf 8781532987974186729532) (lf 1335443)) (node (lf 99517413499013) (lf 9371873810140984098832) (lf 99517413499013) (lf 99517413499013)) (node (lf 614467) (lf 1004407180440879124) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 801717706734059532) (lf 1876069) (lf 1876069))) (node (node (lf 900803498022609028) (lf 3326269) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403915789) (lf 16912449564) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 950363986791481392) (lf 5302214667) (lf 5302214667)) (node (lf 62129722466349) (lf 6936768486617095995412) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1187857) (lf 3342701) (lf 1187857) (lf 1187857)) (node (lf 92484965266054652776169490) (lf 11543642156) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311307415701) (lf 1153052360651571310) (lf 119311307415701) (lf 119311307415701)) (node (lf 9298262528114529304756) (lf 8560136017098110894116) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12282224791) (lf 1008913529518686238) (lf 12282224791) (lf 12282224791)) (node (lf 12215287960) (lf 16912449648) (lf 12215287960) (lf 12215287960)) (node (lf 2056415) (lf 9002857859474782650376) (lf 2056415) (lf 2056415)) (node (lf 1153060609606975708) (lf 9445579735936314867754) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 9445831948510564352062) (lf 11074084997)) (node (lf 15503646887) (lf 116558433779736) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167502018) (lf 950362886474530852) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 9003056020057410568204) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3293515) (lf 42333143965709) (lf 42333143965709)) (node (lf 846773498580123788) (lf 139646433361948) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100344827939107644646129676) (lf 950367285460631602) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718439) (lf 9445588731040941719572) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731956873) (lf 3187075) (lf 9731956873) (lf 9731956873)) (node (lf 64324987412501) (lf 139650057355316) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 9445372551661757775880) (lf 974871) (lf 974871)) (node (lf 2105591) (lf 1098968476817391652) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 13691805772) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 950363984107126792) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 6936615359831718608908) (lf 6241820701) (lf 6241820701)) (node (lf 141304358985919) (lf 8781451916583824146480) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 11208302727) (lf 11208302727)) (node (lf 10994520700901422022666) (lf 86868935032860) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893165191) (lf 1153044111160246308) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 8560090969007209201678) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 3490133) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819193999) (lf 138549069316126) (lf 12819193999) (lf 12819193999)) (node (lf 16040714439) (lf 1071972722408276028) (lf 16040714439) (lf 16040714439)) (node (lf 13577380161132323209264) (lf 7010510435711887654948) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 46732801122323) (lf 878285499884830736) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702322573461) (lf 116560715481146) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002143725928598) (lf 738665112927502344) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833459) (lf 9445534697741017825318) (lf 8523833459) (lf 8523833459))) (node (node (lf 4228112399) (lf 1135019269370642508) (lf 4228112399) (lf 4228112399)) (node (lf 68723570810925) (lf 950357387305697292) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089183) (lf 6936714439023520940044) (lf 2089183) (lf 2089183)) (node (lf 17249067261) (lf 1044931877821808688) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1044932977333436466) (lf 1106053)) (node (lf 352291) (lf 98965710602256) (lf 352291) (lf 352291)) (node (lf 12819325111) (lf 1044951121556996110) (lf 12819325111) (lf 12819325111)) (node (lf 1876131) (lf 9002776796880513089548) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432583) (lf 3359031) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964965) (lf 12214255644) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638012101) (lf 1004407181917274154) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 738671709997269012) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731956871) (lf 3228003) (lf 9731956871) (lf 9731956871)) (node (lf 11216124826914660876304) (lf 954873077803057192) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 696403) (lf 127557509677160) (lf 696403) (lf 696403)) (node (lf 16980549875) (lf 8560081973902582349860) (lf 16980549875) (lf 16980549875))) (node (node (lf 954862087250813060) (lf 112163272884252) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819292339) (lf 116562057658446) (lf 12819292339) (lf 12819292339)) (node (lf 680011) (lf 9002803816279254106120) (lf 680011) (lf 680011)) (node (lf 114852675792889672658419804) (lf 7231916403891613597738) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 872488965) (lf 3424537) (lf 9003056046445689634876) (lf 872488965)) (node (lf 1026919682631049378) (lf 83570400133144) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 1071972719723921428) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 8560136003903971360780) (lf 7047258149) (lf 7047258149))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 103915728511147) (lf 1135017065582231580) (lf 103915728511147) (lf 103915728511147)) (node (lf 13758980235) (lf 1044957720908464176) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 6936777493816350752788) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1140973577) (lf 3375473) (lf 1140973577) (lf 1140973577)) (node (lf 133603213615283) (lf 7822338316140471222316) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002018649834406084) (lf 5239505895649074839560) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023667) (lf 9445579732637779984420) (lf 2023667) (lf 2023667))) (node (node (lf 1677893641) (lf 13087637548) (lf 1677893641) (lf 1677893641)) (node (lf 33539064487979) (lf 950336496316022792) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728667) (lf 9445588724443871952904) (lf 1728667) (lf 1728667)) (node (lf 1139548161054572732) (lf 9445615764733333897258) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 1153029265337188420) (lf 13221601413)) (node (lf 22542605918217) (lf 139648178307096) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172895966150788) (lf 950367284521107492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047274535) (lf 1152998479011610636) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3457357) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243179) (lf 1008893184392364062) (lf 12819243179) (lf 12819243179)) (node (lf 112713566560397) (lf 1098994319501459506) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 1044916484659019796) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11879456909) (lf 3416479) (lf 11879456909) (lf 11879456909)) (node (lf 64324987297813) (lf 102266795671606) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777863) (lf 7010429355525432049672) (lf 1777863) (lf 1777863)) (node (lf 2105589) (lf 6494019617145101828134) (lf 2105589) (lf 2105589))) (node (node (lf 12550660251) (lf 15033172003) (lf 12550660251) (lf 12550660251)) (node (lf 9224227824150620029082) (lf 1044957718224109576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305045) (lf 6051198665889813790732) (lf 15101305045) (lf 15101305045)) (node (lf 140204578824383) (lf 7231970450385677025328) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380117200906) (lf 327708) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 40136939708425) (lf 1004406082137194534) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129454227497) (lf 846754802519474190) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7527046280383705464964) (lf 3473751) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583335) (lf 11543085096) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092016033906830) (lf 1153037515701092412) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 9002758795676143108132) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 878304191582781456) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148056213) (lf 139650460008506) (lf 12148056213) (lf 12148056213)) (node (lf 6510288969) (lf 6272640657369000624136) (lf 6510288969) (lf 6510288969)) (node (lf 16980599027) (lf 846767996659007526) (lf 16980599027) (lf 16980599027))) (node (node (lf 999903581552459926) (lf 684626310076760080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11658900734477227950124) (lf 950367282910494732) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 17248821465) (lf 8781388846397831544844) (lf 17248821465) (lf 17248821465)) (node (lf 141304291885280) (lf 1071953475720282160) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1153019369732538418) (lf 1597573)) (node (lf 1400995) (lf 109960827043856) (lf 1400995) (lf 1400995)) (node (lf 17114325179) (lf 950349691261059092) (lf 17114325179) (lf 17114325179)) (node (lf 1892515) (lf 7231916387398939181068) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 3391803) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538393350181) (lf 954865381221548060) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 122606955888682) (lf 15638143177) (lf 15638143177)) (node (lf 1126030764498567338) (lf 7010510426915794632724) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892722831) (lf 3211625) (lf 13892722831) (lf 13892722831)) (node (lf 11879686289) (lf 100067101294636) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 1153049062116687976) (lf 1728659) (lf 1728659)) (node (lf 16980549845) (lf 6936777502612443775012) (lf 16980549845) (lf 16980549845))) (node (node (lf 3691175943) (lf 13087146012) (lf 3691175943) (lf 3691175943)) (node (lf 12819292327) (lf 139651802185806) (lf 12819292327) (lf 12819292327)) (node (lf 1007643) (lf 801715507710803976) (lf 1007643) (lf 1007643)) (node (lf 114852565098911132447113276) (lf 9002803834970951778346) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1409392645) (lf 3391773) (lf 1153024867290677308) (lf 1409392645)) (node (lf 1368103) (lf 1008889885857480728) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 950350791846445092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 9445579719443640451084) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3293509) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 1135019264605519900) (lf 103915460059277) (lf 103915460059277)) (node (lf 59928551710789) (lf 1098994319367241776) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856897103) (lf 9002812830075578630164) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 26939175837705) (lf 3482023) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929061900174174208146) (lf 8264979113515059462196) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002017000365523092) (lf 6493884492663606050824) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 9445588739837034741796) (lf 17114783987) (lf 17114783987))) (node (node (lf 10268893321) (lf 12080930868) (lf 10268893321) (lf 10268893321)) (node (lf 94905178115550791936065562) (lf 950349690455752712) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956932425629850) (lf 9003056017858387312648) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70927023726655) (lf 1071950177185398826) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 1153049056546488424) (lf 7231862348606289805445)) (node (lf 57727112241161) (lf 86864103194652) (lf 57727112241161) (lf 57727112241161)) (node (lf 4899528711) (lf 122606553235492) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 8560027918612425900046) (lf 16040927463) (lf 16040927463))) (node (node (lf 81000834017453136398098442) (lf 3440975) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879637135) (lf 100066161770526) (lf 11879637135) (lf 11879637135)) (node (lf 990904631520952460) (lf 1004407183125233724) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913457) (lf 1098959680724369428) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422724115) (lf 3539325) (lf 3422724115) (lf 3422724115)) (node (lf 12685058227) (lf 116560447045686) (lf 12685058227) (lf 12685058227)) (node (lf 2023635) (lf 9445399573259522048008) (lf 2023635) (lf 2023635)) (node (lf 2105577) (lf 6936768496512700645414) (lf 2105577) (lf 2105577))) (node (node (lf 15944730714125) (lf 1335408) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548349) (lf 1153037512211431432) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 6936642381429482881036) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099197104318) (lf 9002857881465015205936) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1122313) (lf 3178801) (lf 1122313) (lf 1122313)) (node (lf 102815948431499) (lf 7516520476) (lf 102815948431499) (lf 102815948431499)) (node (lf 57730333745161) (lf 1044951123167608870) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807456308923179341512744) (lf 8560172033800502018062) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 1071961176731369638) (lf 12214255656) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15101190345) (lf 1044957721847988286) (lf 15101190345) (lf 15101190345)) (node (lf 16577880243) (lf 6936741473815424745508) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237060) (lf 1008913528579162128) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702859460773) (lf 113263120072776) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564368585) (lf 8560036922513145774088) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 8560145025396877279270) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080612377) (lf 774698303697944592) (lf 2080612377) (lf 2080612377)) (node (lf 139100906021037) (lf 122604942622732) (lf 139100906021037) (lf 139100906021037)) (node (lf 942181) (lf 6494001588452941152268) (lf 942181) (lf 942181)) (node (lf 3227907) (lf 9445831940813982957616) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3457297) (lf 855787290541670460) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 123154966773776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551833759) (lf 950356288330924052) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990851) (lf 9002803818478277361676) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 3178813) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59927477755949) (lf 13825064988) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262138234951729288) (lf 1153044111562899498) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722662989) (lf 6936741465019331723284) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113810124955783) (lf 3178861) (lf 113810124955783) (lf 113810124955783)) (node (lf 30240126951443) (lf 112161729380396) (lf 30240126951443) (lf 30240126951443)) (node (lf 102762974726248130400632900) (lf 134155384815724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443416757) (lf 9002812838871671652388) (lf 16443416757) (lf 16443416757))) (node (node (lf 12282175639) (lf 10603487262) (lf 12282175639) (lf 12282175639)) (node (lf 12282405017) (lf 139652204838996) (lf 12282405017) (lf 12282405017)) (node (lf 1810635) (lf 7231970428395444469768) (lf 1810635) (lf 1810635)) (node (lf 141304224719069) (lf 7010609518202224869418) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 8781695118660283990078) (lf 4630683653)) (node (lf 10847144904496058220550) (lf 102264782405656) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377215173) (lf 950356289404665892) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241477) (lf 882782500026875916) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3424585) (lf 13624500363) (lf 13624500363)) (node (lf 103915460010125) (lf 1135023662652096540) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124504285601153092) (lf 950362887414054962) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13503584177088541573222) (lf 846758101054357524) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 79724190736521) (lf 3277173) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661834773) (lf 116560312827956) (lf 33538661834773) (lf 33538661834773)) (node (lf 680007) (lf 9445363544462503018504) (lf 680007) (lf 680007)) (node (lf 17249001717) (lf 8781695104366632828964) (lf 17249001717) (lf 17249001717))) (node (node (lf 14563877001) (lf 12483584058) (lf 14563877001) (lf 14563877001)) (node (lf 103916399648939) (lf 950352988990685192) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 9445804897225986129928) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711701987074490430) (lf 9445831937515448074282) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 2617368583) (lf 3309863) (lf 1153052355081388140) (lf 2617368583)) (node (lf 57727649128457) (lf 900806791724777500) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 1099000915631702052) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 6936768483318561112078) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787531) (lf 3375445) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040468623) (lf 113260301500446) (lf 16040468623) (lf 16040468623)) (node (lf 12322920488879339946054) (lf 103361341448252) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 70926084186161) (lf 6272640672762163413028) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12013723795) (lf 3441023) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 139650191573046) (lf 103915996995749) (lf 103915996995749)) (node (lf 1826967) (lf 6567779555349635563528) (lf 1826967) (lf 1826967)) (node (lf 2056315) (lf 6936777503711955402790) (lf 2056315) (lf 2056315))) (node (node (lf 4093878285) (lf 16913031292) (lf 4093878285) (lf 4093878285)) (node (lf 33539064438813) (lf 1004392886252634124) (lf 33539064438813) (lf 33539064438813)) (node (lf 1040479) (lf 6125057699778824273932) (lf 1040479) (lf 1040479)) (node (lf 70927023841393) (lf 8781505959779352690736) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 40134926016521) (lf 3326257) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633913990596238000266) (lf 11543085084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101532535098123517960) (lf 1098994318696153126) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1925227) (lf 1098956382189486094) (lf 1925227) (lf 1925227))) (node (node (lf 43432789794823) (lf 3318163) (lf 43432789794823) (lf 43432789794823)) (node (lf 1071961176328683662) (lf 13422362664) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 13758963857) (lf 1099000917376532542) (lf 13758963857) (lf 13758963857)) (node (lf 68727329415253) (lf 765702103854563364) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117108257235077) (lf 13087473688) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 138551887888456) (lf 1499191) (lf 1499191)) (node (lf 1843417) (lf 6494019600652427411464) (lf 1843417) (lf 1843417)) (node (lf 9372081034555501134010) (lf 9003056034351061729318) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 6509813785) (lf 79172353622032) (lf 6509813785) (lf 6509813785)) (node (lf 138551150198956) (lf 950349690858405902) (lf 138551150198956) (lf 138551150198956)) (node (lf 843843) (lf 6494019602851450667020) (lf 843843) (lf 843843)) (node (lf 3350935) (lf 9002857882564526833714) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90119) (lf 3326217) (lf 8560172053591711318066) (lf 90119)) (node (lf 6509764625) (lf 9664004112) (lf 6509764625) (lf 6509764625)) (node (lf 69823216705567) (lf 950362884998135822) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 8560054939110678544396) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605869319544422404) (lf 3375413) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 1144008871808172060) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512009) (lf 950357389318963242) (lf 13490512009) (lf 13490512009)) (node (lf 7449960491) (lf 6567779561946705330196) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365067) (lf 3490145) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695639569) (lf 917544) (lf 62125695639569) (lf 62125695639569)) (node (lf 123159128408208) (lf 1071972722945146948) (lf 123159128408208) (lf 123159128408208)) (node (lf 13724936101522781798452) (lf 6936768495413189017636) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 954862087250813074) (lf 548892) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578646) (lf 13691125836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761931) (lf 7010555456314998652936) (lf 761931) (lf 761931)) (node (lf 70926889492541) (lf 6567833617236861780010) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1597587) (lf 3293461) (lf 9445615774628938547260) (lf 1597587)) (node (lf 125906229502117) (lf 1143993478645940240) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 950367283447365652) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 9445534683447366664204) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3162431) (lf 1138699) (lf 1138699)) (node (lf 59927477723149) (lf 17046683676) (lf 59927477723149) (lf 59927477723149)) (node (lf 99740291179273090748661770) (lf 1004407182319927344) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 792714905525813268) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9346855575561) (lf 3162479) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 138550008840236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 1153052361456877678) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 846766897147379748) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 98966985670696) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 17046683760) (lf 1531963) (lf 1531963)) (node (lf 1826971) (lf 9445579717244617195528) (lf 1826971) (lf 1826971)) (node (lf 1153060609606975676) (lf 855777394937020458) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 1044942872938086468) (lf 13221568645)) (node (lf 15503515783) (lf 123155503644696) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 1004406082002976804) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1099005867796758692) (lf 9445777877827245113356) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 42334217707533) (lf 3375437) (lf 42334217707533) (lf 42334217707533)) (node (lf 846771849111306380) (lf 819741997224230942) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601103884) (lf 1044951123972915250) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040911055) (lf 8560172037099036901396) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456911) (lf 3219847) (lf 11879456911) (lf 11879456911)) (node (lf 33538661720085) (lf 7822338320538517733428) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038938879508502) (lf 6051198663690790535176) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023657) (lf 1153011673151143972) (lf 2023657) (lf 2023657))) (node (node (lf 3959676955) (lf 13825761358) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 1004407179635572744) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369933) (lf 8559928838321111941132) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 9002812845468741419056) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380184383522) (lf 1134993975837704220) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15503777927) (lf 950352991003951142) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 801718806245687310) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835717) (lf 3539285) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040583339) (lf 139648580960286) (lf 16040583339) (lf 16040583339)) (node (lf 13893165199) (lf 1098994320172548156) (lf 13893165199) (lf 13893165199)) (node (lf 13577380161132188991536) (lf 8560036937906308562980) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 29139004497941) (lf 79169333723152) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685058213) (lf 123157785346106) (lf 12685058213) (lf 12685058213)) (node (lf 6510288981) (lf 8781388844198808289288) (lf 6510288981) (lf 6510288981)) (node (lf 8523833451) (lf 7010609516003201613862) (lf 8523833451) (lf 8523833451))) (node (node (lf 86441664369572064459407374) (lf 1008922877850550356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 68723570810909) (lf 950362884863918092) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826975) (lf 7010501415318493364236) (lf 1826975) (lf 1826975)) (node (lf 141304359002337) (lf 8781695110963702595632) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 8781695112063214223410) (lf 1138821)) (node (lf 417827) (lf 810727105280507920) (lf 417827) (lf 417827)) (node (lf 105015911309471) (lf 1071972719321268238) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925351) (lf 9445498654650347634700) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3408183) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538124898317) (lf 918834384642424860) (lf 33538124898317) (lf 33538124898317)) (node (lf 13490495625) (lf 950367284923760682) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 9002749779680795328532) (lf 16040943787) (lf 16040943787))) (node (node (lf 113809185431687) (lf 3309923) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369155862660481040) (lf 954875276826345512) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1745107) (lf 127558314983528) (lf 1745107) (lf 1745107)) (node (lf 16443662549) (lf 792723701618835492) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 116559171977244) (lf 1237015) (lf 1237015)) (node (lf 12282388647) (lf 123159127523406) (lf 12282388647) (lf 12282388647)) (node (lf 1007699) (lf 9445525674049088651272) (lf 1007699) (lf 1007699)) (node (lf 114852675792889672658419772) (lf 8560081977201117233194) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409359877) (lf 3473689) (lf 9445777904215524180028) (lf 1409359877)) (node (lf 1026915284114751620) (lf 711652306692849688) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 1098994317488193556) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 846753703007846412) (lf 7852630117) (lf 7852630117))) (node (node (lf 5033517067) (lf 3195205) (lf 5033517067) (lf 5033517067)) (node (lf 97318390292621) (lf 954875276826345500) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 116010288775216) (lf 15772278987) (lf 15772278987)) (node (lf 110016824881924623227781164) (lf 7010564470111323176980) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 26939175854089) (lf 3408241) (lf 26939175854089) (lf 26939175854089)) (node (lf 6863008549520194945170) (lf 9371864818334892130348) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8117540287063797563540) (lf 6051162634893771505672) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089207) (lf 8560145024297365651492) (lf 2089207) (lf 2089207))) (node (node (lf 10330573011789929414664) (lf 918841537910636588) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 1004379691844468744) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056395) (lf 882780301003620360) (lf 2056395) (lf 2056395)) (node (lf 1153060609204125884) (lf 1044928579286925354) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 9445831951809099235396) (lf 11074183301)) (node (lf 57727112241189) (lf 7822320290746845429784) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 1044951123033391140) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 9445804899425009385484) (lf 7449927719) (lf 7449927719))) (node (node (lf 80999653353768227677749252) (lf 3490125) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879669903) (lf 94568603549726) (lf 11879669903) (lf 11879669903)) (node (lf 14832738501) (lf 1153037515030003762) (lf 14832738501) (lf 14832738501)) (node (lf 70926084202605) (lf 8781695095570539806740) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (node (lf 11363464594523139899412) (lf 109963377180726) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 2023641) (lf 8559955857719852957704) (lf 2023641) (lf 2023641)) (node (lf 16443580633) (lf 6936741474914936373286) (lf 16443580633) (lf 16443580633))) (node (node (lf 12550627475) (lf 15033720928) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 116007604420616) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305037) (lf 6124985642184786214924) (lf 15101305037) (lf 15101305037)) (node (lf 140204310388927) (lf 8560136023695180660784) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 11208417415) (lf 11208417415)) (node (lf 12550774955) (lf 112155286634524) (lf 12550774955) (lf 12550774955)) (node (lf 57729259986953) (lf 950363986120392742) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 8781496933888400261134) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891648401546) (lf 3490135) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040386703) (lf 12080021544) (lf 16040386703) (lf 16040386703)) (node (lf 13893214409) (lf 1153024867290570812) (lf 13893214409) (lf 13893214409)) (node (lf 16577896691) (lf 9445480653445977653284) (lf 16577896691) (lf 16577896691))) (node (node (lf 83417800140907063963435012) (lf 10939924496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16443154597) (lf 9298113878533520130106) (lf 16443154597) (lf 16443154597)) (node (lf 6510288921) (lf 6494001586253917896712) (lf 6510288921) (lf 6510288921)) (node (lf 16980599019) (lf 8781496947082539794470) (lf 16980599019) (lf 16980599019))) (node (node (lf 999903581552459918) (lf 83572547584016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11658900734476825231388) (lf 1044951121422778380) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1153045214564942040) (lf 9002749775282748817420) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 1098975073887158320) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3211535) (lf 9445831941913494585394) (lf 1138823)) (node (lf 1466531) (lf 112159850332176) (lf 1466531) (lf 1466531)) (node (lf 140200551866527) (lf 1004392886789505044) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990891) (lf 8560081960708442816524) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370117) (lf 3440955) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055082509) (lf 102262098051100) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270217) (lf 1071972721200316458) (lf 14564270217) (lf 14564270217)) (node (lf 68727060930667) (lf 8560036929110215540756) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10671480971) (lf 3228009) (lf 10671480971) (lf 10671480971)) (node (lf 11879678096) (lf 102266124582956) (lf 11879678096) (lf 11879678096)) (node (lf 1744981) (lf 1153049062921994344) (lf 1744981) (lf 1744981)) (node (lf 16980549813) (lf 7010564478907416199204) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893331) (lf 138546787147804) (lf 10268893331) (lf 10268893331)) (node (lf 12282290327) (lf 123159530176596) (lf 12282290327) (lf 12282290327)) (node (lf 104576584825608356753915930) (lf 9002812823478508863496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792886373586534460) (lf 9445525692740786323498) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483134469) (lf 3440925) (lf 9445804925813288452156) (lf 2483134469)) (node (lf 56628540153895) (lf 94568200896536) (lf 56628540153895) (lf 56628540153895)) (node (lf 97926681115943859833552900) (lf 1004393987374891044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 8560145011103226118156) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3342661) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 1144026463994478620) (lf 103915728511141) (lf 103915728511141)) (node (lf 42336231399437) (lf 1153037514895786032) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574799) (lf 9445534687845413175316) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473613) (lf 3506545) (lf 3288473613) (lf 3288473613)) (node (lf 8929061901273685835922) (lf 109963242962996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729171) (lf 6936606350433440595976) (lf 729171) (lf 729171)) (node (lf 17114783975) (lf 8560172045895129923620) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876937) (lf 13087703092) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124557991190806554) (lf 1004392885984198664) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810525) (lf 9445777875628221857800) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747998) (lf 1098971775352274986) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1105927) (lf 3162407) (lf 9445804950002544263272) (lf 1105927)) (node (lf 26940786647049) (lf 774706000279355420) (lf 26940786647049) (lf 26940786647049)) (node (lf 6912860231) (lf 1071972720797663268) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 738668411462385678) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000834017453136196747268) (lf 3457359) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040468647) (lf 102265185058846) (lf 16040468647) (lf 16040468647)) (node (lf 1695823) (lf 950367286131720252) (lf 1695823) (lf 1695823)) (node (lf 70926084202545) (lf 1153002877058121748) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (node (lf 12148170917) (lf 123157516910646) (lf 12148170917) (lf 12148170917)) (node (lf 1728663) (lf 6125057697579801018376) (lf 1728663) (lf 1728663)) (node (lf 2105561) (lf 8560081975002093977638) (lf 2105561) (lf 2105561))) (node (node (lf 33537051025421) (lf 917571) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504365) (lf 1153044109281198088) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 8559955859918876213260) (lf 16980353229) (lf 16980353229)) (node (lf 9445881518900173848766) (lf 9445579739234849751088) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 40133315338247) (lf 3211569) (lf 40133315338247) (lf 40133315338247)) (node (lf 129205167038635) (lf 138546786926620) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101532535098123534404) (lf 1044957720237375526) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638257865) (lf 1044913186124136462) (lf 15638257865) (lf 15638257865))) (node (node (lf 43431850270731) (lf 3473755) (lf 43431850270731) (lf 43431850270731)) (node (lf 1071953479747289230) (lf 1008906378532012072) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 13893181585) (lf 116011228299326) (lf 13893181585) (lf 13893181585)) (node (lf 16846315699) (lf 7010528450110397169700) (lf 16846315699) (lf 16846315699))) (node (node (lf 99516071190675) (lf 10200834072) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 116561655005256) (lf 134702859460757) (lf 134702859460757)) (node (lf 1777877) (lf 747672312182259720) (lf 1777877) (lf 1777877)) (node (lf 17114816699) (lf 855775195913764902) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080612369) (lf 9663905808) (lf 2080612369) (lf 2080612369)) (node (lf 139100905971885) (lf 1098994316951322636) (lf 139100905971885) (lf 139100905971885)) (node (lf 827459) (lf 6936723446222775697420) (lf 827459) (lf 827459)) (node (lf 3252619) (lf 7010609522600271380530) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204363) (lf 3522833) (lf 9445588753031174275132) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 9664593936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 950357387842568212) (lf 17114325151) (lf 17114325151)) (node (lf 1990819) (lf 9445525676248111906828) (lf 1990819) (lf 1990819))) (node (node (lf 900799099506311300) (lf 3244349) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416781) (lf 14227767324) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 950357389721616432) (lf 1663051) (lf 1663051)) (node (lf 62129722662957) (lf 765693307761541140) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 13892706439) (lf 3195245) (lf 13892706439) (lf 13892706439)) (node (lf 63225610018867) (lf 113261241024556) (lf 63225610018867) (lf 63225610018867)) (node (lf 102762089264516544363790356) (lf 140751649374316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 9445534696641506197540) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 1499317) (lf 15033303136) (lf 1499317) (lf 1499317)) (node (lf 2056413) (lf 8560136001704948105224) (lf 2056413) (lf 2056413)) (node (lf 141304224719037) (lf 8560136020396645777450) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 9003056047545201262654) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 109961363914776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 1004399484933111844) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241445) (lf 9445615748240659480588) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3457353) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 123152819290140) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249052438445024641036) (lf 846774592856358962) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13503521126143666995278) (lf 9002857866071852417044) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 97316511015053) (lf 3309941) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524299827) (lf 123157382692916) (lf 64325524299827) (lf 64325524299827)) (node (lf 974931) (lf 6493893499862860808200) (lf 974931) (lf 974931)) (node (lf 16577896681) (lf 9003056033251550101540) (lf 16577896681) (lf 16577896681))) (node (node (lf 972861642219094152) (lf 13087752250) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 103916399648923) (lf 1004399483054063624) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 9445831918823750402056) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 6936777509209513541680) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4765048839) (lf 3326247) (lf 1153055653616320620) (lf 4765048839)) (node (lf 10920940892388331929608) (lf 918821190502694940) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 15503794375) (lf 1153011673150939172) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 792711606990929934) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835723) (lf 3391829) (lf 112711552835723) (lf 112711552835723)) (node (lf 12819194023) (lf 116558836432926) (lf 12819194023) (lf 12819194023)) (node (lf 12322848423038629232654) (lf 116011094081596) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 70926084153393) (lf 6494001601647080685604) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12013756563) (lf 3473791) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 109963645616186) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023623) (lf 6936714436824497684488) (lf 2023623) (lf 2023623)) (node (lf 8523849851) (lf 7010564480006927826982) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537050976269) (lf 17046986878) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 950350790235832332) (lf 68723570860077) (lf 68723570860077)) (node (lf 778271) (lf 6272631652368769122316) (lf 778271) (lf 778271)) (node (lf 70927023841377) (lf 9445588746434104508464) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 40134926082057) (lf 3162419) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417261) (lf 918828887084204060) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1153037514224697382) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 1152999578523238414) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961376916589078724614) (lf 3375457) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1450033) (lf 13690830888) (lf 1450033) (lf 1450033)) (node (lf 15101173905) (lf 1153037515835310142) (lf 15101173905) (lf 15101173905)) (node (lf 68727329415221) (lf 8781415881189735350308) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 117110136316053) (lf 107212987154460) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680295) (lf 139651399532616) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272217) (lf 6936741458422261956616) (lf 15101272217) (lf 15101272217)) (node (lf 2072701) (lf 9445777892120896274470) (lf 2072701) (lf 2072701))) (node (node (lf 6509813777) (lf 1134986279256293392) (lf 6509813777) (lf 6509813777)) (node (lf 138551150149804) (lf 950350790370050062) (lf 138551150149804) (lf 138551150149804)) (node (lf 942187) (lf 6567806579146423091212) (lf 942187) (lf 942187)) (node (lf 3514795) (lf 9445579740334361378866) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 155655) (lf 3178765) (lf 882803390747803698) (lf 155655)) (node (lf 303139) (lf 79172353720336) (lf 303139) (lf 303139)) (node (lf 69823216672799) (lf 950363984509779982) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 765688909715030028) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869320014209030) (lf 3424565) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 33538124898341) (lf 12080021532) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147913) (lf 950362886877184042) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181262891) (lf 6936714443421567451156) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956875) (lf 3514795) (lf 9731956875) (lf 9731956875)) (node (lf 1369121227708629008) (lf 16912449576) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 123159128375440) (lf 1098994320709419076) (lf 123159128375440) (lf 123159128375440)) (node (lf 13724904574675183108148) (lf 7010555471708161441828) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822230218758660702340) (lf 1597468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512780695877238806) (lf 138552156323916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1007709) (lf 8560081958509419560968) (lf 1007709) (lf 1007709)) (node (lf 68727329366077) (lf 6936768498711723900970) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3375385) (lf 1044938474891575356) (lf 7158066364012550996100)) (node (lf 125905692565637) (lf 83565568294936) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630403) (lf 1044951121959649300) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 7010609501709550452748) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3350935) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307602444) (lf 918844280247222300) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13893214411) (lf 950367285326413872) (lf 13893214411) (lf 13893214411)) (node (lf 110016824881924623630630956) (lf 9002803822876323872788) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140973581) (lf 3285391) (lf 1140973581) (lf 1140973581)) (node (lf 92487031319405306755432466) (lf 139649520484396) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206549) (lf 1153055659186454644) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523800691) (lf 8781496945983028166692) (lf 8523800691) (lf 8523800691))) (node (node (lf 1253401) (lf 1597480) (lf 1253401) (lf 1253401)) (node (lf 34638710399027) (lf 139654889193596) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728715) (lf 8560145008904202862600) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345000124) (lf 9445588743135569625130) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 9445777908613570691140) (lf 10000375941)) (node (lf 1035927981061849222) (lf 10201464856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 950363985986175012) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1071933684510982156) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888517) (lf 3391821) (lf 24740957888517) (lf 24740957888517)) (node (lf 846773498580074636) (lf 837756396002148382) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13758980293) (lf 116010422992946) (lf 13758980293) (lf 13758980293)) (node (lf 17114718415) (lf 882786898073387028) (lf 17114718415) (lf 17114718415))) (node (node (lf 97316510998665) (lf 3375485) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325524299813) (lf 9298113875234985246772) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777875) (lf 6567707497755597504520) (lf 1777875) (lf 1777875)) (node (lf 17248985321) (lf 9445804912619148918820) (lf 17248985321) (lf 17248985321))) (node (node (lf 10671579283) (lf 13826023502) (lf 10671579283) (lf 10671579283)) (node (lf 7010609527555859234970) (lf 950367282642059272) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241755165) (lf 639588120148426764) (lf 6241755165) (lf 6241755165)) (node (lf 141304358887615) (lf 9445534703238575964208) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 10134610055) (lf 10134610055)) (node (lf 10994736873683535806474) (lf 100059182333980) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8486430125394151096454) (lf 950357389050527782) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243913) (lf 7231970431693979353102) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 774698310208405636) (lf 3359063) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040419471) (lf 1008893185466564638) (lf 16040419471) (lf 16040419471)) (node (lf 16040714383) (lf 1099000917242314812) (lf 16040714383) (lf 16040714383)) (node (lf 1990771) (lf 747687705345048612) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 107212047613968) (lf 46731190542357) (lf 46731190542357)) (node (lf 12685058197) (lf 12483166266) (lf 12685058197) (lf 12685058197)) (node (lf 5973385289) (lf 9002749773083725561864) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 7231970444888118886438) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014032031895) (lf 1135030264486920288) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570745373) (lf 950363984375562252) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 8560027917512914272268) (lf 1843297) (lf 1843297)) (node (lf 17249067233) (lf 9003056039848619868208) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 9003056040948131495986) (lf 1204357)) (node (lf 1351843) (lf 100065222246416) (lf 1351843) (lf 1351843)) (node (lf 140200551866551) (lf 1098994317085540366) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990887) (lf 6567833600744187363340) (lf 1990887) (lf 1990887))) (node (node (lf 110511187370119) (lf 3424567) (lf 110511187370119) (lf 110511187370119)) (node (lf 59927477723179) (lf 12482723868) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668906181) (lf 1044951123436044330) (lf 128107668906181) (lf 128107668906181)) (node (lf 16846250155) (lf 9445471637450629873684) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671497359) (lf 3342691) (lf 10671497359) (lf 10671497359)) (node (lf 1369155862660448272) (lf 112157702848552) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1728707) (lf 1071984268823871592) (lf 1728707) (lf 1728707)) (node (lf 16443662517) (lf 9002803831672416895012) (lf 16443662517) (lf 16443662517))) (node (node (lf 3691192343) (lf 116561319460892) (lf 3691192343) (lf 3691192343)) (node (lf 12282388631) (lf 13825343566) (lf 12282388631) (lf 12282388631)) (node (lf 1007691) (lf 6936777487219280986120) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658288700) (lf 792727000153718826) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 1071960072790048828) (lf 2483101701)) (node (lf 1026919682161262724) (lf 86871619387416) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55530505183301) (lf 1153037513016737812) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693637) (lf 8781496932788888633356) (lf 7315693637) (lf 7315693637))) (node (node (lf 9597722763) (lf 3227973) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 1008918473160097820) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893197963) (lf 122607358541872) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 8560090972305744085012) (lf 1957999) (lf 1957999))) (node (node (lf 3288473615) (lf 3441009) (lf 3288473615) (lf 3288473615)) (node (lf 8929061901273753084066) (lf 100067638165556) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9003002018649834406036) (lf 6124949611188743929864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023655) (lf 855774096402137124) (lf 2023655) (lf 2023655))) (node (node (lf 84122774184073) (lf 107213927350316) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 950337595827666952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1663131) (lf 1044909887589253128) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 8781695107665167712298) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 1071984262045859944) (lf 13221666949)) (node (lf 26940786663433) (lf 8265042148516679974936) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 1044957720103157796) (lf 5302198343) (lf 5302198343)) (node (lf 7986798631) (lf 9445831921022773657612) (lf 7986798631) (lf 7986798631))) (node (node (lf 81000833945388945089052676) (lf 3359055) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468651) (lf 7527046288075924013086) (lf 16040468651) (lf 16040468651)) (node (lf 13758931085) (lf 1153044112099770418) (lf 13758931085) (lf 13758931085)) (node (lf 62129856946225) (lf 9003056024455457079316) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 792713258540826760) (lf 3473789) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11363716799950764785684) (lf 112162400469046) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777815) (lf 666607518889443336) (lf 1777815) (lf 1777815)) (node (lf 2007273) (lf 8560054953404329705510) (lf 2007273) (lf 2007273))) (node (node (lf 12550627467) (lf 15033172035) (lf 12550627467) (lf 12550627467)) (node (lf 9224218816401005428890) (lf 1071972718918615048) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980386013) (lf 6272559594774731063308) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106334) (lf 846773494217146416) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13356032135) (lf 3457325) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 116553870016540) (lf 11611234443) (lf 11611234443)) (node (lf 48933166948361) (lf 1004407181648838694) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 9445579720543152078862) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918828891447050372) (lf 3359067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040583311) (lf 900818886352863272) (lf 16040583311) (lf 16040583311)) (node (lf 15101190349) (lf 1153044112770859068) (lf 15101190349) (lf 15101190349)) (node (lf 16846332147) (lf 6494019616045590200356) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840614172431630340) (lf 9664225296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16443154581) (lf 9298167921729048674362) (lf 16443154581) (lf 16443154581)) (node (lf 5973286937) (lf 6567788562548890320904) (lf 5973286937) (lf 5973286937)) (node (lf 16980598971) (lf 9002857875967457067046) (lf 16980598971) (lf 16980598971))) (node (node (lf 999903581552427150) (lf 684626315713904656) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 103916399665325) (lf 1044957718492545036) (lf 103916399665325) (lf 103916399665325)) (node (lf 843877) (lf 9445471633052583362572) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1153018270220910640) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3244303) (lf 7231979464182001549372) (lf 1204359)) (node (lf 1351717) (lf 113259361976336) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 950350790772703252) (lf 12819292319) (lf 12819292319)) (node (lf 1925315) (lf 792710507479302156) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 3506491) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416805) (lf 13422362652) (lf 59926672416805) (lf 59926672416805)) (node (lf 15638012041) (lf 1098994318964588586) (lf 15638012041) (lf 15638012041)) (node (lf 62129722712109) (lf 747678909252026388) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 113810124955787) (lf 3309929) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 7527109346167288709164) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 130856044576876) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443547861) (lf 8560090981101837107236) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671562903) (lf 138551552344092) (lf 10671562903) (lf 10671562903)) (node (lf 16577388711) (lf 14227996756) (lf 16577388711) (lf 16577388711)) (node (lf 1827037) (lf 9445534681248343408648) (lf 1827037) (lf 1827037)) (node (lf 141304224768245) (lf 801734199408476202) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 9445831947411052724284) (lf 4630618117)) (node (lf 10846928731713944436742) (lf 98966247473176) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747322053) (lf 950352990869733412) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 855760902262603788) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3375433) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 1135020364117164060) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551710733) (lf 1153044111965552688) (lf 59928551710733) (lf 59928551710733)) (node (lf 69826438324303) (lf 7231970434992514236436) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3288473609) (lf 3539313) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 112162266251316) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 8559919828922833928200) (lf 729159) (lf 729159)) (node (lf 17114783927) (lf 882795694166409252) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307280490633) (lf 12215148598) (lf 119307280490633) (lf 119307280490633)) (node (lf 105016045559987) (lf 950350789967396872) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510321749) (lf 1098953083654602760) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186634616894) (lf 1153014971686027306) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 9445831971600308535400) (lf 1006706695)) (node (lf 57727649128485) (lf 819741997224149020) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302181895) (lf 1071979317867429924) (lf 5302181895) (lf 5302181895)) (node (lf 15638257863) (lf 6494019603950962294798) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017453136398098436) (lf 3490127) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12819243151) (lf 109961766567966) (lf 12819243151) (lf 12819243151)) (node (lf 61028197556295) (lf 1044951124644003900) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926084186217) (lf 9445804903823055896596) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 12148170901) (lf 12214730806) (lf 12148170901) (lf 12148170901)) (node (lf 1827015) (lf 6272631650169745866760) (lf 1827015) (lf 1827015)) (node (lf 1908953) (lf 792724801130463270) (lf 1908953) (lf 1908953))) (node (node (lf 1946329101) (lf 1597552) (lf 1946329101) (lf 1946329101)) (node (lf 33539064504349) (lf 950340894631034892) (lf 33539064504349) (lf 33539064504349)) (node (lf 794719) (lf 666609717912698892) (lf 794719) (lf 794719)) (node (lf 9408965512754617893054) (lf 8560145030894435418160) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 22541666230281) (lf 3244337) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550758539) (lf 810742494416699420) (lf 12550758539) (lf 12550758539)) (node (lf 12101532526851584983048) (lf 116009617686566) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15638241481) (lf 9003056021156922195982) (lf 15638241481) (lf 15638241481))) (node (node (lf 43432789811215) (lf 3490139) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071961176731369614) (lf 12482723880) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15101190289) (lf 122608298065982) (lf 15101190289) (lf 15101190289)) (node (lf 9224480056519836713138) (lf 7231889378995314442276) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235091) (lf 10939990040) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 123158724870216) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368537) (lf 8781397851398063046664) (lf 14564368537) (lf 14564368537)) (node (lf 16846315707) (lf 9445588740936546369574) (lf 16846315707) (lf 16846315707))) (node (node (lf 6509813789) (lf 918813493921284112) (lf 6509813789) (lf 6509813789)) (node (lf 103916332548268) (lf 1153037512479866892) (lf 103916332548268) (lf 103916332548268)) (node (lf 876647) (lf 8560036924712169029644) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 846774593728774194) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3178773) (lf 8560172059089269456956) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 138548129792016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196298398) (lf 950362885400789012) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1597603) (lf 7010564465713276665868) (lf 1597603) (lf 1597603))) (node (node (lf 900803497552822404) (lf 3277117) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538124849165) (lf 15033171996) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 950362887279837232) (lf 5302231115) (lf 5302231115)) (node (lf 68727060930637) (lf 9445498659048394145812) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892837519) (lf 3244397) (lf 13892837519) (lf 13892837519)) (node (lf 32439284424723) (lf 116559775957036) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974726248130400632852) (lf 140752454680684) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 7010609514903689986084) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 10603749406) (lf 12282159251) (lf 12282159251)) (node (lf 1499289) (lf 138553498501216) (lf 1499289) (lf 1499289)) (node (lf 1810587) (lf 846751503984590856) (lf 1810587) (lf 1810587)) (node (lf 141304224522429) (lf 846770195682263082) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 9445777905315035807806) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 112160387203096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377247941) (lf 950357388916310052) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1044912086612508684) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 3539273) (lf 1155085) (lf 1155085)) (node (lf 846773498580123812) (lf 1135030259721961500) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12249124496039062568972) (lf 950363986925699122) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718443) (lf 9445579723841686962196) (lf 17114718443) (lf 17114718443))) (node (node (lf 9731956877) (lf 3252619) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 12080513076) (lf 29140480991253) (lf 29140480991253)) (node (lf 778311) (lf 6936615357632695353352) (lf 778311) (lf 778311)) (node (lf 2023669) (lf 9445777891021384646692) (lf 2023669) (lf 2023669))) (node (node (lf 1269787) (lf 13423370312) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 950357387037261832) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820749) (lf 6051171644292049518604) (lf 6241820749) (lf 6241820749)) (node (lf 141304358985975) (lf 8560090987698906873904) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 9597689991) (lf 3424553) (lf 9445831974898843418734) (lf 9597689991)) (node (lf 10920940892388331913224) (lf 927828389891653660) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 13490512007) (lf 1153037514090479652) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 9445525677347623534606) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (node (lf 11476983951) (lf 123155906297886) (lf 11476983951) (lf 11476983951)) (node (lf 12322920488879339945998) (lf 103361341546556) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13577380161132323242088) (lf 6567788577942053109796) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 112162668904506) (lf 99517816152213) (lf 99517816152213)) (node (lf 1630359) (lf 7010501413119470108680) (lf 1630359) (lf 1630359)) (node (lf 8389615723) (lf 8560090982201348735014) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663780156267462668) (lf 17047249022) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860061) (lf 950352989259120652) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843423) (lf 6493992581253686394892) (lf 1843423) (lf 1843423)) (node (lf 70927023743073) (lf 882802291236175920) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 79790579942186610048679940) (lf 3195187) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055131685) (lf 954857684640038940) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 1153044111294464038) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742795) (lf 6125057704176870785044) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961593089371192508422) (lf 3408225) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 26941055115281) (lf 13825065000) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101141137) (lf 1153044112905076798) (lf 15101141137) (lf 15101141137)) (node (lf 68727329300565) (lf 9002776810074652622884) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 117110136283269) (lf 107214866432028) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680279) (lf 113263388508236) (lf 34638307680279) (lf 34638307680279)) (node (lf 1777865) (lf 8560054936911655288840) (lf 1777865) (lf 1777865)) (node (lf 68727732084845) (lf 1098969576329019430) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1946361873) (lf 711647908646338576) (lf 1946361873) (lf 1946361873)) (node (lf 1564735) (lf 950352989393338382) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 6936741460621285212172) (lf 876611) (lf 876611)) (node (lf 3178761) (lf 8560145031993947045938) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 9445615769131380408370) (lf 77978150488493595035746308)) (node (lf 319523) (lf 94567664025616) (lf 319523) (lf 319523)) (node (lf 1432213954964701214) (lf 950367283044712462) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1876163) (lf 8781415867995595816972) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209028) (lf 3506485) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 24741897609229) (lf 837769590141796380) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 950363986388828202) (lf 14564270277) (lf 14564270277)) (node (lf 16846282987) (lf 8560027921910960783380) (lf 16846282987) (lf 16846282987))) (node (node (lf 87420906365063) (lf 3162467) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369155862660481064) (lf 17046683688) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 123158994157712) (lf 1153037516237963332) (lf 123158994157712) (lf 123158994157712)) (node (lf 112434676543674628493180980) (lf 7231916400593078714404) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954862087049461892) (lf 109964249595932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503480342) (lf 139651667968076) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761883) (lf 792708308456046600) (lf 761883) (lf 761883)) (node (lf 68726792364093) (lf 7010555475006696325162) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1089541) (lf 3408153) (lf 8781695117560772362300) (lf 1089541)) (node (lf 810742502000967812) (lf 10200776728) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663171) (lf 116008409726996) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 7231970430594467725324) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292645) (lf 109958679560220) (lf 97318390292645) (lf 97318390292645)) (node (lf 15772262603) (lf 1044951123838697520) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 9445525680646158417940) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854093) (lf 3342703) (lf 26939175854093) (lf 26939175854093)) (node (lf 102816485367955) (lf 7527172396562072010796) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470204565) (lf 1153055659991761012) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800631) (lf 9002857874867945439268) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910025) (lf 11544059948) (lf 1677910025) (lf 1677910025)) (node (lf 34638710399019) (lf 1144027563506401358) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056403) (lf 855758703239348232) (lf 2056403) (lf 2056403)) (node (lf 1153060609606779068) (lf 882798992701292586) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 1098986069003436100) (lf 11074117765)) (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (node (lf 8412670170696942895236) (lf 1004407181514620964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1098955282677858316) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932933) (lf 3440973) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879669927) (lf 10603528222) (lf 11879669927) (lf 11879669927)) (node (lf 13758980237) (lf 122607492759602) (lf 13758980237) (lf 13758980237)) (node (lf 1144045712696983758) (lf 9445615752638705991700) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9731940489) (lf 3391869) (lf 9731940489) (lf 9731940489)) (node (lf 64325524299797) (lf 9298167918430513791028) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827033) (lf 6936642379230459625480) (lf 1827033) (lf 1827033)) (node (lf 17248985305) (lf 9445831934216913190948) (lf 17248985305) (lf 17248985305))) (node (node (lf 10671579275) (lf 14228676692) (lf 10671579275) (lf 10671579275)) (node (lf 9224227824150620029098) (lf 1044951121154342920) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 9445372553860781031436) (lf 8389369885) (lf 8389369885)) (node (lf 140204578889967) (lf 7010609521500759752752) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11208351879) (lf 3260715) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 102258474024988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 950362886608748582) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 8560136005003482988558) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 918813498284261508) (lf 3424599) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819161231) (lf 1144001175227334686) (lf 12819161231) (lf 12819161231)) (node (lf 131405532684431) (lf 1153024867290472508) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255348851) (lf 8781397866791225835556) (lf 8255348851) (lf 8255348851))) (node (node (lf 46732801155093) (lf 878288798419763216) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443220149) (lf 138550948364346) (lf 16443220149) (lf 16443220149)) (node (lf 5973385241) (lf 9445471630853560107016) (lf 5973385241) (lf 5973385241)) (node (lf 17114833147) (lf 8560136018197622521894) (lf 17114833147) (lf 17114833147))) (node (node (lf 999886538786652302) (lf 138551552344176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11658617006051033448476) (lf 1004407179904008204) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 12987084341976450695256) (lf 738667311950757900) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 17249050849) (lf 9445777897618454413360) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 1098976173398786098) (lf 1335429)) (node (lf 1368227) (lf 102264245534736) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 1153044109683851278) (lf 12819325087) (lf 12819325087)) (node (lf 1892547) (lf 6936768482219049484300) (lf 1892547) (lf 1892547))) (node (node (lf 84122371432581) (lf 3359035) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926403964941) (lf 918836583665713180) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 116009886122026) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 6936723450620822208532) (lf 15772246187) (lf 15772246187))) (node (node (lf 113810124972175) (lf 3178857) (lf 113810124972175) (lf 113810124972175)) (node (lf 11216124826914660876304) (lf 98967589650476) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1990867) (lf 1099005866588143720) (lf 1990867) (lf 1990867)) (node (lf 16980549861) (lf 9445525689442251440164) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691241495) (lf 123158389325852) (lf 3691241495) (lf 3691241495)) (node (lf 16577388723) (lf 138552290541646) (lf 16577388723) (lf 16577388723)) (node (lf 614427) (lf 8560090965708674318344) (lf 614427) (lf 614427)) (node (lf 114852675792889672121417788) (lf 8781442906086034505770) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630585349) (lf 3375389) (lf 1098981670956924988) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 10200875032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1153044110086504468) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 9002857861673805905932) (lf 7315693605) (lf 7315693605))) (node (node (lf 10403029131) (lf 3260741) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 112157702848540) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1071972721602969648) (lf 1679437) (lf 1679437)) (node (lf 69826572574823) (lf 801722104780570644) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957193) (lf 3457393) (lf 1140957193) (lf 1140957193)) (node (lf 8929043885775664726162) (lf 102266661453876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9002984002601856041108) (lf 6272523563778688778248) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023607) (lf 8781505953182282924068) (lf 2023607) (lf 2023607))) (node (node (lf 10268893333) (lf 1135014320024813612) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 950340894362599432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056347) (lf 8781695088973470040072) (lf 2056347) (lf 2056347)) (node (lf 70927023792239) (lf 9445777894319919530026) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 1099005860212736104) (lf 13221798021)) (node (lf 57727649128487) (lf 7822338305145354944536) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912811079) (lf 116009483468836) (lf 6912811079) (lf 6912811079)) (node (lf 6912794663) (lf 6936714440123032567822) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 3408207) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243175) (lf 98966650126366) (lf 12819243175) (lf 12819243175)) (node (lf 14832738445) (lf 950363987596787772) (lf 14832738445) (lf 14832738445)) (node (lf 70926084202601) (lf 9445777882225291624468) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (node (lf 11363716799950764670996) (lf 113261912113206) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1728711) (lf 9002677715489687502856) (lf 1728711) (lf 1728711)) (node (lf 2007257) (lf 765703203366191142) (lf 2007257) (lf 2007257))) (node (node (lf 837756402512576650) (lf 15033983072) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 1098994316682887176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832804045) (lf 6493920523659648335884) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099733975230) (lf 8781496952580097933360) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7305658333200028598407) (lf 3506477) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 123151745089564) (lf 15772000427) (lf 15772000427)) (node (lf 57729259970569) (lf 950367284655325222) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960349040680) (lf 8560145012202737745934) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 918828891648401540) (lf 3391835) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 855780697633505422) (lf 1008905279020367912) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 13893214353) (lf 1044951124778221630) (lf 13893214353) (lf 13893214353)) (node (lf 16443662515) (lf 6567806592340562624548) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 13087408144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996881045) (lf 112163608428616) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272277) (lf 6936723444023752441864) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 9445579733737291612198) (lf 17114816755) (lf 17114816755))) (node (node (lf 8191210140077751713934) (lf 79167521783824) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021045) (lf 116007872856076) (lf 139100906021045) (lf 139100906021045)) (node (lf 876645) (lf 6272640659568023879692) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 9445804919216218685488) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3293455) (lf 8560145037491505184828) (lf 1335431)) (node (lf 29140078370853) (lf 116557896908816) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 950352989795991572) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 8781442889593360089100) (lf 1925283) (lf 1925283))) (node (node (lf 684626317392527492) (lf 3522875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538393350157) (lf 13690830876) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668906121) (lf 1153037514493132842) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930661) (lf 6494019607249497178132) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10671480967) (lf 3342697) (lf 10671480967) (lf 10671480967)) (node (lf 32439284441139) (lf 109962706092076) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 134154579509356) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547829) (lf 801730900873592868) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893319) (lf 139651063988252) (lf 10268893319) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 138552693194836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 7010609499510527197192) (lf 1810643) (lf 1810643)) (node (lf 141304224768189) (lf 9445534699940041080874) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 1044939574403203134) (lf 2483200005)) (node (lf 10847144912192706764834) (lf 100065759117336) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 112713432342661) (lf 1004396186398179364) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443580645) (lf 8560172032700990390284) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3408201) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 116555749425180) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928551661581) (lf 846774592051052594) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438291535) (lf 8560136008302017871892) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10035244958226898321416) (lf 3178869) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 33538661834789) (lf 113261777895476) (lf 33538661834789) (lf 33538661834789)) (node (lf 974937) (lf 630578721870413832) (lf 974937) (lf 974937)) (node (lf 16577781943) (lf 1044925280752042020) (lf 16577781943) (lf 16577781943))) (node (node (lf 14563877013) (lf 13087719478) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559979) (lf 1004393985495842824) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321741) (lf 1152996279988355080) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186097745982) (lf 9445804915917683802154) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 1099009158747635820) (lf 2617319431)) (node (lf 57727112224777) (lf 10603446300) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912794631) (lf 1098994318561935396) (lf 6912794631) (lf 6912794631)) (node (lf 15638257831) (lf 8560054940210190172174) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743115) (lf 3539279) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040583345) (lf 112160789856286) (lf 16040583345) (lf 16040583345)) (node (lf 61028197556239) (lf 1044957721713770556) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695729) (lf 9445831925420820168724) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 16443154611) (lf 138550679928886) (lf 16443154611) (lf 16443154611)) (node (lf 2023647) (lf 6493992579054663139336) (lf 2023647) (lf 2023647)) (node (lf 1153056760913527000) (lf 9445525690541763067942) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 4093878293) (lf 16912769148) (lf 4093878293) (lf 4093878293)) (node (lf 68723570860085) (lf 950349690724188172) (lf 68723570860085) (lf 68723570860085)) (node (lf 778319) (lf 9445399575458545303564) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 855780693471903792) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40133852274697) (lf 3309873) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772115115) (lf 819749693805658140) (lf 15772115115) (lf 15772115115)) (node (lf 12101532535098123534344) (lf 1071972720931880998) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108541542600) (lf 9445777878926756741134) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43432789794827) (lf 3539291) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071961176731336846) (lf 1008908577555300392) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 15101173961) (lf 1098994320306765886) (lf 15101173961) (lf 15101173961)) (node (lf 2007157) (lf 8560054952304818077732) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 10201096216) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 13422690376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101272265) (lf 9445480638052814864392) (lf 15101272265) (lf 15101272265)) (node (lf 16846250171) (lf 8781695105466144456742) (lf 16846250171) (lf 16846250171))) (node (node (lf 2080579601) (lf 1008885487810871312) (lf 2080579601) (lf 2080579601)) (node (lf 138551150198964) (lf 950340894765252622) (lf 138551150198964) (lf 138551150198964)) (node (lf 942183) (lf 747674511205515276) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 8781496953679609561138) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3227925) (lf 882808888305942588) (lf 1597579)) (node (lf 88255274414894044026257412) (lf 139647641436176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 950363984912433172) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8560090967907697573900) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900803498022609030) (lf 3309885) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59927477723173) (lf 917532) (lf 59927477723173) (lf 59927477723173)) (node (lf 7181295691) (lf 1004406082808283184) (lf 7181295691) (lf 7181295691)) (node (lf 68727060930605) (lf 6567833605142233874452) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600770206283894702214) (lf 3309933) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 63225878470707) (lf 123156845821996) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726246480931749908) (lf 1099009165123027054) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134705544077493) (lf 7231970443788607258660) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 1482905) (lf 139653010145376) (lf 1482905) (lf 1482905)) (node (lf 1827027) (lf 8781496930589865377800) (lf 1827027) (lf 1827027)) (node (lf 139104664395965) (lf 9002857878166480322602) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 1153025966802305086) (lf 10000343173)) (node (lf 12282290311) (lf 113259898847256) (lf 12282290311) (lf 12282290311)) (node (lf 117111747289221) (lf 1004400584444756004) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547813) (lf 8781695091172493295628) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3244363) (lf 24740957921293) (lf 24740957921293)) (node (lf 792728653582860428) (lf 138546787516444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249124504285601153036) (lf 1004407182454145074) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943823) (lf 8560145015501272629268) (lf 16040943823) (lf 16040943823))) (node (node (lf 97316511015049) (lf 3449251) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987412517) (lf 138550545711156) (lf 64324987412517) (lf 64324987412517)) (node (lf 974919) (lf 8559928836122088685576) (lf 974919) (lf 974919)) (node (lf 17249001705) (lf 1071946878650515492) (lf 17249001705) (lf 17249001705))) (node (node (lf 2080612379) (lf 13690830883) (lf 2080612379) (lf 2080612379)) (node (lf 105015911276715) (lf 950362884595482632) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369941) (lf 6493893502061884063756) (lf 8389369941) (lf 8389369941)) (node (lf 141304358985967) (lf 801737497943359536) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 954849988058529820) (lf 1400875) (lf 1400875)) (node (lf 15503843527) (lf 1153011673151037476) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 6936777490517815869454) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 3473749) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419495) (lf 10604118046) (lf 16040419495) (lf 16040419495)) (node (lf 12322920488879339913230) (lf 122608163848252) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13577380161132323242032) (lf 6936723459416915230756) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 113262180548666) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023575) (lf 8560027915313891016712) (lf 2023575) (lf 2023575)) (node (lf 8389615675) (lf 801732000385220646) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 112163273179212) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 1004396184787566604) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 6567779557548658819084) (lf 1827023) (lf 1827023)) (node (lf 70926889525345) (lf 9445615768031868780592) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 79791760533807327459983364) (lf 3227955) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33538393350187) (lf 1008900880973791260) (lf 33538393350187) (lf 33538393350187)) (node (lf 110514274869385) (lf 950356289807319082) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315742763) (lf 6272631656766815633428) (lf 7315742763) (lf 7315742763))) (node (node (lf 9961593097067841052682) (lf 3440993) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 62125695672361) (lf 14227767336) (lf 62125695672361) (lf 62125695672361)) (node (lf 123159128408264) (lf 1044951125180874820) (lf 123159128408264) (lf 123159128408264)) (node (lf 68727329300533) (lf 9445498667844487168036) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 810731505810817156) (lf 286748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65425170161715) (lf 116561923440716) (lf 65425170161715) (lf 65425170161715)) (node (lf 14564270233) (lf 765686710691774472) (lf 14564270233) (lf 14564270233)) (node (lf 70926889558125) (lf 1153012772662771750) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6509797401) (lf 6862900443329807499280) (lf 6509797401) (lf 6509797401)) (node (lf 34638576148511) (lf 950357387439915022) (lf 34638576148511) (lf 34638576148511)) (node (lf 106994141370981130044981282) (lf 7010528436916257636364) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 855781792983531570) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p39539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46be3b285d90bc61ed43d983fd0d6646bc0f651dd81be00928edc5090a3547662f18d758b9a35d28ebc10d03d947562ee85eaa3a724a437051d1889a11da8dfd141237d473e49f892ca2ef15cc8bb51cd885611ca3fac00711f21fd28c1c71d2305463e28585d1231d44862f09120a37f2c7c0fa91bea39715740dd51bfa28246fa8e4c8bb1055471e48288e0a38b17746bac57b0bd5206e453881a9ac736bc6b1824b1ae923364aa88cca3871db41f787130f49470632886c6a37f46fc56551778a1645da8aec50b22b944962859124925f24c449751bf963e103c8db91b0a37b174c3d051bb8bc21f8439587cea373104c2f09126a2ef1c448bb51b78bc6449a8dac5e320c9460e28585d1230546ce2e987a6a36307fc51951af823a2c6a8d6c50b230546ae2f181a1039207ba8d4c5d10f51469e25285b0a34b16b426851a3906e24144a751a187ae1e32899c5e3226544862069120a33f15d48b0514d8b3a16548a6519d811e0224012519b87060eb4445c88b2333252444851978eb64512444c9551111465635e9190a3271134472c95511ca150a8c8c7310e66187a8c7c5750a5946364ad88d39262234a8c5c71d0ba21e92835c31720d546262f1841320c9461e3f191858b9a17aa8c1c17b0a5946062b485e6a2ff02cc0125175a2ea1ed28bec7690f4945ee31d8228a2f3071401251778ba214b2884c50b221121164538844a2eb45242f35173868a3c6a8b8c383111b24fc446516f91fe20a649f8828a2db1cb4394861ea2d71dc43b7861ea2d301140bf9167803603b28b2c50f0ede1bd2411c50b1045458e2f0877308261f528b0c50b0b9e14b28afc50b0a59457621a8528a2b7126c2685159817a05328abc50b0a51240e4828902a2ab055c19540a1833e11742b0409f813e00240505153862e3fea8a8c6bd0d82187a8a7c70d0e2e187a8a6c1a103d1452e0e3810303cd452647d914792aa254a8a2c5d90e4e10143da514384820e5a8a0c5dd2255251e4a48946a27f252c89a851ca27b23743c6893f129544ee23c913991b644de4a488b6a26b24fc46e5133881606848325131928e44be4a48956a25715e48955073a0e6251a896c7090e1e187a421c905108520c64a48830a25717343f385eaa2531d6c3c65127832a419210dc03b043544962e784350a55448e040885390a625043fe51218ee643b639a87ce8cbf083c32f90eca1d71cb487546178c26185c0ad8330a23f0114076511d84de187a416c9051059446e05880e4a233011405980e4a22f21ec4235115840a0eac14490b88d731ec436786b8a17f04ec07240efa17e2122075c0eb001603ba886c2132219444e341910a80cb01942b0489d924a2272888c201144d443e0f98a26a21b055c1b0909ea21702a413251098b9214b2883c41f096e10ca264c5b10166132407648b191f222c2882d0bd108d440e0d283a0a203055c87fc04502fd43f633f86a8a1a31b2486850fb88ba009287cc0a701a543de20f8517086143d60ed90f3814a049c06550f18ae21582877c04d0a4e061a876c06d048943ae32f8560a0f7013483d4913927a244a874c1cd03960092873c8650fe64232872c13306091fae3f58006a1c7049c18250e190a6250443883048fdf1fbc00350df8c8e4376368866ea1b724f448e50d9a16a0c3286bc41f0c62145c21950d586c6430243dc94110f505be383816f12771fdc49d50d390fe24f443250d18cf6191c867c6a5218717fc48c8941120d1eae861887a8f471e8c2cd87aaa19b07641f350cb8266032a224c423089143260368560a18f194433b50c5915e24e64928938a187250444c50c1841a011c15c8226924319fc10480a7096e2482430c861128222a2403c30b100e42fe4a18872a11f18fc106836b0451248684782648ff31fe449050bd9282214a42bc20d009e190411647ed8fda214a3f9c7f310ad42ee85c867f10d624362ff87f91219139e212806909ce196c23250b98cfe098a85bc307216b214c4a08870a1671fcc489866ea1632154431c94310c50c860a88320a15f429444c50ada14a2012855c423009e190422250a98846013c3208446904715cc29747f78fee208a853c937214b2504430487d90aa250c43e480d91f22032851c809214324f4456509f8dde0cc284ec20d009e1904115509b808e039284cc91d109724f442550978c5e00dc10f50958d1e02e413c509382ae1bbc1dc8330a123201445480d302d210ca3f6c7ed121e19ba484c7f3121217fa847c6a710c2250448c508d8412016411c483b92aa20ea845d08b1d0e0d1c790508b868a0d2475b508980ae192411c5057a0ae1b54364905ca0af415c367905aa10f02e42d848bb926222ea6a7c5dd0a1615bc2b04d43849e091c6af4be797ce353c19e8d6497cf0d0419f8d42891b02c415580e488fb123423e856097cb2f945f38560a10b1a243635083879a42063bb87750c3d41fe83381ef20fb071c012507b8846149c31e84488d131a2434385b0a0f323f483bc94911b541d646e893f106541ce4a488fc91ab12b427447bd8bc215843de85b08ff71fec46a50718eda09ac1f883caa0df1db43d4506d881e28e2835c1c107aa0eb21e3c3bd016e09e21e2c3c70b5e0f12834c67f0d49419e0cd81c503dd41960e481e8816702bc05985b0a0c7055c1975061840a086a82fc04501cd) (ReplayFast.packedGroup 6 0x442a48bc62d220d242e1268d42920f0d6c849432184160c82482c251211123e610490b8914f081484b4235840e08d2191c20b06450c9610583248473081c11c423d840e08f211bc207046d0996104826484c3082413042678412099a131c20904c509a61048268885f107c2174431883e10c2219c41f0865087e102821e89b7175c26d451d8a12147228cc5090a31147e284851e8bcf17542f347b58bb21ed20f1c5db03c51ede2ec87b68f6717643d947bb8bb21eea26fc5d709bd13662eb84d889bb175c26e421d840a087210cc2050431225e453889691d7241447548bf920a22fa41bc905106d001e49e8006903f24f440f47ff927a1ffa3f7c9430fdd22ae4a188aa9093250c42448f79286246a464c931119121b6498886c903324c440c485f9262217a460c93f1181217649f885c910b24fc44248e79292239a462c949118923a64aa88e8911f255444748a5914a249a47ac8a5122d22ce45288b2894723e4251481791f2205a400c8f91001208649288208bff25042ff47eb92821faa479c9411245228e4a088a29023250440845ff920e17fa478c90b0bfd164e47b859291df23cc2c948ed91e2164a475c8f50b2523a6476859291cf23bc2c9454391d2150a460c8e70a8522fe47585428947230425147f1917e128a003c7f1000d08ee103823aa1b717548c050d786ae1bbc0ac838d065d427e2b885cf22b942560ca81e88f7317643dc50678afe46c2832c21322a9418e2f09186964b00e486b4b238412444a590c213213d23562ef88d4845f0834117422d841a08b2220c4230881111e21184468deb143c37a43c784220f1a0aec51102b908a61068228845708341154227841a089a122c20f048914c628585308a57142c295452f8a1614ba221c42308851116211844488cb10942324279842209e2274c5df09d11f562f087d48f9b17843e647d18bc21f42198c21306610cce1098332865f084c197432b84260caa196c21306592c7e109906283db178c0f641e78bc6079a0f4c5e303d11f3e2f087ce8fa717843e9440b881646aa58ec76723751cc639891649637084484a4b198bc6419a58bc193037517ae2ee85770bd52c4e2ee85790bd52c460d0841503df178c0f74b0f88b61582565d133074128ce24e84b8940f00540c249a9821a269e0e4840f03d7178c0f5452d807a025a294c5df08b2158228dc51b0ae62ba44d38b1f0bba17242f58b2123e21f9458b8b250cd617642948a330ada01ec0fe8a0709f613d458c8b1b089a1274359847723be1362294cae9134e2c7c28d85c9164247c458b866b0bba15cc2f5850b22562c8c1cf839d0ea21d043a483fb161e14a429683e3213a06cc0d78d9b1e42353c124865f1ecd269e28d85730a1644ac59189a7135207fc10081f51466281c56585e3032a23841cf839d163a0fec5878b11162e0f8c8d8817502f2009408380a103ce1d04395872903922c941968b130fb6454a58ec56903fe28cc0fa8acb032a178c1008a070baa44ac59185c7073e0e745878b1107c62c843ef9181224e23ec589895503821d7c18b888f075a0ff48eb48e18bc6452a242c4850ac1236e28b8cb08f231c0489f451b8a3647c428d8b1d22562c8c3c88b1e915b436c45647918ac617542be85090b8e07fc10081f51466281c56585e3032a46c41ce815f16220e7c58783e30e02147446d88e1129224144ab8887069a0c5c58991b920ca2c941fe875b0fb646ba28dc51b0b0215e48f7451b963a2c5c8958b2315d245d43c88a3302ca01ec8fb85c70a36473c59051f780f605942e387d70a3717742b285090bd62c842e5866b163210ac23c91390a351e4658e8ae922562c5c8ba91f70f21473e8e787e51649473e33585650eb6231c58c84fb140e13b4181807916361134359847711bb1b8445cd1cf1171231e2b285090b8e1a7421591ff0a36238446e8905127e253c463878f03b2130a8ffc5c703ae07543c784c323f7253c465c905119547de8fb8b228f232c8c590866b23f61e4289fc5090b8e0f8c89f51fda38e253a8fdcb23073e1d243a883fb161e0f8c81447918bba159428485c70bd6172c58c869d0856146447088dd120a24fc4a788c7098612e40ec858d0f2144de89b88c4a2eb2c7c0ff9174a3f318ec33b517594662c7c58b912b164647e42b285090b8e07d4565912716260f743af839f23ee2c3c89fc78d02d244fa893c5e30baa46e48939133164a0ff4588875b0e4e45d28fccb230fb62c941cf8b0f02d247dc1f185090aca171c28e88e1120a221c1a681f5159646e41ce8b13062e2c428fbc701073e2c3a8fad13908e547c6590912b15d213f427b8a0706260c0c8f851f38206041c01251f1940e2c845918b1901d61a740608e14a3df28cc0ff8b1ea3db177489351eb86ca0e828bdc20d22f547a63b587690c3d47962ce85af0f51478649f88b89073229c41c51b1832a02540dd518586ca0fd24a9c9550bb2254c3da512f8bba461243fc93d10fd44ae8f291b1225e17848f0912b163d478689787672376106c8f051bf8cbe1582897cb2523ca46fc589912f1641479e3b285d9080246be39387b4a25f1f740fa8acb032a0e741cf8b11161e1c9c8f191af112344bc44851e5a2822c7a8f1c765080241aa8add15b09b135d62ee8d74a3c307d456551838aea460a876c5e3083243b28efc8cd1169)) (q (ReplayFast.packedGroup 6 0x354e6b58255049e09646a94d6b9db6095c1258d6a9db73b6c6ab53419c3e2c7c6e94d8f88ce10ba6b6cd8f04ae092c6b64d8f9eba09246c7533f807e027299ec1b303054cc699e93311bfa0a246f05331851e4cc299ece2b1e460a1c7ce533ba6760a2c14e8ef8a67738141428de6a673002c00d8180a66f092c1278f02a66b4cd499b8fa3051638d299bc28d054637fa99ad0191f320a3c71253338c7e08a2998c2a11de14cbe0238226a65b174438d87a0a6573bf47a082831e194ca619f8ed6a64f3c3c6f6829b1e8527fe0fa820113fd3b6e1288eda9ddf3bbc9938289050e3882993cf17051e377a777cf951dde0a846fd5323a6464c9c7df827d1e2d4c9e14182891e014c9600d8186a6473e547c182951ddd4c868ab8186a63f01140c3531d8b8a03240ee531b8b9215bc8ea53198fa21f4c399916aa62f16dc2f3411582320454012531580924c4e05680e6a623012c298530f8096013c2954385840e082c1c2483f9082234c41f85db01ea1134460858909b54c362c684d8a4d3127435984bf24d21eca984d1572612457a985d15f22ae055c984c04d02fd4c1e2cd859d07954c1613582bca24b15c489253038dca0c92980c045009214aa8f9d2e123e54bfe4698542a3e747cc97ed2e103da07ac0cf907ca5f746443e952f9820a0424012478d8ebe1e3297bd16b232b1f3c8ca87d0a5eb4a1c21852f38c0a0cb2978c67125df23d442852ed8eca0622975c1c903d54ba62a6855d09314b9e14a8ef2a5cb441411c52e3801a0cba970c1c5033607a296fc33b07054b7693a842ea24f071489352db84d60b0296cc80112294b5e8f1889123cd4b562728502a5a700f407352d1893a1372967c1691d754b3613583c4a5971db41e452c98b561f428d5c6f3065d456e0cf915a9a8712742268d42a177127485d91aa944317642eb8a20a327175c8c952c78ebe1a743c752c5823a07aa889c44d22253fce18b83ff07ae3fca961c8eb129d4b064258808a57f1a8c3c752bd8a9a475295bd2b7257e4af47c2829d1bf14afe13e8293052237f295ec285050e383a95bd2b71e0637741458eeca56f4adc6ed82971de14aee13e829505223e7295cc28505123f3295bc28104fe3782503c009140d4ad602592b38c7e08ba958c04d08914abe2de849d22ca1b548d552ad911a25648f351498f7245242f34491892212042b046538caa194c2b052ab8b6a1472526c5630ace159452652a98b7a12fc8c3851ca53b18dc3d15173a53a4aa48b98ffaa5530cec19f8f28a53b3d1c94e9034a54f1c9c0c4c1890bcd4a9668e87851a4d4a8e21591daa3fb47f489452a19206179a94fc0a904c14a7619b9012a53709ac1e5529984e6187a8b8d1e70802063418b872722e2256294bc18d11170c5c200872723c6222c1c1486390c621ca4a9c7f90d4d06264a988fa830706240068182a52b48d426f529380160262948c56523554a3e05a80248fe324243f8528d894a0474274528b89ca1412944c75b0f214a1e2ff88a8a50b018429652838e024682940c65122d549fe023822ea3431d7c8d0527d91e222c4217527b8b1e12fa93cc277079549de10f927591662142939c16922c949c60e3811503cd49be359875b228e48c43db80f107fa07b2936c0c10d3a38aa935c4650ac149a6465895ca4cf1c040b483e31d7549960c7919724c71c9c4608958a4c310a4268525f8c7a110292ec3ad112e254292dc4a909a1496605680e4a4af1dcc3ea52558b1a12fa929c49d11d1494639486f4a49f152c2af81baa49b0124221524b8092492631e8446a48f113484951758b6a158c2159174a48b044c08b8024a48748743d452418fc21d9c91fc72b0f9948f626f812b0dc148ee3939154a473129427452378c82112291ac8d3120148ce22c8502a463451c466875b0d661ecc29f84dea45f1b0435e912ca45b156c274522b883207a2914c8d312b61ee289dc42b0b7a44ec8ed52278092111245fc5d9031a1c9c45f895d0f65489626c918d0f65488e05680e8a443157c0f4521f8b7e059c380851ca43b16ac268521b8e6a10643ea5219897e232441a521780ba026290ac413241d484e04c9211802a05fa907c7730f9d4836289842b23ae4122905d1e90b6148268a388b4a40f011407252058b1a1eca901c2750795480633d86230ce21a9c8ffc8f7122147de1e185b0a3eb07240f751f1803605fa89cc4790a3344e428c51ef889a136a8ebc0430885473e25385b0a37702b4076419d834606728d8d0790a3146be0f5855f0b5e1f528d5c42b23b612e48c3c8c911bd460620d8b1ca2eb476c83b88fd0bcd45962de842b23ea476a8aec4d90dba1fee3fd8932a26f11cc89b84b8a2b7066c01251558eb61ed28a9c69d0dbd452e31e8444861f113426f40efa0c203bc187513f893a136a895c62920c1449e0cd815ca227239446c510f8fea23c2885d1170645441e31c8444a1771b2426c50b98b8e1d7c1ee878ca12f013c320822ea127127426c50918b1a1e3a844c04d088941fe53c80ce9a871acc26c4a79800e202228dc51b14f1255601f80430a5525260318560928710f48ab49418e8215820cec19d004924fe34e893d8972136446688c29263175c8ad4927883e4242492c2092175248e2f1907e8d73191c35c4921851e24820fbc1f7221d086e31a821a8143178c050491b840e) (q (ReplayFast.packedGroup 6 0x170c49f53f38392079a950c49d23dd44f628684250b02279e395856093c31d949a949af8e261e8a4d5c9ab135e278435089e6998f331c628833f1a3126b638089ac93bf4a844a749ada27a14724d5c9ab0d3a1a8c4d649ab93be1a7c4d54ee78d3a49a26b8c56f0b92455a6b1cd711ac6094412b8ee6a7e315e49f1c5cb23a906b60d685609eef10ac8214f398b5e1e9a6b8cdaf1eee092479c4d539aa64f8c4858ee304a635c24b8d3f103ea07cc4b853f1931e07ec4b253ef83ea25929f6c50d084a1d3c39e8560a7d70854998829f26754f9639a93e4a7c7354c6c28f0904923d4a9efd3df0fba4f8c30f53e98ae614aa9f3c5810a1a109439793e5833215829f1c9dd27c21784286872b084a16042b0819517854f864bc81ff13094f7e4e7861ea7bb06542b053db938210ac4e348b9a3a222e437150bb889a17142b6842b02ca476c8b288d9119a42ea9ecc5630bcd4f5e2e4852a8a4f149c22353d58822483a343c6510d0e187a3c9c301276d1e2e3c585850f254ede34f86dea0c715ec8314c438026039261dcc4318760a4414f8cac987730ec14c8c50a22f2c1c563840515e132061cf93b698e72b840fc8a469867084c10883cc979330ec6568289190124161038904976f445c1924bb3976e30cc626825117652ede6398bb704962f22639c24904ae31ca942c14525094e06030809697774e045dd53d3828e03929e8d2ef0cdd4f3e00780ec9887337c64f829518854f3631d8bf1808e08aa5efd3cd17be0a245f853cd850e0a8464853c397b230dc1478c50a7631a0c13153a58dd20c929c8c2551a470a4c5744cf98ffe219264cc63b18fb01041154c6d900201f2617c81101f92c9e28b8ab8944b12dc59342a985524e445124c0f83ea27ca512ca2519f20b5c16782c905aa0aa413d83350bc2178c9d88c6d19da32646078d2318fa2c8c325805910ca219c3f9889d047a0de420e93a507460f9c1f481d7185e0d8467253b1855216542d087a5055233e41ab93a507324eda2d1c5a30b424a6a67cc2a90b4216549e187a719f20d5c67293b099f30aa42d093cd0b460f2467c53cda7860aa42d0859519fa1e9c63653cb94ae4f260fd8a9ca7870aa49c853a384de09b412193a304894e069c08bc904a631329c0c25527014ef6177865d0d8d43d632e824499a300c487a4c47892a026a610d0ad16452f0e4cf81f5130928969e193bd144a17842f18c2119a20da41cd841d1786311a668d3c3277a0aa466853b78bba4eda668c5e10bba178c1cd839f083a3342610d3c3277a17842f18c2119454b06960821ea76f4edc9e3d3c7153a07e451353c783e24f160fa8a42a787168415485a304d60f341a982bc8487183c1218024977730ec5dd825719514f0632b8244a77f018402e82f2a77b0aa42d185a107fa4a6c67c53bb83e22922154c3ed19f20aa29dcc1f5173d4ede2ee85e3276b2b7452b81ff14594e5e5b181f515194a9656d842b15a933e61cd85e10bc633e49cf90d3a72e2b8a67cc5e10bc62b445ac8cf188062d2265fc351072d31b695293b0855331b41544c8983aa43ca636c3ed0bc61784610c39b08392486316892097cb434c19142a985520d8c62342a9944a09ec19a836506a20d9c6108cbf19f200dc37481510c66087c42390a510f60c8c1bc82a919462f0e12a824704a633c46368bc30aab195c2a3c06104890aa613d85550aae15642a382a9056e32245f28cf5014e4ece33f8264a2171ba40a8910b043d4ec62ee85e3173a2b849d7c1f5154133466688c2103ae289c52b81f915394eb60ff8a46a70309645d9489f901a227a952c77b275a4e042f085dd25494eb63bd87d927014eae33d86a698d3310c64f824718d14a963ef8b9e99cb4a946728ced0efe337a952d2a50f061e0468c53a98246015403e53a788ce13fa960d2c101954e962d185a10bc2178c20e826b07994e8e00c861ea74307d4563539f880a1004569539d83aa032a9cdc1e101f54e6602b937ea72f0ffc5b45395815209929c9c20115b908ee02b823aa72316842f085dd0b2a1fa438987a8a71b177c2f180ad27194e3e3418264a71b04e4515538b8da24e263238670a70f0484073538580b24dfa9c1c06100494e062f085dd17462e843ed8b9aa6ff192c11c536981524da29becae303e62a8a9bdc0ad023d4de64f58a0103e227ca564cac7158b07d45804a5180b2192411c4a318ce223d442d4a2b80ba047a512c39f0bba28ac5188a2514dd28ae2f18a2b14a128c60f88a30945717742f18ac903fe28aa518c1f5146128960fc8a2494cf2b140fa8a6690c702a44318304a6ef00cc10c53758afa160404e5373806a10bc85180cca6e300b4830536f8c5e4db484c86a6a5e3191c31492f126db00cc830536b891642aa9b4c6830612218e4318264a16b01643248309216a08e29b3c5ed0bea1a9a9b2c08126c722cc4015361814e09929afc6ef065d4c4e01e813926254d762b985d10e22455a905c5d324154d6e24786390086111a9acc56926af16e42f350d18c4643429aaca3b213e28f29a9c6b3269e1ecc29b853f0bce4d4691a84d8a69f256c4ae88d31206136429a85e6a69b1acc6a187272451023e2ba808f02f206ea9a5c56903114d267078f0305423f329a3c0430c72123c2225345855e011c0765343925e240276dc5d10ba611226b5c63d0f45) (ReplayFast.packedGroup 6 0x2d543ef8b568237046ca1b554b873a26d2aa4c6750ce645aaaa3cb690d662d92aa2c5b90fbe52e24a1c7150ae6250a955c56325554a8e2b292a2931b04e44c654038afe500a0cdc1c503354e8e10793a2a4df1f64937520d88ce4832aa1c5d10f41249e01a8926a6971f749a552738aca49ca932c5d924c944e62b2913893c31f744f05541a45a1f4aa9fc53f0f7554f6388909e9b131e146c4553b86be54e63778720aa6f287c3ee8a1a8d871b0c27455358d5a54ce2089256aa6318fc39053f98cd64fe2a97c29b1bc152b638094acaa5b01e43358db2935b16e42b189acaa5709ac18882c0aa53109c21184d0aa4f1d6c3c755258a22143c197530d8f7214fc986552384ea02eaa90ca470fbe2912a8fd51f174a1f7c5d1551f8fba1f6c5d05437894a50daa8ec69f0f1d546e2b9916081ef03dc35b910eaa33011ca4b55178d4612faa8ac4a90175544e1458f92aa2316e43c7550f8d5a4fdaa86c4d1094a1412a85ceff1e860a3c6f65509904222baa83c5110a1e0ccaa5cc75f0d3e52e28d3c5df234d10fe21f852aaa0b22ac4884d85860601e46c2550380f211daa80c3d916c553fe97c814ca90b1d9ca4254fd83ea26028bfc553032e45fa982c311260953ee22f8560a9f30f7c98e52298d6648a484954f78622146a901d0e924060092a7ac3d90a3553ce3598a98a28710248a154f182ca1472a77c00f004205faa76c0b301d953ae6a186b3093a113446892250b162302a74d15f0a6215c4855445588aa443aa73c15f0355539627c8b74a8c70bfca3154e3945e085c51a54e182ae537e0258186a9bb0fc49664527809a149aa6dc52b2296457a193c04b044d05ce0b98326a9b30c4413582eea9af15fc0bc8050a9ab0c440a654d3849a4e62a68c21304220f128d4c71d2351533e45d8900a99b166c3e754cb972607d454d5491893a5242a64c0bd03b9531e0fa8a96a98b0bd4a61c067048953062798b8aa39306ac8e491d0a97f07fc51c54bd83ea2a52a5dc85709a152b61f094aca9730f6c3c7547f8b7e51fa032c06900c952de02e8024864f072c19354b5899a4932a59c71f087a14c2a58c629043d52be19285f1043d52b634f878aa90312e4a40878880a310ec4aa9301261e0142a14c835107223244a89428a9574544a425351889a4d423fdc6e10ff6137aa54d4810f15529e2e1878f0b1a12e2a52c92f1299528e13582bea943354c538549f89ce1582a4ec69d1575526e0ab83ce99e310146785459832e5162a36c8d911be451c464946d0f69526670d8d8b02463972587c737161d525e157943e881b1cd42069256a92b4004760833d1e61524e3f98808a923113489b548fa9021302884c56f2211523629f9092a1f7109487d548b885212f2a44c56f26025172a43c0c31c91521639a84170fa9520e35084bea90310a437b8d70a8ff059c4d6547d8eb61d7c5b4547b893a1a62891c90500ae448aa3cc71b0f5149760239438a34349748d054778b4a13a2a3ad2e9037551ce8758244a8e30ba4274546f822213faa36c58d097548de0279236a5ff350c22692fea8d7127422688ed918223b2a34cd6b0881519e1b49465809608b2a31c6a10dc50ece104820b076551860ab8330a8bf40bc7f582911e8151762b7910922964f5aa2dc6a10602030c70a545988ba43c2a2bcb1b0b6140ee1488f429ceb40ec0f08e748987083410882ba897b12f42c184c2a20f1224883545582ae0d54197545382ae0f22a28c78520a1513e03d81aaa89b03d426d544b80ba025aa24c63f056a2fc23d5c7ab07cd511e17f8fe0a88b0aaca1f54438e6a1f4aa20c5e1163602c42d8877104f150fe05880e8a87b44d4476543b84e20f2aa1cc63f045950de23084e8a86b177c22c90f0a86709ac1785431928a451c8cb542f84420b12919d233093106263ad8188a36310ac8d885e6a85b13a422c8506a10f17843b99087079550ae4aa81baa85316143c75255925224ac8a388c50f6a16162c292549267232c49954279e164ae47c64d15995634243688d14845f09e4301822ea84b10942868560a8471a8436f54218b6e436aa0fc0d701ba009258bc57502ea2c5aa0ec2d3059e1f52a0dcffd1d7e0d0481d4327864e0572a0cc5450aa606ea995d32b282f505c14a827d1f65505e7f582891f21505670c85171b9d504ea09829b05023e9aa09cfdd051e3e220aec19302b950467e48f07053e3f72a07c243048950360cb806ea81708a431f87a0a81336a481e82571e61501e7e48fd10a2e3a828e5c5492395263602e803d0135262e4ab919907591a6628485bd11cd14664c5898d0049021e28c8472810b02140008086885b1a6421684b8a80b1acc3dc918d25a1500e0cb808d037546d620791b4a57b07ac0f6859d257950060d0841503d94ffe35986dea54716f4951536f85424dba85ac24f21694d4e3ee9352a58f170c96352318fb248c289dc565227545962b291648487083c12153fd82960c4a9b0c28126c1066e0cd81e6a57309f495c44a38842128a89ec5e122794f662da93d88a4f18f4293534581624d129fdc041044d48ae0d0922aa43f159c90f421b840a086a48bc035122d241e1098906a7af15bc9eb52b586ea4ad2194c3290e614c36359930d0f6d4fe686d8901125e1b8a878c50b21e14fde22684d8a7eb018c23f8464927b127449e493f893a)))) (q (q (ReplayFast.packedGroup 6 0x557440080828ab7156c3ab564d8eae1cbcb25c729065d293e25b8517149d592628b803902df0544374834102dd591e9228922ac8b1ab43dc5275a4ea086ab1ad63525454c460279310ac8748ac2d7921aac830434a00563fa2b6158241fc18f0e4e101441f55e1abc24f62b1ec6cd0dae34329fbcc9d0f0a32c28f6c40f23d94afe2e383e5257d481690293f6ac77174caef563982ca476ab1bc5d10e221e82b1ac8d9119a491ab19c7e5241f1cac90756318fae4c6ab17c10d23e64c044aa814ca3f747ec3c7548f906a20e446489510f1e1e2c2c6948ea3ef07242d843c1878247daa78c5c129e155063959214a5934b24aa0405182fa0142b16c7192a3558ae01e80992c53004c07356278e561f9490a51a3a3460772b12c719235956de0ca88e12b6e4672917d22f2481588e385871522a1588631c87568a5315f429452438ba6490a98ac4cd2629519631f9465078a4c1c1af86ef10ae4fa2b0fc63f28c9533639594cd2aa1555e3139556ac3b07243b98413079556f632586832b79586e85e90a5211a17d448d47ed8fda08e2b0cc41b023a1f542d585af09d215740f75617a56e0aec28d5615a48a0b849705613a27a2772057c0af01cd584633f80a701a642b4132560f8a1e0cc2b06c19503cd20fe41f81e2ac17146cb04d60916060c04501560985fa0bfc50d4fd99faa3f643648fd6a7b74f6c4de5607a146034ab02c129024a34c29b9c46f26e54f962f093e4ac07065c4a45601848a06c487552c1814a049496055ff896e4dca960c2a10c5e4b02afec28f1dd936fe241806308c934ee69d812f1b7d45fe0c9917ea57315cc223413b8276079a778cef125764ae47c24ef19e063c8c1418ef0abf7071c0f35451a8a2415293bc03b24ee10baa1dc02521d250ea89cc42b227157e60448095036249aaafac1b32be957de15993faabeb00fc09f944aabe718bc150936cabe306549f955ef8d661d6c8a98929291b23348a3948cabdb14fc3d9551d8b8e0f94a8e55eb807e061aaf4d131258d41ce839931693170c5c4c591e6abcf1d7c1ee81c1075957960e4840f20e1578e12f82bea3431d7c18b83d723415786ab288faabbf1db41f887a6abbb1fd443455db92aa536aa2ec5c912aa5172aecc75b0fb21ecaaebc0db01c60092aeac1a103d149f620f927ca1cf439c48d55d38e561f4a5dbc5ef0bf62edc10f55d1aa3e2e6c5cf87d917394e5633f9394ab9f122422050c58a2e43dc8628704ab9b15341c98ebaa95f2194425887f295d572e14f88a6a793557c116539385660d8c1144ff9814e3c6633f82669e23195c75dc65f048a01ac2b04eb18692229a754c0e5015e079a745ce8b1d524f244f94ea983e607d450c4e8b94ae4e4c5004de18026002c04d4dcb9b9637840ea81d71be6091c7074dcb9b9637240ec8e849b97372c0ec8ea1048e3a3a6e5cdcf048e372a741ce831ff23aa41a283371d6137860ea81d71bc13a0e7418e8b1e4e0d047884e8b86720d1c78c4e839d063a1419d8e8a9d533fe4754833f1d753fe61a48343067a3fe299dc0130016025a998d33126760a8c1468ddaab931b349d555c7828a00f424644978372125c04f416d82a205b2ae2c6e90645570e0548b2301fa205c43455c1801609b411555bf90b621acadec23900060992addc40526994a9e3ed92a6ab73451c46686b32aca078498655b7828207140f351378d9e44daadac11d280156ce34e849d0b8e1acc3ad85d9089a350c91288cf0a7623144a388e7097e074c3c755b1840227aa87ec28921f924ee504820116751c1e0a885170dd205b449d8706aa1305b4a848432ab5f05440b555ad8492094c7ab55a5ab4a48ce9198506ab5756acad68e8d06723c6aad6c343066e3acaad5cf291d7a0cf47fd55a99b4611bc81155a788b61262913c63d244d0d861b08b1eab4b15f42bc8506ab471b4436b9058ab43002400a81872805567e195906502b206eaacec155039d566e3599564955716d42db85bb15554b3e38092ceab3309247af55978cbe091432b8498ab2b02d41604ac383ea2b0aac9c8572b2308b431d8498810b189c237808526c610ba7bac2c1044d115622984549b533f6c7ba824f049a091c81e8da91e62563e020958d8c7608b2ac5c5110a16061aa15c57502f250aaac4c6ef0659561e0e1818f07fe078aa32c37528c956163138905085e22ac42a555d8c6a2124455955d043954be17082c0a6934d24a9751ad8aea46b2028c57100a11a363468278999754946655583821a102aab2c8cd228e5592a46d48d0f654fa69f48720845f0d6415683b92ab60cc400d822eab030daca1c557f84aa4db2abec0a5019d55ee02c8238aaf3018404e557783b629ea9a4d57726920a441498e2aa69355dc70a829d269155de14f82a1052a383aa97d5772a5e37741519348aa5f0a64a9755779e16379c14b8f22aaeb43ac93555738ece17343f187a4870f1c9c1c3557187e254aaab7c3f3135d55b62eb85b724a555ae2e887670f4155a60aa817eaacf142c287872089ab14e426a88e6aacb137c26e853f2409558e0ca81ecaac32a1459d81f5159d557e0068009065e1834122555d82ce10c2aadc00d00160ee415682790c260cc2493c62d096e249aaacc0290c4612dcaabc46f085d555614688f8aaa705a41ef8dd0aaa315e43f291d4aa9f2e643ee8b94aa9b) (q (ReplayFast.packedGroup 6 0x4bf29dac229044e180c0058278a19718bc9b849c78afe024c0dd45ed848e04b4182887510961fcc83085ed2af5271607d8811100926f60ea90ca933f4f1c9da498f8d8a58624afc4b7204514662b1879086eb455c1ba852a83a3491c46788c50b8a12742eb842b2c6a1a640e884ba89bf137c4cf93e10a324f7c4ee45198a32257c2e489c7130a06fc4e285d70b9a27643ad85cb1382127434c8957119e275435990930a7e57624afc519138a50943eb89d5131e17744af93e709fa13ec4db89bd2b762702a12cb130a314f7e28c84112c65146628c89ce89bf4f7c26f53ef8fb25a2a26fc98512de137c4dd968503fa25e29f5c7d92b654f7e4d493e0a7ab157cae653538b6e14dc29f85e7246a424a96dc8fb27b14b0e1f892da92d315f424c49618b6e12743ad93528a3314644b049678e561f849ea4961a58625849f7896692c325a4961968512c126469ef8990a40b1c9c902497d8d661c9c3d94969a586137c4be820112d148163599204a5874b0c9f0c4df13754cc633591d0a58726a45e152a78e564f528d8c0e12ae11c7698b9235248d008e211801100464f5c6b8871d02fd3f063af85d7093a4b0a4f2cf431c920a1c7da49a19f423f4c141903092e325c44b7498f92de07cc4c2497ba7ae4ad46b8497192f207f44c245938ac646c226fc59309be4f844e749659f9e0ea47e0496192c207fc4b248ef92e226844b3820112f5225e9f593308b27137c2c9884592de273c28cc2011309006600c898f0b8e170428c484187ba4b1a00cc5b90031164e26f89c5139e108c2c989d926ba185430c861d0c1e181c4c28897228e211442085812d7206544db91e72c25225e4e789c70c2a186430e860f0c0e23ec9ec8845a7be275241ec5af0f41164e4e7883d138213e44de85690b262612420c1f5133d20f64e7898503820f742c9875f139e185430c861d0c1e181c299956d128a27549ef92c68b2716e43af858103ea267cb5c8195136e584c20092a689bf27142eb85dd108a4f9c4db84df12de13ec8a089c113aa276424e869d130a1d7c21181c10b26271c6b885c90e324c6caa889b30fae4b5c4ee45938b86142447788c9097210aca9f44df8bba4f9c4db85d709be267c0ca89852c2645040e0876513b2171c41e89c1093a21042e489c70a12164c44b91e3073e26ca420d14113b247144ea87d72d1520f626f899f228227642ee93e7136e0654b0984010af250944c284230b9613dc8e289d5137a1f5c39c89951ae20ecc4e344df89be45044ec44df8bba4f9c4db80f52b0e2104469883d03861d7c26f89c1093a170c4f244df8ebe17749f389b701ea561c2e589d509be55444ee4845938a25e44c296c1138207f442256c1ad82271c4bc89852d8a07f44b756c593aa42eca9fc4fd13795136359893e92bf25e40f88984908b13ec4b744df908a257c42088d30d66100ca9f84dea4c7159446040198b7616d400c49e58bae239c29c944c93c7063493191e6932b1d9435987b68a33108c4f2935d13c5006621180110046007c00c851926ba2652b61c41916395b06211801100464f5c6b8871902fd5afe0ca913cad2f1c64b4b56bd8aea14aab5dd3d706da35c2b4bc5752d2d5ae639785e3034250925d3c5a70b421582573c56923a1288e5118ae701ea2e9a79cc59d1e714ee69dc8ae2ad6f0accb3948a58ba2455a35cc6b9114a21aab5ac04b06de089ab59c62508de43daa9dc5790fca1d5a49fc44d085624fa9b0c69d0b8612749b084dd119e23344628929097e04cc36f53618d3a170c092812d22a624cc25f523d8c7e54ea3f8c2a718f91ade33f93608cfb1334073444f889a113c3f846658bae12744749688894700d406943b392ae251c2df94b912b624bc469895923c246643b285d90aca14240e083dd2bce42e41d988e7258e1e3c1d786e90dfa108433e80ab04ca219443489090946113c35b8665247a4742b58d5810ead5abe6c096ad825a34f2b55c37128714aae38092aaad53081c325890ca5e74bcc11656a79ab6093476f56a59d7a5a8e0d48da2ad4307640eb8dd2a52b436c2269294ad3f1acca4655e18d665782b4ec6c5248131b60148c6cad37113493956998fce4762b4bc17b0a5d5a5620d9693821a558ab48c17b2c595a3e38c9108a61b451c46686b326195a36a468944ad171d6c2e1869d093a1accaf7948d02665a2646184bea5874b0c9635687832a04340f35685832a46d2b41d26f12895a0608e89a6acff44149b85167808a459c0c0483f8aca03d441f567d8b964712b3dd30f256559e62e59550aaeb4324aba40878aca10ac2268086acef1cbc2b05675892a141a448c7270eca478c44887ba86c31bbc1b0567386e24cca909c03f2425417e056905eaaaf00bcaab56718aca1472940c72b2ba64a043e7566f8b365542b36c41b299959ae0268442acd306dc0d78560accf07f450b566580f6059489d5663a6661e8a988d3332622089ab30c7d72389597e1da83510659423602c908d2cbb03ec40b8858acb7133488356598292133407544c980921322b2bc5612cab0e54a395653a17a2412a84c149062523ce10480a900aa1faa383c5170c5a054438386a32a111aee47986baaca315d48ab4a3184a21924237802f0c5a561448286a1146143de01c90f6ac9f017c0d88096a74b05449d250bf815a42faaaec911122a) (ReplayFast.packedGroup 6 0x322c10a96df00e604fc02e87f7191a18a404b809b034a119c217816b296e5b6c5ee416b806e5b9c4268821144632541098c8302a20cf44d1816b06ce075c64256d9a73a322c039803d17ba5b64b6dc4b7191d5b6603996d9007a2f740ea8597273a16942688a6aadb31fdc646928b84aa092c9458c7ea73b01cc5118c950a16010c2459248827f04fc09c82be944701cc511814114465b7c13d80370fee32343148349043e213c406807317fa4e7463f814719122f729ceca2302425b7c13d80370fee32343148349043e213c4068073028a2f74052939c94475b7c13d80370fee32343148349043e211c85e8a2319165b6c63187f7191a192412596d92af62ff2b6cc07300860174b6c56db80e6010c03096d98916026a64bc48b23ad288eb6f827b006e1fdc64686290692087c42788b1109a20840398517164a43dc23384af0a165b6450b47f780e65b7c13d850b26b6322c01d86351446325c60b874d192a145c50b8349043e213c45887f7164a43dc25784672db3027c6f081a502e203049698bdc992f288c03981b3092a027a511c2152dbe1ec403949e98a1614440d9803f03011ec60a58147057d1106233809e80e72ee42208c7f0f6201cc64b47b1888231fc18896de80e72ee42208c7f00e61ec4b6d4073977232344f480732db2288a039cc8d177200b412b96e710a223d431480731926191c33886c9191d01ce64689e9177201cc0948bfc80e732344f481211772095c03992d52dd2288e0978bdc93d32ee401682572dce213c400880d088231fc03996df04f6288c64989e90102015402b8bfd25170b4463149e99772119cb6c8bdd13d212bc06780a517fa050c94549e9977211bc64596d908ce142c2a985452cd6305c0dd81a913d1288e5dc802d0c52095cb73885111ea191c64786c90cdd11065dc802d04a65b9c424887308822ff409596dc88830bec2208a2308ce01ccb6f821509ca141409e82be9447324cb7586cd191d11065dc802d04a65b9c427880105f65b5c5fe8a2317ba04c4040805718c611041758c8d19265bb4b754a239772094c01696e7109e2004b6b8bfd00e604f45118c8d2dd25bbcb75d6eb17715bbe96a8c932ddb1b4cb6d56e9adbe09ecb744a2384a600b4b73884f10025b5c5fe885111ea211c85e86292716324c175890518c5110663f96df04f62f741758c930da24bc2039c441177231fc03996ed192631fc09a8a22addb094c01696e7109e2004b6b8bfd05d6318c02b813501015ba625784cd25ba322a039cc7f2dd2015402b807317fa318c51182eb19255ba663f81352dd15bae01682532dce212443996df04f60c1ab74cc7f005a094cb73884f100201f4b6f8215057a0afc0d496e3182d5b76b6f827b0609288e01682532dce212443996df04f6323c366830888832ee42208a232dba325e01696e7108e42f464b8bfd0252280ab73d6df04f641843198629192a1d346464c9785b20b44649939918c5288eb6f85a70b2e325c3d88a03025e2f7415b8c85191e1e9c3c18b048f6316a42d385a50a9e15442a9824918c60b44a0e82d3059e2ff464984e9190e07bc3d88a230d96323a220c5970a8a47540a48bdd02422ee42d48553028613f427d81e717fa015405296dd005a5b7c13d850b2dce213c830821b0c42110464556e7901a2004065807d03e22b1ab6ec2572db95b6628596d89653145c25b8b28adcb142c28883652bd55b8e1b296d4adbf5b7c28d8313191e0a840a48bdcadc30e8c9d2558588de5612b6fcc7f0a360a5464756dd8ea23232b6dc751192d4ea6094808093d32f749d48bfd182e0754097814313d15b66233846f296a322ab6bc05502560202b6ac0452b155b4e0f38e8aa96f00f42868511015a52dab68c27f1c553e16b688f851bf20a347074f8585460a3c7c256d19c2a3e341458fccad9f5b3c149829b05023be2b67cddb1bce09f47024ddb85060a546ed56cd85260a6c62756cba156587c8ab56c99f0241541288dbaad8f2de42158b96ad8b1fe435450b1846a42c447c56c18fd21d143d456219486505650c81fd15393fa6a0a8e109fc758847f186d51fd1588636586cf1fc1497e220925f2c4157be2378430a5831f64af7453d80664b0226ac53d09a932260188c88ab0b00bcac24085805e0212acac0ad2b294abe22692aea5bb00ec96e53a980524ea29f0c2ad27c159263189648810f16f4043489188022242b1cc5672c7151762b7945ca1fb18bc87e557f852655faad1c6db2b45164e2db8592886718d4219565f85064e52a9dc72b2a754e961a093a4ab970e24b2f54cd8fca533298ac13d262953c62b394f0aaf30d0cae550f78c6243daaadc0412af10d661ac955aad7313d426f568b80825602b19c2b52799250e2e789428d6b13b426f40f78d6a03daa75c5d929d547262b691c8a55f1594957520d895e4832a8bc5c32a2d421e0e69086a52316f494852838b7e4a0a8a1c737228552262e49488886700ec21956198f66463418746bf8d7e1a42047c195011e47cab09c03d24b14f4e01e80b127a5573633f80a7115222c445990a5123e203c13386a907ba034a96ec63525ba086aad9d0511e86095c6db557180960da4113556d8c5e4182a9fc33d06823d1a21fc5cf087d509628093e30a094f861b193b4a18b18c486253df8bc616c42a981e8a78f0844005801f016a))) (q (ReplayFast.packedGroup 6 0x52c410f86331a1d097e133835104bd17c6019803118210fae314862518ad097e12f826784ce306c2fd80310502029c1f5833506c60d9c61e8cc90c66087a12fc25f05f602f41a996168647227c1f34267866a0a0413383a9014e0984433889d2199099e14080a7066a099c1d587ab00660c8c60e8c1f06ce30ac319821f108e21248528873271e30a41748c15048e4392191c7ab00660a040538209066a05444f6938f10ca21a4425887f0432087c12a82470be217cc31983230fea0de40298a0b06ce27f2505cc67278233524fecd0f278231e24f6c7ab13fa00cc14080a7066a282c0198281014e09541238c710e9a27b463c49fd8f5600cc13383ab0502029c19a89fd199e0d9c4f68cf693fb1eac17489fc94170fac9bb49fd80660a04053833519c20d9c68f89ed8c66087c1f5c3eb109d08de32582368bfb17f413247ab8f5630440188281014e27b414080a72766313a410c24f18951eae1b185fb84be0bec05e82c10502146a192c87f2749099e1928281014e0cd42fd803102a2099c1308c4110ca0d9c43f93a518ad099e5db94af04cd17ee14080a7066a30746088367006630ac319821f1042211a192c32506c63072192c281014e00c43d5815100620a040538335064a17ec13389ed87d621a24dec363177d208685282608f5722041f5c80d137905ae6338c7906e230c209fc0bd0b2e10a42d284d10a162f2c5948bae810b42b4067407380e630d409f808502d60d8cac7416b80e630d4042813f02d631fc2d2850f0a1614442cb8c8d0f56322c1f58bdd2d163254b728363182e145c64784d1096e2c2c5a1824f0682318c641838b065d1eae2858073186a42a42458085827e05ac63f8073186a2ee41b187ab034a2084646825907d62f746478131010a215c6454085896e0212410c073186a04fc1b18bb902d631fc2d2850b0b2e18ec3a6958d192a430442b946700122f7464584d1182e323c25b851716162d0c126834118c6320c1c593c08f5701cc61a813f06c62ee40b58c7f0b4a142c2cb87ab0c761d34ac68c95218245ec42b9467004e2f7413d8c8b09a2305c0988c8f096e145c5278b25168622cc0b1880f01a91eae0398c35027e0d8c5dc816b18fe323412c83eb17ba04c43d5827b191e188c36b8821191611bcaac84b7114322c448f891526ce19c2410c073186a142c28892372152013c0c284f9182e27b45058167142d1eae64683eb00e630d409f83631772153c2a29097191612642378c8b17ba05ac63f85a50b2e323c268829b14490fae0398c3521aa04fe0398c35027e0da40398c35027e32142cb85a706d61ea464a835319060fac60b46ab895e48da190c7ab06410fae0eb816b18fe32144108073186a323c14c87850a3618ac09f83350a1659241f58c8b114248dc3fc84af01c21aac4fd830314e527a6a69824d21c120860b58c7f190a2f7414b813f00e630d441082218442146a410c50b0a2220840c08c8517ba305c0ed813f00e630d4285836b192a213464590a90916142c0398c35190a305c5ee81db027e0d4c641836b192a21346459237095e00c40b58c7f052e0cd45dc813101aa202440f81a92b5d213628b8a9a904305ac63f8c8517ba0a5c09f833500e630d42a98545034a213460b803103b60d4c64195af1042202c8798bfd037600c40b58c7f00e630d4106850d0a22017401280a31379213609f807306d230d209fc5a90b4e143c288813f07960f341c4832e827f143c288833119063214426850f0a220cc464189fd17ba04fc5dc8073186a011c0b58c7f2b1a323412c89e8827f32144268c8f190a01cc61a85a70a16165cb45813f10ae32543d48c1719161e14511c517168927f605e850f0a220cc46418c8502d601cc61a884d13fa0b04ab849fd82d631fc6428297017a305c0ed82c114e927a6646807100e630d42a7854510ae322c24c846f15d91fde23390a882d701cc61a87f7056616a42d3850f0a2205ac1a98331065e268e1c483ca82d701cc61a87f7191e0acc64282b517ba05ac5dc85a70a16165c64189a306d20dac60b8c950f52076c3c29649191648dc854812f09f227ea4d1c073186a1fdc1598c851906213464782b517ba16942cb88571916134425b8b34909b01cc61a83390676305cb0f8c948fef01cc61a908f192a1fdc039957118691fde0398c350b52169c2858c17213a322c28b87f7191a18ec9e6917b27262f741a98c8519060f340ed964915220f6c53e47f7982e01cc61a909d1916145c0b585530a8a06ec2a7854502d6198c24c8bb9191611bc28581a9149505ae0398c35008216a42d3850b0b2e560464a813f182e05ac9fd909d06c60d4c6458c8f0f52321464183cd0a2e1e14b2494f516d505ae0398c35027e305c0209581192a169c2858597056a0acc5ee8c85191e1ea43c281db1572145c645848b215104fe020850b0a220da40d9818480e704fc60b89e900e504fe3fb8c8d0c5201ccb6f82150b5214342888553006e04fc5fe81e702d631fc15f8255025a00f4b73884710a242f447a8a5118c6083c0308025283e37844fe846703c24e2c64382e9192505ae2d48553027e079c5fe85a70b4a153c2a8816b18c60b4c64984e9059e507464381e115b22b7c3598ae282d704fc5fe80370fee3234125864900b24b94b73413f8fee323494580372dce213c45896d9273a) (q (ReplayFast.packedGroup 6 0x338466a835306d619ec325889f1972338c66986e90c56145c20f88f11162245a0b5c29705365b341b18cda827f04fc190816b052e0d8c633416b864204fc285816b2152227c638848b04b22ed20b5c13f18ea0c8410a8c1500620c8c63b8c6f0c5a12dc133891d123e42844068b2502d6076c09980d4864304fc60a8031064631dc19a850b18620a4c12a825318e22ed49ad8c6f0c6a087c42887f918ea099e366867b096e1a9a09fc32304be01cc19a850b07d600c409f832104ce0b74b6685f304a6201c2aa935b06f227f4453887b109e302c681880d014a049c25b80ce93fb0cd4680835106ce18d4662910b1a2d21ee285935b066a18bc45386cd0cf6213c428880d0ff21a9c25b8c89180d201e19a8bcd175a2f2c09388a70d9a2124439830a8be75b3416e8c5317f2049c2f98877189e1b3418545f3824e0294018880d0be6312440396cd019d201e25b8c4e8be7203409380a50a1618e4b6680cf095e573a133c13f2d9a04fc19083eb00620c8c12f80730be6099c6298c4b0da20b744038bf88c8b21dc185426780620cd412a836704ce213c40690f305ba30222f9c1d507d50c8609f83eb0646097c03983350be61914300865713fa076c40580310b4e154419082dd05b61f5443d8c5318962fe43688807824e201c879487b8aa60b742d482db03de143c2888255181233bc879887b10124e8c4258043043e18d467f49fd9882095466a432186f227f41c58391187a0c8462249fd86f209541c58391198633bc190c3a50641202e405825504a62f1a405cbb104b2312a322c13f0be616a405e83eb0646097c03982fb0b4e15442a982dd05b61f540f7839b048a018440582c510f6076c3228c4090f729dc541840514a5202e6228253178119161298bbe827f0fac12f8073042202f42d2850b0b2e191409f89fd04da570484e863f09a20d8c66d8ce319a60a6c594413f8c8a097c039836b10162efc5e58bcf055a0a6c84e813f1789202e322836b04be01cc1f5825906c600c466d8ce319aa0d4c16e889f1972300c669820b02a2029402a841f0a2e1fac45489168c8b097c039864507d60c8c405836b03b60a5c108850f0a1a27b430f95c113fa2f3c137887a93fb14342888041270527b6111851a937b1e14687480b84b20dac0ed82970062202c687835305ba227c6648c0d1a0a082c0a880a500aa43cc20f8a789017165c2d383d10f52076c40582dd113e076c2858353137a33146608785164d26f6098807103b600c417d80bd0a16082c0a889bd0a2e053450b49bd852e34046038785014a0154879899314f1227e28584892151202e6868d090d9a1e1455f464587d60c8c322865710160964686835306d60d8c6618d0f19aa082c374829703b621f666a8d0f0b4e165c3d48d090d9a19ec3c2862b0d4a264c861480b8cae0fac19185a70b2e202c5e68bc7137a0f4414b81db06a60dac5de8bcf04161ba45e587a90f0a264c868487b8a16427453e85171789202e300825f00e60844286851110f50fae12f807304220cd4286851107d6202c3008657184a09645d7887b80820184115826d0049202e19a825f00e60fac19182110a1e14344058baf04b230941b1863b183a187c14b882184de146a405c211017a16a42d385a50a1a14442a885530b2e0104030802505ba0b6c13a826d0faa07bc60f909d184e17ec268829b162a2b342018b2a87d7142c2f88c11052609541298c25175e0b749ad8bf7184602940938635043e213c40685fb019d0c8e12f807306460fac608880b048e2082405c3230be20fac608829310162fdc19a8219109221cc871482185be30521f5c3eb1017097c17280728c4b091c41043eb87d60c8c14b82fb017a18923d5c24f14a118961e885f9858a146a1f5c3230be2097c039850b07d609ec31282070f562fe46208351187a0294093805902a2313c2fc824d049e2ec4625935b1892107c25b907e8bf302942fc8805191117e602c8207217a1fac2fc957a8f5709ec19a82470432211c424887b10e6438c601835106ce2ffc60681512b8a0dec1718c048c4b0fac13d83230be2097c039862506ce0b7c6188c7917f631d405281271d62213c424880d100221cc06784af096e31bc3d58043176a094c87147ab8a16441c2218c7108ce122c12a96d71769189616f8c6687d70c8c12f807307d60b7c61882930a350fae19185f104be01cc05e85a50a16165c1f58247049a093c6208c4b17620d9c9ad8c572d9a189462743eb8d1608441f587ab1a4631023d5c0bd0b4a143c286850b0b2e0d9c6918c571896194430f96cd189e18e4312c4d1165231221f5c3350c9218941a8836707d64e445fc43eb87d61924abd8855109255fc61e8c5702a221f41718c448c4b3104601829304324414abd432384be01cc171836306d60d4c12f807304221a2c44f83350aa2154c17282df072e27b414b862518d630546328bfb0062076c1d2832321e5189614b85a70b520f243d5880b0c491eae6028cef0f56093ca498a509017076c4058bff074a0dec543480b83b600c414b90f31016203444e887707ce438c1d2824f198527b665c8ce3183a33546678c0318ce054443ec37b049e294443e95c4913f143c28686510c76187a312cbf7184a189461347ab999e307c6688c048c4b049c36b90b48bf7309c25b8c228be70a4c14b8c4084cf) (ReplayFast.packedGroup 6 0x3d0a5dbcbb71917322c15095fc991737741448df8990b32147824c8998ce0a0c7444c87803600340724c859fae0a247c34c8380164c9263fc03f02fd31de63b8f2d04fa3e8a63bc28325cd31c631f927e8b2b16542d087a098d70a247514c679d363a5c14a8e7e98cb1274948429385f64c9c14a82931c91318e36087332a651dbeb2182eb03d91bae3b786eb0fa9314e3ec8bfa986b4c6c0c34c31878a46ac1e54c298eda306e2e987a8982f012ca3086050459302e39587ce981342542ce91c4980b1cac26b87ce97ff180430592fa8f9316ac3e484e897fb174ca864bfba3ce0f74af44bdd8fb2231a5e6c3fd23412b0e5618ac6958b4664af34ac3958a29a2532cac314c92f1e222852e950f1a745434bc18ece1f843d34bbd832a06ea5dcc773079d2edeb678f0b1f1a0a1c70a4aefa61e089a456c62d164e22b43544807900e2bba1e3c3c728ad2ed60aa959d07de061a5d6cbad176a3bcc1478de2976b0a841448dfe975b38d479682871f452dae059911e968735c4844910896570d7ca1c4b298d924eaa593c62d006a10ba429c07d10a64e6258ac62904ae4182579c25115e52c2e0ff807c95ef52f456a46f58e121bd2579c02922452bb62b9856095cb137c97b86c6950f163c2c891fb097d2a0e9898da28e3f1c7c8af45fb8fbe17ea529c2bd1de2146a528c2dd02991dc63b7877122a24bea505cda11b461dfc6ce48f183fe07c457247c18ade4c221d5d01b07563fea3dfc0bd2bc51d66004921087570eac7d045fba0e64b1a26bca0b0bf6294c3b787670ee616bc1fb88f1150659bc26b87c114a20de41968ff30eb2425456e47598f820f7418b8ff30f7e3fdc65b87d70382171c2d78759040242545008adf150e2b5486d88fd128e55143c7851b0d9a0c447dd4a8789f213cc56b8fc115b1294626b87c12cde23c4505839d0b5e2d4c0fa909515a1135eb378a8311e21d9c3b983f7141617ec52983dd09ae0e745a98a5114d707d45684a51aa960e744db85810e561dbc3b887670eb2169c2cd85e1032a15845aa954d0a322d44536861f0caa116c8158b4b0cd62bc226bc8f109ae16bc52844d7941617ec52983dd0ee61dbc1bc832d0ece0fdc541831719763fec65b966f0382171c2d58759150e07d41ff8ff31d16273c4e5906b0f9222544478ff7108623ac4a2958701e2135c5c584f309de13a45cd8b751702112c22f86cf24e629ac8b54a878ee61dbc1968ffb15ba1f7c56f45f3ac3e17ca191c3231add2a0e47885af0b365544528956091e32a0c2d7966f150e23c451b4a87acde2a0c50585af150d29ae39587590b362e4c2b98a6b12861f5c5c0878f159b1a745cd4a87933e07fc9158b5295070de41d04a7da636060a53cc16902c6290253bc00b23e129d69bc81fd14e707cc5164a6d8ae629aa529ca0b14a61dcc2cd955103ea2d8a529c7730b36294caa88b6294d7264c38a875694a7282c0ff87730b5e2b4c51c8a5188364252527c4f71529282e5058a2714a22a7c5278a0b144e2a142fd8773151a0f5c3b383f70b360e7454483171ff61f7c8e28a9c949f282c5138a850bf61dcc546876707ee16bc3e08a51073a293a528c7730ede0e741964a4f95123fcc84a8a5694973dd4b0b4a0b8b3655440d285af133e48ac1d0416782ce2a6a478d22b133d17ee2fd8767154117ee505841b141617ec4784a0b91e21d9c2cd8a0b173a47143b38a0b0fca2e72512c1f31439282e3b389fd83ea2b824c9c6390c6e455a48bc1f115c123c64788767148d23c60ff87672cde2e72453c00d0135227e1ce899e90fb13d4aba487ba56e146a3f6c0590c921fb2403caf3062e2bda191c3231ecd1aae8ce81ba8c4b171c0e091a3217117ee2d790948be7215c31f93e88be3012cac643eb9b0209447e5432384ae3b7a190c1a1021a07ba10cc5112c1d05ae34e8a7a827f0cd409f816b0be20c841918219109221cc87243638c72573a191c16b182207540b5832318a6313c366813f14e10c86b66816b86c605ac09f832306420fac2f98c2503b629a22f9c323027e05ac1b1832107d617cc53481db1852309c2fd86470c46099c8ff90dc8bf7142c6148c271846191c91b90a9095e119c90045f385f61b5c68a43eb8a16336c6708cd52c7a19ec32386230cde244447b82670d4e1aac6694321852e0a6c66d425f984e345c28b8d0082d70d8c44f813f0646097c0b585fb03b629c41908d010a1629b428b836b1a2d0c8625b86cd1a0505ae191813f02d6097e05e85970b4a227c2688cdb19c2334c36684b7161905ae05e85970b4a227c268813f03b229aa09fc16b027e0934123832305f602f42d2850b0b2e097c608862518a62ec4627935b09a2312431684b704ce24748508b2518ae0d9c16295771881097e19083d102d604fc127824d040e0c8c12f807306a60dac1f58c251a1a330c68781db0c961ba443e43eb8b2e169c1e887a9017a169444f84d10be62ebc5e58bcf03b60faa2f9c0bd0b2e169444f84d10b4e0f443d48041193217cc6138cc51a2e34040ed96490f021d4468d45f3840e17cc6148c23183630ac325867b083e18b413386e9218517ce108850d0a2200c40ed83eb1a3e34143168267123e09b4406802521e6017460643eb840e1e143158993156212dc6818cc10c961b3433d86e9219d0c8609f824f040e0c8c1b18c1d19b6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a0c29b952312895bb61ce913314595bae5688ad315c64b5c56754b1967a52c45b256e9947228d451b92d714915b9eac78da2adcb2cf43808b94adbf1a7451e56dd81822beab6dc2a11fd932fe0d084190e6a32fab6cc14503751c1e01c8706ada31d6ca8e56cf85020ebab65c5c10b8a2dfab62d1d72cd62ef2b2dd6a910b54e4e9c991c4a913057ca44563981e2269aaf7c8d32125482e25287372415484e909945c8cfb012433e50c5807243124c5c76513152ca63118b289bb7174c2684c8b99160a6c6ed55d58c4e57baa13c14325a94f562a993d486b70d6caea4c138ee6509a158c2b11825305e1ae8c16962b00b458a4b27896e2c9a37ac7290de9584e09c96128643105419055cf8b8258e2abfc6292afd113e2ba95ce87670124b2d40f98fb20eca07bc0f901ed1086210844ea91f170ca475203a9a2480aa14c5c3285148163ee9204aabb00dcaae517f8ab245fa4c5c40113151c762b4871ca11b02a4846561584225852a3fc56728fd5a6e75b81d51c5155d62ee84f709da55d21b9d12506e6427ab3dc1271a8158be84b897aac53106c3b85617ad8a2142b07c10d2a9a58baafcc3652bf157f60be843eabf30d9c88455e98e6a263aa7dd1270d551cde2ef873729f547de980930f057d1aae0ca88e10d551efe3df83aea32b18ac9d990a7a14e1c12213c425084e47da3b8c77123292f1ea8d8bc6abc7142c43ec5dd09fa21f2aedc7e7263540e67ec95a320721b4c81e556b8e221f84ab555d5876a4192a19c26b286553fe8ce94feab9f05e421f4329865253be8a8953280474d7438887e723b2008c2e685e30e5e0e6c0d08d4f14da53bc23d8b42a9df1c444a194eeab8b1f9caac54efa9de46f2ae0c73122a156760ba81792489473e396916d2102473aabbc8970a3553be3b591770e2215cc285930929de054c8f4916d0ca61d5aaacc76d2c6d553e87683a0aa9b083c10882eeaa47451c8aa550d8d6658d297cc4df25f14e761b28bbca4a7175c92952f7832a178c93892f7273a009222bc5970b4a13420c8c0071212064422b88c0a98b038492154bd8cb64212a58d2d716a94e769ce9602a5370724207929aa95f0474af854a58cd65a6a904d20923a1524e31c8676a9071054aea51fda3fa147289fc8cd227d52063358478a8675314a195165889a4592a3dcb19065d515e20d944725c2137c65d54478836263c08e855f03d950be6ff8fd28d2316643485427882607241e753e9807a378407353cf898e133c2d853ab857a3f0c160526b802a064c93553a5857a497416052158e5648544cf51518d8a137c8a853a3a2d648fa1a6c1690e020d3284cd09921f94e762d481e6a72716740f353918cd61b829c1d141133d4dde2e687e10ece4cc638987a0a64b25143c752fb8d8a54ca97bd27102320092973c10700dd424620992ea89bb1b7c494892b119a251c84884dca5cb13f45b952dfacce290295dc1f1148141fe335907e958b2b144ab52b7801258a2945d42d0a0549fe2d585ad079149d60649482a4e70f742fd522d8e4e16223c9d51d294a1e4a908c9452a3944163599618a1c7438c1ce9104a1cb4b8492281eca1c7480488290e516a2438c1008a172d2a2e6496b839f1671438eaa7918121c548060fa8adaa1cb2a6c8728b60a3f7036425481cd020a548a872d0e503ea47ea8ffc0e3285d47eeb428ada98530fc46144927a14a249a8fbc4e909bd47c625286c5245a54ca8eec66b15cd474e13782c0a3571cac3ea51a381b24772891c11d09bd442e26682c4a20b07fc52050e5948207fc54d50e3972e1f7c5ca50e18806070c3b283d71315437618080bf1c29433635995b923a542268669088a1a3434486e8f210546379286ec29f054238a2868ce3d1e6e0a7481250cfa4220272866d0ab06e91e263ad8727031e10148a2895712b2251c446878925be1e3a2c4d2250b1222fa861c6b30eb6170c34e849d291a230c4a29480a183100c4ca50b98ada01ec9985089a61e5b2ca1c94e8a0ff1a84a234bbd8af62ef2839d275086541864dc89d707ba26027fbc4cd27ad3fce2f1832f0656549437991f69f87011cac64a7984260834741416794f2059c5134f91965e2cfc1ee8a849f1b374475c828f1d313e166d18f2904ae40aa7bace3120620a3c7d04f0ba25a1e8a782c24b1edd3166677931e98af16741e64c3f8aea06ccaed4c3d837257e2609c0b1223d30461a48fc294cf304461e834118ad299661f8c1306823162403c80714ce0c5c5324ef39c8e0d047104ef1a5661e8a776c009002603b2754c76d079937fe6ff8fa1052e382a6ffc28104fe38c26fec657298537e67788df91bfa09fc14c8ef89bfb3c2c1468eec9bf33bc495d829f284d37c63a687a29bbb02c413c455b8a92156a696c36b2cc5348e00e93ce9a3f175ca3d4d0d9a1a093c1268d349a1b34b412c8df49a0734c46f882511c2533de7c28cf71a060a04b684d0399ee3e7414b8e0499ef0a6414d82831bf933be00d800d01d932266448e80991b43041138041029906d677f8c8d1e1d06b60da958b0359338600a8009030d32ee92292fc990b15d465d4c7798ee3212668c42b0979330e01e96131d512edeb678bb69977174484b967b114914c62e88530992b3a5c14d8dcc99273e44704829b1f65323e6478281051e3a8a647cdcf05063752646c27d0506) (ReplayFast.packedGroup 6 0xe745244087810e1a4c1c2851b010e031c349c69317462c1c0f98a1f09f613f427a8b8726362dec5c894a517311a4e5d28ba30ea22c1c0f98a1f09f613f45c3869d16f619ac81240878a36021c0638385a54207ccb808385141a2d5427d84fd09ea2d345a584b9a7d62d3a1c2c5c70f12465c4ab931b238a251c2e591290e025b9434e8b7e818f1d243a892a103e6031cb80431989f62e14a458b57174256ec27a8b8e818f171c3ad80c7141a2d5427d8b4d0d3a1e3c4a288cd228e5bfc0f080f72951031e2e381bf031e101439391970f12255c4ac895b12ba20c44a3885d111a234c4219129070a0e1c1c181e30e021bec37f8341067e0c64078805903ba02f406380a50d261a7425c84fb16fe172427e8c3f29a912e64b68a171426280c884894309ee08cc0d994671422443c485866b00520972043cba509722c1c5d181f3143e13ec27e84f5170e4c6c5bd8b91173219ac3808086897329245d287490e821d445d181f3143e13f427d8b870d3a2c1c2e38b7b0cd612e45cc8169118e163494844b989f62c1c2bd85c9097230fc8849089168607840d786051b5a413c81b8f372bc6572c19f9598ae032d5c50e8ba109f613f427a8b8516f256ec5c756ff8eb61edc35994a989ea2d3a4e9c169254503de35992d0818f286c4e984fb09ea13f45c18b8d16ee031c07b9246a543291c51b8a450b8e1e240f9869d13d613ec51e44b989f62e1c27a84fd17222dec24e92a1119e23144a394a9097150560f98a0c9a9f450459d47c19a9e1f040d2914115ba5054b2083a0a4c31704284907711ce573c24d9260a82b1f046a7914128295bf6b7e8a0300f62842b7ec07700ea2be2b7dc1fd14355be6aa38b5eadef1c440c156f583fa2802b79c1651d7953ae8a3897c9a9f1f046a78add16762e7c0fe8a1929d64b5c4d48b62a9d759045a952e589de2e2a6a7cd4f159e2b84571875b28fe2b6c0fe8a0125ca2b5c56f90c3264b13d456c52e583fa13ec5004d4f9a9e2cfc5a085c70eb607f450484f509f62cdc59a8b3d0d661a74a4693248b1315b439385889a9f353c9728b9703fa287427a84fb171e2e145d090bb291713f45bc52e5996e1d6ca3f81fd142e13d427d8b8916fe2e549f592e49a9f32dc6a7948b03fa590450e548b96ae063439381fd143a13d427d84fd171e2e145d08b790ada53aa6a7ccb72916068439781fd2dda5bcc6a784fd286a284c8618a149a9f06843978d4f2dea138ca0056f5ac821402b79d64114355bb627b84fb1436068450884ed142a49bc45a90b91405522e65b81fd2616522ca9184fd1426430c2788a14aa47548c5088b6f09ea430c5b855238eb6171ca9184f5141a284c96b869d141e1e3c4a2914724765bae1fe9683823a4baaa91c501245a2d3c96b89a916bd48b62b6875b0d664fac226922d1699522ea5889a914354c2e3ad84fb141a4b3e50d921f8e4e13dc508856d09da28542c4c6b3089a162265bcba5196e2e6490f8701226a07f44a58a1f0f1613ec5c3869d174532de65b81fd2c82287a65bc5c9174a171c2bc81a516b22e8c0fe8a1f09ea13ec5c88b8713520fdc5b481c1062e3f0465b9589261546860fe8a088f831f048a08a430a362b748918b9f16764b5caf28b62a0d74b5c50647c18f8241ac8d052838ebe1e428d0cb3b14862e7c8bccb6325ae448e1ce8b52a0d71f0456e8885ad0a290a3e0c885224641ac1fb839d148e28d452487c11482060c0b392cf0e923af23e0c39d082a500497080f1023a1f0451f5123adda2212835c39d14592216a4596e92dd606541a68e5f110a41ac1fe9563023a52c48918b2d08022cba891d12325ae2d445a796832505448e5b08b5f0e0249bc4a29128a0d741ac59c8b2d24762cbca588bfb166a13ec27b8a0901f22cca835d06b1692548c5a8506ba4764b5c4ab8b61128e26d63809128910b26d40ca85c9110a50ac1fe9563224643924dac9b9136a4b5c4d84e5f96ce5bcc59f4885a962171c3ad906b0e4e48ec72f8957165e20c44a381c117f644a459a86f709f613dc276910914122ccc59b815f110941ae2e381950b9250ac285857b0bba2d240e0906b105e24a44a29129258e1bdc5a6910909f613dc276815f141a2d2c5a781dd0d662bc40999390a0d726dc4da914724de45545a78723023a49c42b081e708c245e272fc75b0b8e065439392d7247626ec4dc89571062251c894878f0dee1a748848b5d02be567427d84f709da079c5078b5b16be06f4442d6f122090d361fb8b41174a2d645b483171cbe2e64941894b110a0d3272fcb5916822da418b81c128fa171c4ee89db032a1724a158ba321ca0ff48d0906b0dee22544479109106e25140af959d20ca4b1c0ee8e5f170e049427d8a1eade74b5c5ab51298b8e44a2b77cad125ae2b8aa45d6ef23da2b3c5688ae115c61c9c3ad96f3150e2b6c944856515aa2b7c4be942989e22b62543c75b0b8e2b7c4be8ad909ea13b45008ad701821a74543878f285207744a7815f1196522c9eb56f38eb6171c4ab8831128e44a43c786f70e022b6c884815f15be1a7456b84fb213e280456a84ed15b21acc882844d244a163cb78c12503b95bbe51b8a47146a292451685c70eb6103c4d392e101e2047451f87c114821c048948945228e25f452247c18b8e17243e086f7148a44a49188944a26344c44be5523a512)) (q (ReplayFast.packedGroup 6 0x255c2268453106241dc47381dd2b9e127c01a927c958b59045624b4396be5be4a464ac596fe2d445fd8b94950f059428481c10b8e4b1c4a2894f11d220dc8e381dd0966573a539d41515a1210e8f38401158910fe56981f3141d03e68f3840101f103162ec88e7119e255caf684d8810f29cc4f54023804606940628087108610fc0c14843810e03141a680231d7a059459c843fa6362cea09dc1452d45021e043834d018a008c0d2843e818b0c6406287e71675031618c834d00460694043827b10861f9c062818314ee174409d935d0e22425c53ec27b20de1ea43468df8912f05fcab49452827706940c185d114ee09ec9ae87110ae6425c02693092ad2054c09d827b20de1ea43468896827704ec4cf40c5810e008c1a683190fce058c0628ea117360bfc58040c5810e008c1a6831910861f9c8bb8b930242058c0a480c4891b07c456f40c584f6554c2468f8d018a032484b917b27f60b1c75a8eb71a8e3a3c237955700ae09449b2484380460c640d287e72c410c664218319069a008c0d28b3b2636060cb798b389087021c01181a5069a0c6421fc1631d7a29f40b18ebd04f62c0410b95711e510c660118087069a1fa418c81a5087e210c0c18b3902ca13ec5434843887e0c6459f81a504f62cf434f884309f62cd45439169136b0324715484382be2d0a21fd1a1063306944da827b02c6069421f831913562a1c8b48e2b019207c456b4319887e13ec18c443f887e32dcb2081a5168629dc13d8843240e397c5d08a1d060202fc1898e0e9cbf07f4b764b438e92442221fc1a5087e26d60c18163150e2d0c27d89b5143e348e0f98ae2968732dc27d89b4950f26ac75c49b583fa28744858a16891b3a1475c82a11ba110fe4da848d087e397ca5881fd2616210c27e9522891b26d418c81f109fa13ec5708adf09ea2b549168ad8887f058c0d289a904f658bc2b78843087e29dc9039349112e0b2c4d3443f9d0a3ae421f829505420a247508dd1091a3a624daccb70dfd242e3ad947e89830934775434d80460694043827b07ea13041a69133133d1bfe0f88ae28983440c011434d84f645041fd431983e25bd2063c15f2639008e011834d010e290c59d83191702242c0638add037e13045c98169263a20bc4199147226a4a8c5ba839d16a6101439387b909e61bfa152c21705fe0a92260cb81037e2a1c5ce917702be4c744178835228e2324891935d085203242e291450b1a26d426040c7818e2cea543c5c50eb61a8c95f8945228e2a1c56e878922452a1eb49964107fa48ec5a949b58d422e6a18cc023010e0d3418c8add121613e45ba84ef17362e2c35995b912522c0417f93909217008c18c8e8a8dff2e2c3598b9a8633008c5218b3b069a031e1ce8b5325ae5a145b14023869a021c011914104f60fec37f89ab0632242c063827b07f60e744da8b97170a05a40648eb918b238aa4dad6cb037e1d6c3c78789129e20dc5a88b4d02d253e2485ca350306059c75c431984f60fec42189ab19b2242c27a80c7073a0c640df85c70eb61e3c3c48945169e494c5a6490b84f60fec4d5962f29c63c8a421c27b150d1bfe27d86ff09551ece0ab931e8dff031c0f98a1d1436171c34f8789073a2832063c0c7167d008e1a680870046450448586ff159e2b8456d875b251226d429b8565128a2b548a387b315be1acca1446ff84f60fec2bc8843073a13ecb5c84f513562d0c06486ff1c552d0e5c28b3516fe2e0c5be8b4d0eb644c44da484384f60fec4218a8781d61afc71589ab93561a7c3508b8493572e843518b82908713b41ce88429217576c4858ae10eb62b7ca8e8945228e2a1c4a8c39d15a1242e13d83fb2c5e17240ca839d2856242c27d96b911c203b444b934904220b24047490b832a09ec1fd884309da03ac35f8897269238ac10882c913564392421c195108647b472f947d29621e4c35996f9166e2d3c0e0898a9087287450a8a1b0eb649bc908402384f628b451a80230306059c8a08a4707f6291434f8eb88047008c5238a45108627ac27d84f510db28f48618a3e90871d6ca8e894d10da1a7c05f830129c60a92011d5c500465ba23e0cb7708562e0a37fcd2319de316435546bf817e0324509434d810e0d345cf91410d7e2d040df827b174a0fec2e386ff173205a40ee883912a252b45d146ff974a171c35f81bf17461a7c0f98a1f09f613f45c3948f1c5652240ee46bf817e032450f84fb170d0d365cf8ae3149247b41ce8a4915c645041a640878f8207c4043469384da0bd487a82ee810f021c3e0851b14862cec5cf9179073a1a4c35f8b9b16762e4c5cf81df16a63a2c8d88b811602077c0b48e8b0e4e10142e081bf06221bfc5ba809509e62e2ca0280f12b72053441794c88dff1c9c20295bb254619ac89d842b171651b4038811122b11afe3498b9f167645e438885d10eda0fc43d44693973e2cec5ce91230b8e273c4e581bf03be063c2028727232e1e248708e8b12ae25645b18831128e223489486f70e022e4c34981dd017a2e6c34e8b81089e546c0ba831123f653fa349c3410705021e8a08086895707cc4f5438589561afa043c7c1010e28d459f8b41018f031c1ce8b2c818f1d6c2e3919703e6255c5048947167a13ec3c7869d1669021e043839d018e291c52281f313d613f427d84f5147628f49f58a3e818f) (q (ReplayFast.packedGroup 6 0x3f4c36b8047015a04f407482af1f4219fc8b98f6f05d640cc9c586470a06243c26986baa2e7192433888f52b7d0c26095830892273ca46d18ce919da3e141248f6f0a06141c32b875527aa116495045f58d924e222f7c30910ea21c448990a504ca17bc2fa8670957f368c01484671e520a8455f8fd30262094c865884f101a2004065800301012afe79482a11b4600a423382bb0bca12248158f85162a213c40693911cda509c81986c925e12af62338a7f0c5a2c9c14d8ab711622afc093891f014e39b455e8fa0a15b2c9c458891f0c5a0aec2f28abf1652029481994271cd9428ea1382d31cda3dbc831c24b185f586c423821a957f00d4b03842e957b1254172902b165240ca55bc035053612dc59390a301a92ace09780d4954b3ca46d18035096e2c9c15092dd116609244078f6f27220b447364a8b8282026a541c65123f129be01481310576179414d862d096e0354402880f10221fe4133903309fe134c2728e6d00aa029407e4a5b85ba39b24fdc14b0a0d1f4631184b726e5128e0528da300aa048401480cd08db30bc40244698bca141a15dca9d05762a0c3e842bb88d2128c15d81471c610aee23489fb0946048415d87d088d3128c27e8da30fa229bc7188a8309464c6c9269023027a39b43e883a304f6514c7d0929f10d626a43fc8a5b03c240c43e8901b0822102425189a914b63e8413d8ce70cfe11a455b89fb1fa62afc25144698c5a2a943548a8b156611b4234926494df1f445418da30052128c0908abd0fa127ee3e88a830622128e2518fd313f627dc8568e3120c642b471884a31fa627ec4fb8da3025639b405680e7008e3ca41298a6ea15b128c7e989fb026627da4fdc4a31fa627ec0758e31215a522a4fdd0ad13ea27ec3e842bb84d602f455e82bb006a45ca856c4a31fa642b4a468e3120c74c4c8314ab7954e10ac55b548d894604cc7e950ad89463f4c6d190ad01d638c4098948b93e20a6c81850ad9b461f4485689f513f727e4818869d13f61734aef50ad89463c1609a8fd2957b09ec1d1826b1f42029c13090ad01952aee05e9031058a12dc3274aad824a39b253fc4b712bf122c81144a3894629fc283895f09161254811902b157629bc5569031157a12dc36487a30e2638c4819925d05a63c147944f1985a23dba4afca6f155a1f448188abd0f46577c2e8895f1e3238c415a874d1f093c6681880bd096e0b0c91b902292bf0a9c1558f851c6212244af44a38fa2128c541ca830b9a1db43d345eb849640aa251c7d128a6128c2f58da31e320ad479485771f4240c413d83a319d233b447c88651096432c7c2824909023dbc32b93d525431d0c2b04f199f4240c413d83a31c62029c0148f1910d2203409780ca8bd7119c7d0903104f61f441d1948b26260ad47368f2901523c64432884b0bd64c1c2458495059e408c81592a11edd522e7d0903104f638c416180a71e3221948508b2722e74dac81144a3a8a63e84818827b0fa20e8c6748ced094638c415a93e91e52368c01688f910ca21a4425880d2ada45cc7c282490af63dbc32b839d29131d0c75d44a39f4240c413d80bd014e0b0c78c90ab10d2408c40684b70945514e13587d0a82b408c25b812f13e94e4e81982e51cd94e46052812301954dde85e90a5253e09841318e6d000617d4341823920660bac7b752bd8cae47e2950c24b043545ce13d809f1b464a84794862f219600b47c28249043e3dbc19a874d07420e2c8b952a184f60ad48558e312046029c01484b701a5193e855902280b7193c02d8238a2f32e045c9842b16e945365cf840516a5418e0968e6c9aeb09245744a29807a512a3e8cd75153a1f44b2087d109fa4c6c51484f520c64e0c54b8aa315122a649a68a9494532abc5538ab70856408cb6291d72cd65a945145063a2f2418c9504a81a9e62a8a4f7c27b06251f463e88fd313de2a044fc49ef8fa23f4c8a692bd023a14042f5937713de406c9c1ca8d1546100454449ef823a140417682e720663dbc368902b092a368c09a824d13dd4dde2ce859b08364e0a95ecfd31cda04b44f947d18fa22a7a8a6c4152802453408e85eb0a011f4617d93770a0215dc2f5912f0b361f4454b8aa315324b0455047d188364af416c87d0a6ef04742788e6d26ca4ddc4f95383a4421f3a9bbc129024a368cb158e30a6cb06549c9530b93d628ec03c8a2ea54b093c123824d20565b9c7944d75a2f235d49c14a5b94b629642158a5ea54355cc9bb8711150a060c0b38ebca4c30b4c7b74d75a2f235d454e46178c2e16c2908ca8d08062a8a8d8c9f301ea2a6253fca7f155a27dc07580c31c6146861b88b9ca2f32a5c5508a9f0d3a40c28b4c5c32a4d4566b7e89eaa2632b5c34e8ae0a2072b7c8818ba2959b2b345c3510388062d92872ca5721c307dc4f94acd88062d7255fc6d70d9a40ac81986510cee13d430186c695071a8c8184a81825a04cc09a8e6d150638c2351cacd15022abc3518abe959b05ac28d86a1156105ae34f816a957b2af4a4e8aac86e32b345c0436f86e20dbca744c898b8a171c5c24c6b82ca170441894c924c1319e6448c6704fa31aa844c75b118d397e9528ad68f7f07042e391e70802255c41891990f7e077265bc4f509f62e3c5c28b51893a031635980c4917f1d9468f89572181114e2b381650a1207042ec91e7117e) (ReplayFast.packedGroup 6 0x1f4404d8e6d02420294068480f81aa3f4c55e895e833340c481584af099a203c43b81470c463f4c36b84af03323dbc12786490cda3e841578ae8833301046748ced00c243d404d80970332120c24992f0901f408c818902b1fa640cc4078f6f10a221de13d93d31341214612786470c461b5c59490b31239203e0a3804120623f4c030809b012e119cb0486231652247485081b3253d1a9e25180d50d6e40cc8188fd30d4e38c406a84a3193209ec02080a3095e12543e88e6d014a049c068880f0ff25a2cae4862b20691f4602e8a8a8d4f035425186a70d6f125454146a78946035464c82af01aa4efc35d466d8cfe254cadf464f88ce026a251d0311fa63ca405184af094638c43368f6f0c9e40ac36b825526de19ec33f903305be3e82336c0331fa60a5431780a3095e091cab68847109e2144852880d0ff21adc336464f81aa125479480331fa60a5431780a3095e01842aa83910716406c7fd864f2b56087c423884f10a2429440687f9222a19b687995c927263e82327c1b3267d128e8188fd31e520a5431780d5014612bc2669023007605c481586d704aa55b442887f911ea4d9c33741719e5200ec8188fd3052a18bc331816b1ede091cab692dd20e6211c4288565217a1fe4ae4903302e20af4574417180e2339c67582e51cda0164abd805b046a193423b88b511ca0e04171901a82d7018435d40d582d6368c7e980a3095e40c40b88e3100520a6c09880d5100a203c40690a50ff221dc35b8fa1095e0a6c251903302620b7c7b7824d0609128eae48b290c5a18ac8159023206a013c24494390e3249220b8d03102d63f4c0b8827b1342368c05184af099a408c251903305be3dbcac293cd2055128e811862d1b46028c25793cd2056096415dd5a92aae54142fa4171a06205ac6d18fd3014612bc26690230c5a05c49e6902b0dae0964ad488a12aad05c605180e113e63c146d1416ba062368c0b58f291fa60a546d1825315d105ae05184af1fa640c4794862f052a00b4129956d10a21fe4ae49033109221cc15e80fd85ca39b4095830481df1d3481a40a381de028c71890310576179407e814b254240ac31181711e5201049b59023096e27d41338467164e42b4458827b051e245463e8fa10c7e0b1c3d18f6f156219240b5866c84cf026c02e8aac82e30aec2f280ef01fa4a8481580a31c6240c4150817108ce29fc24590ad204505c62f289fa81fb03bc0518e312062368c01480fd04ce04840a18e6d014a128c81587d12046190491b909d10ae519c289827b066a3af49c881a91012207c0b844a3814638c40778267028639b405281212062128c2338489204617be31695fe894703bc13381431cda03f40518e3120620aec2f290ab09fe408c26984b7094511b624490aa84cf03f40518e311b4600a4077903104ce39b4091896313ea12dc811909d10ae09ec153836906a64e447d08ebd1ff620140a888f284cf368c0778267205629a41288f1888d309ec11542679b46028c7189031057611a4244941481fb028c7188da3005203bc81882bb0bca3ca415080fd08d213fc090814309a639b402a80a508da4e4207ec0ef014638c48188467157e2a9481140ef8bde028c71890311fa60a6c0778da3028239b407e936b204600d431684b7157a43cc53d8809101e0b043f987f904ce40cc541902b0f560b7c7b740fd8bde03bc6d181411cda028c71890311fa60a6c79482c5006629ec87984b71012408c42593472afe40aa077c5ef0242028c71890311fa603bc3278467156e408c244902b0dae03f2327c0a31c6240c4537864e81df38c4014812120623f4c14d8f290c5e094caf9884f101a4e440658e6d014e3e8417280ef0d9a40ca2f7c5ef1b463f4c0518e3120620aec2f286a7058a4dac8118abd0a0d1a9e2f78da3014638c48188fd305360aec2f28a7b14fe141a2f7c0a31c6240c47e9829b026227d44f884b71576408c244902b0dae27e2051c0a30292028c81882bb0bca03ac15a8f2901d24dcc85140e981d60ad4794827b0bca368c01689132196213c40080e91cda01542838467275103a6075827b056a3ca48658847214a42f41558fa1284e40ccade8f188147028c0a380e8861318ac35340e9814600f47e982bb0bca03ac07380b1057a17bc07440fd84b229c2051d0311fa6368c18493451f42268402380a3024219fc09e8e6d00aa597c0548869214a205c43880fb03c2406c431830b049a1b347b782e92065028e15d85e501ce028c0568e6d02560154b2f8869102e03f426985028613368c7e990311e52094c14a90cb109221cc184812106090c266d190311fa63ca414a82532196213c400802d0576179407582bd061240cc96a85071cda119cb6b43099b460a5412990cb109221cc42390bd0d9a534c1848a5b1edd4e2e9a19316a71300bc31392d9adae4b649c55373828a00f46748ced254240ac1258f6f2c9e4a1403081b9013651cc24192f1872a1582851c03d028a51147d082890c5e4a8481589fb08ce122c81190a3043640cc42888f50be94a8624a89faa53f10bc01c8ebc8bdf00f46748ced028e17bc815824f1ede0184623d64f0136120c24996568bdf051cb3a40e98bca3f4c01e9031028e525c7d089a1188e119c24a80e9205639b436b80a9025a17ba623c1470a0d1aee01e8147188d03a6818902b0c46)))) (q (q (ReplayFast.packedGroup 6 0x3c1436284df0d7a1b04b058f59041a18ec78c861f27562afc1a987309eb3203c78286c50e56294c1718f190f9e19d42cd95510a093c6636284df04220b8c9404f0581463ad65508eb195461f6454f4e8f8026002c04e4d759aea091c1278f209aeb3b7c12a8f6699ef287c3ec8a1c988f1b6436d90249843178cb1f4abfa29e4e9255ed15b03dd2ade58081fb158d2ace85090f687870f0c3798332955b11bc556480f901e3f340518fcf0d962a7a556d68b1b012a96020938095170dac2f94a7b896e11b47e44a71876605be7e4863b28ce3a8401c862d008e3f0cac083531fa205bc7dd4a6f90ae174c3d187a724ba487252dc047009e1342503ca0726e928160148080882f105ca2149fb827e2f8a4faceb91ba212dc75a49f1858233dc28d49638136027c2c0960292bf09641268f6692a7563431d89531b325604a338353121e36846a396491b19254eac6863b049a3da47b2802f0c5a5604a3383531eda3a3c7ac816f8a2e1dfc0b7491599c6334c28b8c1c92234294ade490f9b3a1dfc6d048ab826a5ab2450c6570eaa522243cc295204921de030803d028e311a428c8511ab60964790485184aa094c6cd480f814608ac54f47f183c2295a353d6a704a6091c6b7466d825a28122fcc1e1140110ce233844486af11bc9c442bba69217e2133c21121021a3211cd0b729a508ae36c86d3205908160f08ac681ab1dfc3a68fd081a700f40a2964e81a3119c33b40a38456035411c8da3057601040519031040a40ac1ab8e31095e052c16c82cd1cda3e84052828f276621a440680d301a200d44af82668473081481582391ede028c06a822b20620d5c7188029095e10cc73680a50246033440487f3120910ce06a82d904550aee102902b0456035479482bb0496498215dc0a301aa08ac818820520560d5c15d8e3086af188c25782cd1f42082433f84331e52011c15a9449044e427481a9023083e0b4c7b7864906ad10ce1698f6f04960b4c7b78649059a3e84144867f21ce0b647364205a06208ac06a80a304723dbc1028e310cda10cc06a822b059a3e8414780a7014612bc01488768cdb028c06a822b04723dbc1028e31206212bc79482a10cda3e840538851101d19b606a82cd045510ce35b8da281a7029c14780d2857712bc15095f3109e203440782cd1f4108163289031095e58cc79482cd1f4219fc14484330492368c3368e6d00b202a448d8865057600ec1024433ac663ca41668fa10512194416c8e6d2c36211c865821b1b460aee811848f292508e611582d301a90816850884b040a107c31a8433000e087c289814f02c20cd4af58ebc845740cc06a80a3095e40c433d823904f608ac15d8fa104120a3c1448e311e5258cca2493fb18fa40ac81a909d0c42191c3539022857709ec818867b095e0aec64c93fb18fa0b1c84e902b0c4218fc7b790230c8e40d410386a7883e0d5eab883530d4e3af215dd0311e520a84ae38e30845708e413d9033206219ec06a80a3095e368c3f8822b1f4208241478e31008e58cc81586230c8e427481195a9005e49f4a248227206a0d4c3748ffa8457368c81880d5014612bc1638f6f045640ac3118251213a0aea115c0d5058e3dbc02b8207014612bcb19863b22f638c4115909d0052012c8118ebd083e0b2c7368123014a033440490a1000e2c940a8903506ae3fea3f8cf290472035481882a11c62128e13d95088577368c15d9022847340cc81880d5014612bc11c902b1652246448e90a52142128c43c8da30fe23e84591938f1cda029c71882b52c251fc63f882a70c7e190481a9023164a55c475e4879894640cc05184af1652247c406891d2142246485e9557204621e44828f6e90f3035405184af058e42747d082b51c62029c01480d2894740cc05184af1652246485290bd01aa3ca42518fa1164639b41688f6f049656f2407c03321f1128e05184af165224744258f29162a368c48c90bd01aa128c7b7824b2be64e147188e6d0556584a11cd0312066035405184af047258cc31d8e31101e368cac787f11f42029c9c78869101a034c0688031006a048475e90232c3e4d6c24785cf235a027a407c0d52c6638c481980a3095e00a443c863b0cf60b1c1538f6f045645ec84e82070c96012c8118ebd083e18b41b58353206a1a9e7fd8b250dd24a1a11cd03101aa028c2578f290472368c3538e310066203c43cd6111f4121de0698851900a42949d9480f9e52028c06a90310472368c3538e31006612bc1658e6d014a034c404814b092a212c04f874d036640d47588ebc8d4f33a46768145092f125c24a86bb013e1d0cb01466d80ba1aea11ccf290c5e40cc06a802d047238c43368f6f05a2128c7368fa118424e42336c02d014612bc1249371109e203455942398c5e40cc06a80a30cda3e840778f6f00ae0924325967f047103be016862f095e0b447368b2310ca21ac42590a10ff2087c87e84cd204610cc38080ee8cdb035415584a31aea3dba251c2c701a900064878911217a22ac11c8001085d035681886a72056188c7e986d70946035405184af033238c414d880f10a240cc43b8f6f049e19243368fa105ca39b409390b490ef018487a839d2ab5214681880a301aa128c35381991c62203c7e9829b20561b5c2578b29123e1fe4406887910a23dbc127830690a3010405184af00c2) (q (ReplayFast.packedGroup 6 0x34c057895f008218ec64c958f055231a4a33839f215a336c75c8485028e075471550ad8db229140ff8b9a98d30fac4af80d31f9a31a47b6d68b0f461dfc7e84c698d961adc7e7495f87d6034c15d8c69007a3db41238c4112bd3db615d803d193a257e0a384858e861d54b27848512c5039613d80e487d7034c1f58f511ade257c585c0d31ea23da436c874d121f1e8c7b6877f8efe2e821f5c0d3070a243c1f5824f049a366a487c0af0c76519c585824d1a8e42b41268d9d0db2011cac087a3121e2e82585c63b28ce02bc7508b0b1f9a18ec93080471f865604344839f1fa257444cf877f13b258a2856c1d51a6541ce3658fce9c4b05748ce4dc180c63082585c1d51c1d29ee50e807916f10e1635392871e05034e06983851ede38c453d8dc120622c2c7948b030622146c696869f16092c2e01995f3109e20045808b0b0296368a585c1210146015c5854dc194f60e1471280a2940b015c5024a7b81a60e147188f6f14f6368c839814b1c6229ec6e08da2964b42845925073870a3dbc0698e3114f6368c0a58e3120623ca415080a30a360b0c0ea8e8b04220b3416582c91d7a109c01f92fc9b830104b278041014607547458ebd2bea0da40d9956903cd29ee051824904a23ca4815863b28ce075475e47d394f637040948d328d1342cc3d143858d121f4c1c2831121391f260fa8ade870b1f241c295d101a62ab46f847d38f920e14ae8868901a60c4c6f8859b2a521f4c7454df18e5648fc16b87ce955b166c90e49b584022e6a3e9c20d2c52106c1118c048f930e14ae8872b01a61f244da8fbb0fa64a7a4dac3852ba21cac3e480d317062a7c3e9d4f7135626d23e4c5070a061b1422c87d30f921f321c2c689041a1e8c31f871314de598c42b822d054e004402083110a062ab489691e907091a2634495d101a6035416482cd2ba51a2679c86891be21f1c9208bc10ba629a458081f503fe509c563960d145d37c63d1874d20e51a263d180d301aa0844189868904de0b2c16684271be21c3c785916d215937c62e991b30b56134424580431be2026a856c5072542120c330507382960c8a782c19503dd34b669687a281a705240694aa7873e267a069c0d31ede33b467480a306260ad47948e250492092c6d184972055034e18982b50d1200f406980ad05aa0b644c6931328960174275811f154e574cae84aa79e724252069c313056a1a2401e80d32ba22a9ca2b8e8a954f2a9c4e840d386260ad43448f3901a65b4a344cf0506461a243a1874d05aa0b643d187d32ba13c163e38e4f193f327c5814e4fa4820b5c58e47c796062c043ee8b068d130c8c3a1874d0f465744745841b0f9e16bc0f546598d1219643e386c69c4b2c041008a029be31414a1b8506993f2c043ef8b0497ff574416982cf2ba52bb66bd8d9d051e34ca560caaf156340943659026955f1b3c36a902c955b141c33995a4954f272c3ef89d68f930b543e4480f901e367a4c4c98920492a4e0a2809e830b054c0d7818494f704940978d3c8d6b16041d0466f8c9218a433792ef26d90c8e35a832294e339a46e082a11c9d27e61508e24882f105c1678bff0489262679082891f351ad635a824b04a2356a4a9c62904ae4f4458a480f9af62c8c69e46b59e42366c1248f6682df142c57640d5858655da057c0a312a63f344079261015e29c42e687a701aa1ad45588fcb0daa16ac3d1816f09ee2a9c4c484d1009e4c6c9244989899a2ab47e4416f815e29c42e687a70eda028c40789531f9a498406a86b515623f2c36a8a930ece2b0479c8a53057602c417282e320e6327c7e340d58146203c4a98a71015e17343d387690f463f349308df10c7e05bc7e586d5155e035427e8aa721563f2423784b71b02051c70740d592a6203c0578a710b9a1e9c3d18df10c7e028c9308fcd0ed205bc7e586d5155e27e406a8e0f13e212dc1728fc91cb24dac856416f8d0e007c4c4816f14f6383a6f8c0a3101e254c53880af0b9a1e9c3b3876d1e723f349308a53057602c417282e31f8e05bc5588fcb0daa2b045499073193f100c55e8a6095631da494e868682df0044b5c80e681ab011cac040af94e24fc44a98fcd014637c44a98fcd14e23c14930880f0c76035405784fd218d035678289531f9a028c7078a7b01aa2ac2057c63b0ca2327464f80a3008e039c00f80af22d605bc05950a380b2577448d40af808e02bc3288c9d193e028c851908502df172491b816ea14718ec27890c6a0e700f416f94a09e0b3c144078a53214629c278cca450fb2291a538c0a312a63f345388df19f961b5454f4a71901e37c44a98fcd014641cc31d8f1914e141ce3628a5320e63c6433a850494e329c44f84df1a22a028a55fcabf1be14a7e5c287df17014a1e1248d80a4fb1b547e550ad824636027acc151000d254e05189531eb137c685687a292a737c44a95261841a08445295115953e43e654e90e78fba2a8a85bc7a30e2619447e1958d13e2004455f50b38e2650e2856ca53274a598a55fc2110d163c2a4a9c0a31eb23c1455f880f12a613f4863863b14a6428e17194cc92a7028c55f8f05101e1b1426f9073041a18ec35b8f19218e58a43b889f109120ba40238953158541ce35e86c5254e294c15d8f19016219d413c80e109fd3eee55087df15392afe0518abf1eb3311c54f4abf901e) (ReplayFast.packedGroup 6 0x2afe3f287d707a2295c54b8aa313f61d6c4a2914707362a244be91e724762a64b758a8c8f7f2a7c56f939d148a2afc3eb87e517460dbe4d4875b07362d5427a8b8d17061dec1e883f916ca07048f389571a3e2b142e4968f06de057c18887be957f5bec54f4abb98c61044a194a7f84ae3cb2537c41b021a26d4aa680dd25f90d461a892ea8edf32fc0d084190edd294e3ad8588940b23144a394a693f71a748b449f58d3a255c4a39168936b0434a6a493988222ee21a8c2e506a2304a490d4e72211247e2018a0e9227170c5bf490f90c6287247bcaa111e307cc57048af83fa2922431ca4703fa2a82430c1f3158d21466958d37051234ba407ce511b860a84739477f8efe0a241438e448f9f3ec470382a11df51dfe79f828f1bd11ae61c992f08d4f0e7403085812c011a4601795d48c9b02544cf45f79f762a7a28ac1ed133d11f60ac832a8277453456e40d38276034a1c2c04104590c26a9b8a188587004c949426f801a0caa115c03f219d0666b428e8a8277080cb1040fd93f63272074cdd11c4e145c71740a3826a34ca041c3850d4e3d4202dc05b014603a404182df01fa0abc718827b20620b1c7e990330d9a2c0c16e82db04de09ac7368127061621d443990a111ee04ec81582591652368c2578a7f157504ee80d89d519da33a410786570c7619dc98c84670afa45b48818b271d76068423e902281fb40c41638fd320661b34581851b0efe0a6c8158e3104b24d140cc8da281d3020c07480a300b63ca48188fd3052a0b7c28d82c520623f4c81986cd16063f4c12982551b4605ac81540e980b60b1c05140af854238c2051c083014640c402d8fa1015e03a407e8fd30dae1b3481590330d6e2a0c1758da308ce12247368055204602a4b2f812b005e219443487ff102e01fc0f880fa81fb03a405780831f4240c402d813b0cfe1b24815865705a258cc8fc8e6d1c62119c24480a9051e408c1328861164d03a60418fa120623ca414480e901df0af428d40e981063e848188f29051202bc02d851b058603f4580813b05121b24815816b0292368c07780e881fb020c7d090311e520a2428d82c300b603f409dc2d3206503f60418fa120623ca414480af00b61b24815816b0292244c0778da2815f02bc04189a10a360b047e98fa1206203f4090830b10e24294b2f813d1cd902be057808320623e8433f80a300b60b44736813b1c620a3c490851b272a408c188886b009e286c3fc958101820c2481a413b808e512415a8227206a146c84e83132ae20cd41a990231d7a3fec09d8706815f020c7d090311e520a2428d82bd010640c4144851b062203f2041c5150106016c10780af0456243c2fb863b150642dc27995d109be0ba494045f780b6020c057822b05be294a057c05b010602bc5cd85f70c9a0bac32e872b0bc20ba460287cf073e4f542d78a4503de23c2326d5d308361f222fbc083015e2e6cae887a3135e1c445ca8b3d02d2016c79c85f724ba29bcb0f885713ea2e0a2fbca5305ba17da28ac083015e016c32689f105be08ac28a464d80b6193432e8083041e0b7c1748a53008e56043d195d10d7a3014362839b15ca43d411188aa8d1321447818d8104ae3f2a326c08304561932213c061154a0e741224417873637f2041c05b058e016c169841704f6020c4319025115e38ac7ce80a700b640b434182cf04ca1ae480c408380b60b4c0418311082f22bc02d80d51a5a2ffa041c8af0d222b0420b807100b60b44041441780b622bc06a880f00c2010410782d1084e105c34495d0901f0c4c13d869100b60b3c168880e915f016c169886302922b0407e480f9af6366c4078d9f1b2e19fc35c48ab8012310a431c69105a6016a348c05b05a2109c32b820f17fe4a748f48f0b0d221e9a3bed0d929a51c1605882af21351aa60ff8a4485530aa4b57464d8a2a02ba2fbc1f503fe2b7cb068a448a2b2e6c1008a1a885f07fc4f542a9915604a472c42398ece46ca07ec0fd143505c6233850681fb26d454f40d3a2225882041c7d31435016e06982a920623dbc7e9805b20561b5c1278b0280b7034c1548f6f1fa640c455f805b1b46020c58186cd0d6e40ca041c05b1b4640c47e9877f157e2ba41628495028e0ecc9f49023095e05c202dc0af1fa62afc818877f01fa08e48198a8308ce1224811805b1c6204c45029363164d016e3bf8abf047240cc5418489204600bc316846700ae2ba46738ceb1f86011c15783352b023e8481a867f10c639b4272813d0a0612bc21788a9115e22c445990bd214a4ddc49c891f100656fc02d82352766070435480830bee19340c680ab0b8e1df4382851511d9218e095886281fb40c47e9877f157e2ba479482bd2196211c42490bd10e6534c07e903284731b3411c4abf848e09349528f291b460cd431d968b28ce0d4c81a8ebd1ff61ba455f8467091e43148114abf99da33a4123824d254a3ca46d1839f00821d543a1809d12bf017c4a4477f84f60a6c14a8e31279a3ca2154c0d305521dfc4af49a5808250e24afcb03121f311c93e8fcc8eff0aa4069877f0ca2327c4d287a30e262afa3bfcb03045708ac8398fcc87d704d450142a981a60fac1548f691ea21b643bf8d752d16243a3bfcb0b05530fac06982a912be093c6238d75204a5a2c3d1877f2051257e7e68fcb0daa3db499b42a987d6))) (q (ReplayFast.packedGroup 6 0x49a491d8a1507fa4b12229c1f7000a21b41cd87e50b8e1dec3eb83d109f62ffcafc845290db07dc3c487d703fa1f94457839b141e1d7c560921f14191f8e2768a110b1228520fbc0050f121f5c51687e514921d6c0fb83ed0736146c51b951d0e4e25148a387b512fa0ff4b418a3e83ef1e243f28a49000a28b42e387d707a228e40e081f709ea13ec51f886d147a2ee456241f78fca292404387d7073628e451b8bfb147a13dc04f40058fce1e243eb83d1000a34a46968a85144e1f94551890b153624843c490e0800b1e243eb83d1000a348c3f28aa303ee327c54b41f789f64382002c0050fca0fb428d87890fae0f440f987e309f610fc9dd89ab037e1d6cb68894f129a20dc49781f1147a4c740af8a2f2d1e0bfc52093ff118e28fc2788a3a800b1e243eb83d103ee00146918a8d13e61f9455184fb152e27ec4a29147218227d627a8a98800b1e240fb87e50f124eec1e887d70f121f8c1fc827b07ee0cd427d81f1148e28f451c89fb128a20ec447914700091f8e0ef93788f130e7c3eb85e507a21e243bd87e3069a348a3c4c78909f60e7c3eb83d107ee34b455087e515460e744fa47898fce0e7c1fb87d70bca0f446948d3b0fca0d345428aa3152e1a742e1878914ae44cc4fa478995461e246754d3b87a20e7c69483f723da34ea694c7d70bca34a45504d3b873e021c03887d707a234b452b87e515461d6c55184ed09ee2a0454c91b1152a55942269619116a14dc23b866b14d134b63eb85e51a531f940114d238fce2a8223fc5dd27ae517423f90f08d275534349802498871724b1249f595122a5c4fa8c429a3f20bcb7848bf838622fa4a5c5c325464a4489a858d12961e3a4f1ca49148e28f451f90c313c52ca65d28b9716f22e3ca868b8493c729245238a3d14762904a268a3e937f17644f146fd8b5a0f3a229d47d09ea2ca45c38b5d137e2d345be8b7f10861acc2b38165063e47f437e845297ff17940118adf15c62b845ff8ad299e306845508aa3153e13dc2768a95153249bc45a8cbfa17229a265dc7d7151213dc2768a950b122a6265bca1d0eb6146cb68839b128a28348a3897d09da2852634ca3923ce28da46ec66b11ba42e23e7c1bf15a51dfe3bf87ce97cb2f94b028d3a97cb04d409681331a512d0eb6f8a46949f28e42008a36905b20b48698b58923f287c48f8a00905b33c45a140878fca2f945518c69144e021c5428a9f0fae0f443f383f715421d6ca3f8a9b105a248627d84f5152e430c54c482d8fae289c54287e715421d6ca3f8a9b153e27cc8708a5722662a240c68a4f153213b42788a97152a27ec2b68077129e1d244168920949f1d6c8618589149e2a5a634c08717ca2a7c3eb83d10fca1f9c55183f715421d6c1ce8a890e4e310c4ab894713f62a5c27d84f709da2a5454c910501e246c4af88a5698871c9c8aa919707fa46dc52b4be5810e1f5c2f283d114a71f941a64a21922e291a37fc6ff149122be4578a1e907f28f41b98a3a8f271a7454b40f3a5c232ea043c7d7010e1f943f38aa1174a2e84079839f087e2b842a0c4fb09ea2e145c786b3093a26a45b387650a8214e429d92248a8313ec64481c10eca32da21fc1f1148d03ce04387e7143a218c3f38aa1273a23c2043c54109f61f9441f8be50a821f5c52984f709da0e6c0798087143e27ac5068a111442285450096910e4e465c0c7844d142e25642849262810f021c1f6851b1a461d6c3c986b303e62b62043cd2303e6021c21f8c4315aa5a4407c8ada96874e7c56840f38b8e0cd41e8939d149227ac51b8a3b147e1d6c3938b430d6611344be9619244a28e43c9895701e6163c24f8843080203e48cc8947063e0ebc894952704ca1a5c8534b438eb60fb428d96d1128a451c4be84ed147d294e3f2883f17ca15043eb84f709da0e6c0fe8a1f141a28445298a14907f2f942a084fb0fca2a8c3eb83d113e62d0c513939d2d22295c54d85bf107e0fb428d869f18d2549a41fd69115361f945518a8d038613dc276839d152a2a6441f8a8896871f94551875b0fae2a8c27b84ed152a2a642c48b4297cb2a7c2a08be515be07cc27d8a1a97cb2a7c2a084fb273a2ba650d87bf83fa29122a0c7bf15d21f5c3f28cbf0a821ede1cf8a3c8a8332fc2a08725873e29222a0c3d113f625148a391970736100e1cf8a36800b465c3ad81bf08064304af391550f6e0ebc2a0872503c6570c591800517c9310e621808699db27ec4a29147232e33ae1ce8a88997f32fc0f88a96997f07c41e88aa3193f27ec634c945228e465c5a1c39b15112ba63df8a9f03e22b961cf8a448f7f1efc57287d70fca2ba45a18c47873e28b25a1c3d1273a13d45248a3d147e1d6c4fd86b32d192ba63f287d7157e2ba41f68b43145a2b8c56b8ad317f6310e1ce8a7296874e745248a3d13d628e45fd93ef146e56d451f4ae58f7e1f5c1e887e515ca2c2c5a18ae315ae1d6c4fd8945228e0e6c568897d26492ffe56b8bfb07362b425a1c9a9073613d45a18b8716fa13f49168b6e96870f44afc8b29a8fa13d42e3869d0f1e25145948b4316d12ca627a85c703822ca45c88b99177314247e04b298bb22a1c5624b0b952e2a8c27a869d22d21d6c54c8a812d192b963f287d7157e2ba41f6839b15c92ba628d80eb0d3e1afcb0483131c292b960fe8ac1943e284c5078bfb1419) (q (ReplayFast.packedGroup 6 0x127c0c8886504ca0ec41d7837d08aa2302489c1ff154110be069842f13e522e60028a9c90db00147454789800a267a25cc5b913be5512255c5c31f811236064849d2a2d0d9e2e794b286cb28b456f8adb15b242ec56a4005a28200121b1ca0900ef07f451a4005800a12344368077091a1d9c2e68005266101de1cf807706c60d94afc92ba86cb01dc1b183650f12322424683670cc607c451e8a45168613f451d842b0aca13d4a488a3e86c712acafc836315b512ae1b284ab00ee12343c480050a2615e439588b924be0d8c56f8a2d1cbe44c40b2904909ea12e245cc4fd06c912ae3c4836315ad0d9603b84ab00ee001456088b913c601dc2468789000a144c487869d144a29cc215891313d615e4395925f02ca0d94762491380ee1a7428487891912123400281fd1442244c5164a2593c622e4487869d0a121e2403b8c89091a00142788a212cda2802510c0c103fa28b451f96270bae127451c84bf0d46230a4f1cae900ed12ae0f884aa9227106c362811d259122e603b8789122501de8a08005091a01dc436d2a707ed01de8a08a53000a4c6c03b84fd091a0d9c33184f52aa2166c91f86ad10da2a7c54a88af953624fc54c486d95722aa455a8565089a491c8ef91cc80ef01dc1cf90e080ef4504002931b14a6123439595510b361f34356807709fa13d41b18a5f14c6298452c893f14b90d8e002966d091901de52b8005091a0d9c3c4931b14a60e7c5508a9f0d3a289c4f98a9b06c621b454a80770856027c6d5486d9302261433a96288dff1714064931d0d424862351c75f038223a2246d141091912e656f8ad9255e2b52205c40b28f512363518789000a12345c38ba509720fdc5a088af15c621b45bd86ff03e6287c27a91c517462e442e4869d093a2e640b492908dff22bc37f486d90da2b8a457d1ed1172292445784f509fa2e445bd90bb174521b60f984fd143d12e624695f917320e7c351848d14922e8c3c48b87097213d427e8b9121762dea25cc6a3115e12363c486a3191200142f283d110da0d345dc8a8116e6278c510839d238a13d42e484fd091a12e45894a219e32288498d8b1294432ca43808a2093c72a046448b0b158a4c6c58580c11626278c0f98a2493c70e744f14bff83e228f25eec1f3159d2ee643683f713521a8c43683d10bca0d341fb8b0b23da2b125b9cb3f0fb22cf25b8c30315d52b160fe8f1895032a045c24ac1a6364b7a539ca11129707f451d4913942607f451e44b9837e1764539875b09721c9c0c7894b0fb2244a4a5c50916ee252c5c644b9969612e45aa4a738a1217645bc8ba116ae2e3c2b28727031e4bfa246c48d15bd21b61cf886c944b2b8456a8adf0eb62f724f1c9e3144a1d6c0f98a7309e2286c58587271771278e5708ad115be1d6c39387d90d3a49a4a14494b8aca51aa489d43113f521b61cd86a30f1200141e8886d09ea13f498d8913148a3c644f149139582244c5c48b73172e4fac5ca491395820594489875b158a1f6434e89fb129625145a594eb16e12b162b385090bb22d543e08b77171a1c9c0c691132b9d2b065c18b6f170a2df43ec922c90db0e6c3518789000a21b45238a3713d628f45228f1917f628e41f680eb158921b6351886d2bf2599a436c6a3158221b40fe890f1422286c585908895830e6c3c486a3191221b456081fd17fe1c9c5064bff83fa243c2788a1b16161d6c5dccee714292b0635f80c10a36287450d8b0b07da2b024fdc7d913f521b6351878910d92ca62b381f102ca2b8456f87d923f92c4e5cb87d9172921b60fe8a128d47450435183d115423ac44368a9e8d47450475a89f315462c4c3518a5307a22a845948a27153e33b452b4b29800a289c08e93649627294c5508a9f0a824d8454c4b0b99ee286a351ceb50d452b1628d89ab290d242eb3d8d388d472a8c00283d115421a8c542890b26362a6a351ca53154227cc3c4800507a20e6c5448a9f13f625148a391e7151a0fb407586a30a352afe1258d7695031f645c14a538f122a5a4aac18f11d9248621581652b9e41d498e491396522e8245cd31b17311a8e3519486916b2dec3ec8b788387070c5464453916a22dc466907708a613621b3c3672a751e262e58005162516fe78c8a488b071f64551454195022a7a246cad715c62b5456c8adb289a2b82229c5830a390dbe2df891285872e1c8f38b4c83ef19ac45c4099a77a0bd2043c7272209001600280870fce2e82043c005153e17941e887d7000a1f9401180871746026452281fd143613ec1b740998fca17941e887d7073e008a043c0050fae17941e887e5153e008c04380050919021e5728005810e348c3f3808703ee001404c87e50fae15045d241f7810e1e243f3890e81331f9c57040878ef600143c480870fae0f440fb8981130a289c52b87e5154621b42298a8507ee242c54d8099152e484c8618a9907421cbc0d09434813317242bc89550a1607242ee894309ee473c1618dc1013121b627d8b0a88a707dc0028abf0fca295c3c48a270ef633c40fb8005157e1f94551875b0f1232ec51341f78fae17941e88a53000a1f5c22983ed0a3607dc3f284fb13520e6c34f85c715a22b8c56b875b0e4e0324934932483ef114c1f6851b0d3e07dc2e3877b0f121f5c1cd81fd26f228340e487e5115e1d6cb688cb70e4e251435f8a13228e) (ReplayFast.packedGroup 6 0x2902486ca3714721d7c2dd8727149e314c9a58a3d09f228ea246ca450fba2922189c3e50625031e06381918bca26a421740c78322146c24681ff148a02ac2f28a3907b2062c0e08a370b7646043898a49149e1d94634872712ae25749a588311206179c2b18a4122ee031c9aa48ad8ece1f843f6448d83fe5904ad8431387b22d9a0c8d3ad0a3602ac2f288ad07ca243417d8313091a07fc0c8448da36a157c02d87e92a660b34b0e41918b7629145178a390d3e52e40c893f9129e158c51d88cb14821c642799355091a28fa486c1ff0a3602ac5238a45145e0f9434f82ff1f9922b60c583e50a351a8e2e386a290bf16f489c466f849619ba41fc56523991c1e1a0870690571f74af040d38242034a1a6c0ab0699188e014939086af09641ab45f58c4617d2413c139145120968c18c84900f02ac8d445598ab24f523f6c0ab23150dde055837687f702ac1fd43f581560fd21fbc0ab07ed1bd63b486f48f6b02acafb4777866a201a3b7c51124d506b601f81ac8df302ac64646b1851e5732354c7d921851a166868d028c4b12dc45644b987ba1892250c24f0fd9108608e84df24890fce3bb927887df1f7c8a9418b8fae016a055c0ab000a128454e40ab873e00140c5899f23020e7c00284a117362e7c1cd8b532c4200142508a43015612e45c940ab800a12840c583ef16c60fcc28d876503820f4428485c102ca02ac5c08921263a2dd4417825da4a65302055c3d103160fcc28d83ef094200145b184010e4e17040b286a904ba1d942ec81c10ba602ac5ba84eb17161acc3dd8c6b12ad09763b281c10da61eec4ab883123325b3c0ee40ab895e0f44002818b09420fbc5b181650ace1704284818d0e4e10043b285d9038227248cd8b01063e01ec33581ab104a209c415888f11d2239483b885f075e1a14055842129e218cc12e46a982ca159c2e0850908021d942ec81c11392479c4df89571062466483b88e7263a0ebc1d694f12b9e1a140558b81063e18c421094e48973062c1f983ef097117de3ee8ae289bb16642d587a089430014553800509420e7c21744a189422a7c1cf818b09420fbc513856b2c822a24546918115464e0c3ee87650e4e1ed44ae8903262e2a5c2fb8a952a7a13722fbc7650fba16242778a9889430e7c0ff818b094213568c08a48894307fc002842f2c82128452244b9a30a45da250c18b146e1c9c1f78a390eca293c0e085bb07e6146c1e887dd269631a44ab895d1062240c2f38563148245dc063883e893f281447e43ed85264c9cb6d8e1a86e7382c1508efe831700141b98b9d031600141b98b9f073e0fb43c444038b3a46921f6c39f06e6001454e800506e62e6c0c595d108062d8c1f6851b093e0e6c5a9449fada225148a3875b247625f41fe96831715100e0028373031657440028a43173658843ad964116a62fec5c084ef09f22e2c2c48b7486e70dcc550839f27590dce1cd839f03160dcc00295d1133e100c1cf849f0d522a7a24fc75b0b720f4424f84a10a361a7ca938945228e2a244be84b9151a52bc54c44b987a216e4250851b0d3e549c4a78903128a451c3ad897d0b72436c5138a95153215ac2759317152d12861f68a8c893f0e7c24f81ff146d127e3ad85b9093e146cb688201128a253c8a3890312fa436c0ff8a3f144a28ea24fc3ed297d100e25084b886e700140c595d106e6127c572437387a213543af83a30b72100c9c18a8924761c9c4ab895d2696251c4818a95258e2a5c1b984dda7b22a6a201c4dd03fe100a26ec75f0b721c9c8f3840103fe2fec4ae934b12064d5c2b190e3073e20fa26acaa303fe1c9225cca492d0a2da2250c1ff1545127e0ff8a9e88ab15b4a27418b873e062a1fccea31fba145c7f543b1a9fa266a1bfc3ff15190ca639594ef0e1a0ca21a8c1f515a50c76108928f1245062e002899f0ede1e24002818b16022e7439583d1063a2d8c1f695410826458c28d8a9d17361f5c356869f05fe171c4c78b8b25d603c426e431d874600140c583f92c42001418e89cf1396106c18880f3012229ba18eca9d17362d4c5218b01031a1cac5ba96210cd601ec4e7898f08360c440868b8b239205940f581ed172616742a6960e8323291c52295210971062e0c595210316001422a418b800a267c0c5819114721cac8b1841306a1064648985b90ad6062c39585f707da458c28d86ad03fe2a7c53485e705fe240449793b68317278c52289e3144e291c5178a3707460fe439583d114a629044ef83d10ac617ec51e8509144e07043af85b912ea25e44b9897704f617544c7841b147e4f6447d88fd11fe240444788e9128e24bc24f84a10f1a1e3c31586f914b2062c3708667121a21ac9d983af07620c741bf8191004e03ca0c5c8e90942127c447841b07a21ab435884d50faa24342d7886b03d24ecc0c583af07620dfc4724a59860613e44f549df8ac617ec51e85b9145e28ec86d866b11fe47844c789df147d294e0e08a470ebe16e41e891eb2c5a2d0c51e878f0bf62514299856924a628ec51f8201144b13cc4f549e39226278c0ff8a9f14d20f442b585fb152e2a6c395898f15324f6410188ff13e6478485c8a2189f22a524f1c56b07a247acb1681ff153e17ec54b49df945e28ec573807100f2456407089b48bef07fc546445583fe17da1bec1ab22de179a0c8c88f11d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13020c4c5b90311276e4d0827f05323ed24c9cb9b0d422e0238dcaeb144a29a221ec5d10e36264c21e864293a31744a3c49c393b6270c35989d094b3084494c4a539b6609247bd4a4f96760f545b143d387be0f4c5464a2998c2344c12b8bd2944b0f5457a4a058da61b6482649e384a237624efc051004527765ef93c2939327246de82a31ca5272614f829d1b8926fe1518fec93774d2488d8df8936f42741ba49b58d3e4fe24cac66b241226524c8d69f0d6624a436e461d8cd6599230ac11125f1183eac4917d0659181e303860f0c3a18544c849ad8b4e168432991e8931f47a43d349798aea215c98794392ca125de0928d3e92175264485812b0262371a491cd251a0e145c61648d58b8e05a438096708abb23542ae84611245235646a84e90b5a2af24b9c3d1069925ae6c5812d1a81257618b872712b90df62dc856b06f92576956838284df09bc979494f87aa008a4a4d00107523e9249dc7831b692486259892116da0f545a3492187c60f7459849038ba230fa453c36929d1130648188a72b5a1302489d52505ea0bbc32e90f51d760054b25490d8c0a183433b4903914e359c1238d76914f362cad68f0e9063181419747cb8de2515239ac015065d139eb278949012d12ce0c5802286330f8c18c42c5803e004c005801b05835344a1d4191ac760642111c2c50582088c88e4311802a229a0c8c19103150c262b187db25110b0e359914883230f7c28d408fa6861b72028c20100a25a140c8808f058646045b4419180a2023c0ca82c3032246241844191941e5a545b4408f8586023c3ee819106221f5caac8b64862308043d687ca811f0144b42808e81d709ec07541918f5a0c22047c201011d028603c9480811f0b0c4dc87ad061226ec02881950b76283c27384b311c24d748bb817502f2023cb4388572b3a00948ce85ad01422d7c2309471032102863d6819511c20e745a48727137226ec04783fd22ee05d48ce8179004a2bd4285858110620c4405082e9059e551c3a0873490631eb45ad85692a8e45223e5c0510586139c3ee968516c9139e273968500a1139e02884b3058616ec5078b61165e0e740b48b4909ce13cc2778b5b22ea2d72273c7270ac62d7c2738b5b09f22d7498b88fb2d26451c1fe96f90f71139e86d88fb119a451c9028b64861312cc2f287e905860144b4283f716ce2cbc1f1805a85870b0c1d180510bca0e7c29b918106120b0c4ed87dd13a10c2618485e505860e8c25985372ad6139a184c05109ce1794161951f0ba21c4410087d7061220f4b4344e784020b0c418805109ce179416184b30a7e0c2483380952d0e07143e544e78586139c418c4b30bca0e8c8c0853689cf179416183a3096614dc0288309073a5a1c0e285af0b3a065447085810a7e1f5c2f187a127da139c8ce87cba63e26d229fc3a307ea53d40c54519815647fa273c4e70d55138623085610f9613a2161c2c30a32138425984d700a20654395820112d6280c20d945703da1f546028093138e012c17582d90a771d446a944e1896614ec0288195227a1cac2c083a30bc616ec2f282011276286c5068a11062e15a486d88ff23c214fc83288310fc24904665856109c21412418c15f0b76284486d88fb111e0f544b583a300a206542f185e507ee287465c875f135a579c2b08505142e0ff423084e302f2248a29fc581032a06ec0388a030cd64744a238a148a330b0c25985190a770e7402845198bca080449d906b143d12ce1cf80508623009487d92e685870b0cb4a80508587014416189db2a964b5c48942c3921a01440ca88e10746178c2dd85e50b020e7c1ce892112060f54b43859d0b5216b40e28ff3233a1aac28c82c325ae0c5c58384b300b6365478d83f504a60c447e244b38e821d442b0865f1ada3c5476e82511ab10b0e2dd8051073e0e74490890307aa16045ac8b5515e20b0c5a584f3169e278424e84f916990b0e5ac876500a207042dd85d50ad2436c33588fb11fa23fc8a3883123c25a4cb4383fd038a4d2c4ca86ab0a7e14ec5a7815f08e6239c27781dd09660b0a481cb2d167a2d048f3872708021d944ae934b12062ccc4a784f3166d253e4f0849d27b22cd4a9e8b38924326dc4ee92d71365243602883a30bca0fdc486805b2d2a1fa2489c39f136124361ee83d50edf0e7c59f47359fde36e41298f448bf707647254191832a064228cd61f10ae012c99044e7832a178c0e2912703ce0cb4087860d0de21dba255c1d703b2375a0c8c1e7281a41f2028c5e5085e01440c884d709561f5caa744ab80a20e8489981ff03225b0c26a8a392bd2178c0d081910e6a17ecb618a470ebe1464520816f0382014426b8a45243628fc2558a3d083206840f684f909cd17ee028890c895712ac299c5330bf524360ff8a34915b146c1fa83df031514de1fb818b1f220f8c246c3d516cd06460ff8051146a29242469641146e4b5c0c88a3889ab28e41ee8a4680a307fc02840c78fba2e1a028c5e500a21234055818b0fae550451c83dd2302291a028c19103fe0e6c06387130b7625d44bc8a4509aa08042f390db13d614d429b8563147629042e8935500a247cc1fe88ad149248a42798a3e89ab23ec8a38c6909a9031e0ff839b148e291451c83dd12f225d406385e5085e0c444868a490e56515c4c78a6f012200fc4ef84ff2c5a) (ReplayFast.packedGroup 6 0x9ec84e47af84f62c6a3c6d0710a350ace159851a85730ae428d43f187e2146a157c2af0a350ad615a851a856f0adc28d40e381c6146a156c2ad0a350a9e153851a85570aac28d427384e6146a136c26d0a35036e06d851a845309ec114422784f6089a076c27b01d909e613d8278857f0afc28d4225844a146a1fdc27b07f50fd613d83f484d709ac28d40d781ae146a06ec0dd0a3509c6138851a81472e6c0e880a317422a7c3c681f31aaa2b7a3c6c7bf153d028e3bd8b9b03a2028c54f8d2915ca1a660fe8a9e8147028c1d7c1f3153d028e56f8a9f075e1f5c09080050af207f48a091d5148a2e842e5936518122e0c06086990f1a2ef416a905f0146383a3c6c513000a325c9898e270f82125458182e71c5237cc12782d51c1d1a661f1839f16790ebe3eb83ae86df068458741d197360c7c3eb836f14362e8c0e883afa6362e520e8cadf0fae13f45bb856509ea2e3422684fb1706127454f85c10bb214242bc914123aa2e842ce875b03a21ebc4d496412d0e2d945aa8a4503820634476436f9746286cb188b9509f645045d0875b06de2a7c0df83af03e229121d7c4fb170614242ed84f509fa0e745c68b7716aa127422685650e4e255218fca1b1aea29145cd8ba3153e0c7c59e802309be0f541f1851b16ca2e842e687e72bbd0c7e18f914117410c7e19a839b16aa0c7c27d8b82863f2a7c0f88adf09ea2e342e3875b0bb2001424e89a9021a2d940e083dd23ce210c2008957063e46644a388e70d320ebc95f878d22d2300405491949aeb2e6c8a08ba1153e0e7c6944d55929e4762070c0e10a35088e111851a9a83062c7d04d398fae5504ae84d2d9a7217943f387e5174234b454f4d3baa6a424a69ccb9b153e07d44a7ca9f129e2b7c0288b9a929f2a7c4a78adf1a7246e45b24d398bca1f9c5d0839f1a5b1f5c694c3191679253e54f87e50bca1f5c1cf894f1679348eafd802494fb29f405882bc9a273d8c6cb9015202e28c480c4d0d86d20dac297437586ea2bba681c2991c7933de1468f8699db33dc6768fe099ef09fc14c8faa99d733ac67b8297053238e472385171ba933de1fc82a31fd133c60ea964899db0a347c54a73a13a4cbc5394911a17a2442675d40701d20a6c75c901f0a2e40ba4d6c18b2061004600889ac931f00444c74a5980222962111c01104451576008855c99770044a7d4cb78022575a08ac01102290b0600882c0863b004418e4a6f802229ba079c01101e51a4e008869284cf00441334c218022308255ec0111579327e00893a2992b0044b1446ab80221aaa646c0112415321600892f698d70044b234c698022468a61fc0111e1530d6008916c8ee300443b84c2980224a02609c0112c452fee00895b697bf00448ad4bc3802258525dcc01122fd2db6008920296b30044aa44b47802252aa5a1c011283d0676008819c8d0f00443434b31802243a2594c01123e52bc600892fc95d300449174ac9802247a2562c011229d2b06008919c957300448964ab580224642554c01122d52a06008908093cb0044841461f8022187a012c01100490dce4f2950b05120dca142ca811e6e0a147d54a81853e0a3477b4a7982921342539caad281521e65398f2110f23f2a539ca7305220a7c7f04a739e6e0a647844a639fc23f2c1518e1294c33c9c7a082991e19297e00881b31c4929760bf8183009a2292512c1f509bf0cd426f43e187c22a824ecc0d5059a4d223c9c1f515421e4c54f442f885e58824ebca69000a2b221a6c3d114d24e841a649d5a5c244cc1978c1291b7329446d8c188c2f086430b40af815e3ca46f682a31e8502be4ea80af2061275614f829d1c91273e4e78c9312e2145c64a49cf85060a3c7f449c188de2bca4dccfbf1c420a047ca49b38c9228924d8c9b11cfd265e4cb8efc93633a241478dc8932f3d041478dea930f30e4b668bd6930b3d2414d8dee92e3504c700461ba7b241e495543b18c360ec44b7c05113010ec61d8861a90f709446aa461b9396186c3f2887a8c3726c44e580050422084c4c0861b133621ec3eb89df07c60f544eb89b903923aa243dc9b1263621ea30dc9811362272c0028021001e186c53c8c3522821f5c18c89d68c37272c30d896f139626044d885c90e22275cb30831892df26040f8897491df039c06a487b800a0834010800f0426061c30d8e828e4354fc9948e8c8987084410684c310f50af615e8df90a35186e30d860922821c82379cc290a3511863798b3a82171184085940c908b1794ab046f380a2558230cd10d28c21bcc3d446078d5a0be2286c14901a9137e1ef802287df4e2c1f74019803250ba212c4b716fd108e633932306824caa008c011139e26140288bc280235ae40088970803f0a7c78740199bfe544c70d4011803e006400884df12de26144ec83e3108a001427689c124da275200fc0190022108c4b7898513665a5c00f8201139d007e4ec84df084613b44e089d501821a7471c84f127b500668a088ef2282297c4e7401194c6004400f80e70b02137c2ef93e70c32143421284ed0032273c52e81952d7e4a3427580510ac21ab44cb89870c0e4e0c3918a6094c7137ca578a5d8022007c52e80e693b73c0478683411d0126864ed89a11f260a347f64a618ad2452252fc0511309297626f84ed11dd28960f0908c8c2b18540a6453b8a76)) (q (ReplayFast.packedGroup 6 0x525474587591eb63ffc7898ffd0daa19bc0a38e1c8eb3001452787770eb23cb479586d501451d6619e8ebf04963a4228dc39d2b110f3e540851b079d149605583b1030629dc3ac890702ae149473f802499e74a9cae84ca199e633ec36c8ca0994733f467a86d9194541363958c132a65404e1ce86b49d4b068423e46b58d6a1d5a04ec46701393a7e0d781b721d514de89085369823354c0d983a086df178c1b749db93b6304474f833f1d49304619e8c109937326c60c4ffb9e7a3b3c1a4905499370cf464d4d2589ae43b2665ca4f015634946654ff39c3604bc6c54d2598ba0cfc6924d27a1c62e4a666cccd18c20cfc6934cbf81560eec0ad832a85eb32fc17a4f1b91ea437a759c14d25151c863908f1b1d66404a7f4c82d083a4104798833f20013f5ea3785069f8f194432b82f09f4705046a94f99a0823cc41a48ec09f0f5a147c0c9a9085d3ace1a48eb2917300145a98b63149e22e45219297173d3dee2d39525079d3d8655a95329dd310445374abb881a2aea76ec00517152b2e05580051596267a73ecee91cfa0d0476e4ef797ce3562736cb9b03f2291267bccf71dee0a847014cf785120a3c6f24cbf87220bca55ec175004929e67c08eeb067e3d82537c72b24ad293e00280ab167602ac5378a4f00a22a12539c7dd2b724b6a537c1df01562112527c0ab159d135626a8a26949b29345278fd704fe3e8a527c29919ed293680c8f9905063f1a46ecaa10fbe2a7a2fdc1910bf653dc1069457008229ba2fdc191083604343df88dd149a064435e841b021a08344d48a4f01b2037c2fd4a4f8322106c4f893c704f1293608686f88bf72af42ce85ad0322106c086820d0bf523760f5859d0b5a29e22fdca5b15e116d6a808a9c86270c4c7bd44a983160fce54e8b6307ba2e720c8c4ef11ba12a427d8051032257444b985b507e62d8c1ee805a87e717ec08688dd00a213ec5c585b5173e1d6c0c895d112e6028c10681c9081e47ecb42958323ea0fcc55e8a4316a61534363804f0082162432895a716e917ee25484fb014623740288b9f149a0644ae889730b6a40cc1f280e10bf5293635992e491bb13ec0c895d101462a7455185b50b7213bc27c8a99152a436c47d88ff119a451c8f0920515120e7465f8a268b6b13ec0c883219f0e2a820c8c4fb032212a42da8a9d12e60c8459d84b309be36ca190c5b503222a744b983208b6b23742e984a914e6237402885d3095203842778db310ae134424d935d0b6923760558321895226ba0c8c0a30322014487341918ba612a454e8321032235548e1853f16c5064659d819109650c860518b9f153a174c0558b3b11ba0fd45b180e109de2e2c359889116a60c842d694ba91bb02ac2e984a914e60fc2355c9a907e912a627d84f9149e12a4027935d008e13bc2e987d70d560f4405589df09a2126c7e08a9d15322a542a0935127b11aae10684a9001a012c35584f9149e013c9ae84ef0fae028c7f480511f82290c5cf8b75171629340b2844d0d662c0485c88dd08a60bfc37b8e6c8d5716043554fe98fae293c254804f26ba13e454e804f008e13bc54c85d31f822a542a093d9089a48d449844a9949e13e42544a4f89f61fa2254ca4f0ba63fa407084d10b5a12a4106810d1f8916d60518fc1151a2a745518a990b6a27827f4ca4f041a3fa41134f8399263fac1478e1893733e0c4dc828f1c19273e4e783f89fd3174c05587130f524794556813d01b23f165ef81e69f832a6c0288b92949f42a427d8a4f0fd1118e2318fba949f1c44a8d864128cd12ce0288a4f09653eee61a816e9f632a245518a27150a45c45464f8780a22e727bdca8d07b62a82726c0251c470da41a991269baf388c6eb83411c993a9e7538fc506823fc27b6d4c715ad3d8e56b80051e7f531c5c04f27973a3c6602889fc9e1b1cb456487a89e170e7483247c9953e0dd602887c881472a7c0518adf06ea07d40e8437581460ebc56f40a3953e0144051427b84f60dd2784c27b211d377613d8ddc94e709ec5394f0184f64cba52cc27b262126de13d89b68a37296428d4aef84f62bba4ddc27b13753bf6966851a8a7f09ec29f4cb7996e146a28cc5190a353bee885851a858b0b1428d42c18582146a778c27b244522b613d88ac94df29bc28d4abb9576146a349c6930a3522ae13d88aa97e309ec5f8432784f60c9a412c27b10493bb613d920684cf09ec1334ee784f6459a75ad4d90a353ac6a51851a9cff47dc28d4e6da98a146a72fd29b0a3539469d5851a9c974e9428d4e4584f653b2712c27b2375388613d8ef098b309ec62c4cef84f633ba709d1d30a35381e13d8eec8df309ec37c4b6b84f62daa700c27b223125ee13d897a98e309ec6384dff84f6584a643c27b190d0f1e13d83c6998709ec66147b18f62146a6fec27b276937e6961851a9bdf09ecab84de984f64f4a6e8c27b2d69371613d96729b8309ec85f4c7d84f631f26dec27b2cb1132613d84c89b7309ec84b4db3ac76146a6d5c27b22f5365613d93329af7579428d468d84f61a326bbd5950a3535d6a97851a9aab55bc28d4d2984f64aca64cd52b0a353006982851a9747537428d4b8d84f650fa5c1c27b28812d0e5a1851a963709ec64c4b0f84f64ff2572c27b2799168e2d1851a92ab09ec92c48ed84f64fea421c27b25691f0613d911e8f7f) (q (ReplayFast.packedGroup 6 0x4fc669827f0f52340431587850a6e2c9c3fc906912324294b2f86a5180d1fe650e830316091a9628894b700ce2f145ca8c6e827f03f405d80ab0b52154c3528915027e051c160413f8a16285c285813e8d4b18c407e893b00e6011c05d80ab1ee208342d3859704fe14dc3d4825f0a2e1e1433f8b27175e52dc5fb965f10d61fe435286d7092a30925d7c511175e28740958bf700ce30545cac24d16092c9e12f85a90a22154c2f784fd027a4684a0c81e718e524ee7b893448a6f03f4106850b0a2214dc2f7813f142d17be0458b428a6f16a42858553027e285c160c13d283217ba09fcaff06062e5207ec0bb01563dc4160853712762c9c07e850b027e30640ed8a9a92772fcc09f8cb08a6f14dc49d4b278a16165c2d387a917de248c5cb42c1817614dc160893b11b50b0617d82c1027e2fca07ec0ab01f90b0646d813f058114de05d80ab1ee2169c28585970f5214dc3ed86b112462e5c5c282c10b4e165c05587a90a162e5c09f88db0182052c50e49238a1618943c2891516fd1ac65f78cdb03b6309a29bc50b0a6e2a6a312c625096e34143c28cd28c4b2f8c3c28bf28a6f169c2cb80bb01561ea47b8891504be119c07385370f0a2a8229bc0ab122a34145f98035164e18b425b813f0d62236c153807281cf039c312891504be14dc1518bf28c4b142c54d40e78b4e165c3d4850b0fb614dc0738b7e8a6f245412f82a305832f5428b8be881cf142c0648b9707ca2f8a05dc53711da0834073853700820b0415680bb1ee2001421785110aa215147458c850a0502ee2d485a50a22022c0a080bb00490b0607382c10a6e0104106851113e21894046826d00491f6e6158bf303b6338a312c5370b5201042a9839703ce0504a2545ef83ce0e5a29bcc1f1e26506407384670a1e14dc1e88005055a01cc4918625072e034c1f887db1a721fa44ef85ee924715142a7874d093114de2a2854f093218ec106859717ea3c4ca0c85450a9e126407385a90b4e142c2cb83a10ea21e948ea805b0a6e2a6c49183972456574229bc4ab0a6e574260fc5450a9e36ac24c4bf5aace1d14339898e8c4b293c287851107ee0cc43bd8a23168a2f8433f862497c32f545f9834117c12d166138d1706823312511cd0518460d0466045ef97ea341c68d80a70bdd0b06285851129be0b0449dc5970b52169c2d2855328320e5c9ef82d503cd0e5e53a84fd133d0b062d485530082052c160944b03ce29d2160c0410b5223b415385a501ce0834288808d004a02ec16882d90f6a169c2cb89a50f52143c2a8855305aa108416087d506620e5c4168ccf183e32f419c8f9081cf153c2a296d501ce58cc15a88ed0931039e023854f0a8a5644ac781471ee2011c07380eb05725464039820d296e119c92e822d2676188449d8a23168a30ac6828d17181a00e436b965f10ca42842188b3d02d22a7a5a2d25d1276011c92e850b0aa21514b58839d1a5a549436b8cc5184e097c1a08b389447169c2cb87a90a16306464e8cab27ee236c5a2493b8b4e165c3d485a90a1633546128d0f19fe24ec1a38a22968b32c41a38b449ee33dc47b98f0108ad3dce2d2859709a202ac7b884f913de1c1467a4f718b4a165c268820d0a16144465b8f5b28060da4ad04f5b89ee13e42174f138096562a75fc64b15dd3a460c590349d0b3a140d48d5a9cff1d542b0838d08f938d63aa93dd074138763bb8e8a9b7705ecb5e4da7a5c20454578429d9e5a38d414e90189313262470182a31f552626146828b1c790a16142898894e327245384831844e08a40068830937f016c4df8e1a9b072a147c880229aaf11845424bc7a546461c6684bb78fca48fa577d65b047927562b98bc687df1f7c1f747db882627520c4c7db03110f861ef83e0936f26dc57749ff80a227fa033c20f00cd042e044810a8f972edc15f438f871e1f2a697c2130dde187a543c3dd150d32362ef8c8c892f051c24b4d0b849e45ca62bc59b18ad33f613582f299f750f48ed4a19974a28645514cf580e633d413f828d195533d664e828319b5328e0c0837698830f941ef8b3e86330cd418c4a1986322d02505d6fd261526f64de8c39189e0a6462049bd937a0a4414f8caa937b336c14a8c9c9277169c2d28a19137a33523c0ca0b0f0224ec6dd47818f021e146db4ca18c8235c262cca9506322de25d5c319159d2ea65d58c591752355a62cc2950532356a5d5cd871ac20a446ce4ba9853e360253aca7521c923d60288a6884d31a0c054826880cf02b4033802490b72cc41e64801920a216c47a88591002192402b862708de5614338945b010129fe5d48bab0b6128666858d090b61261670582831c9125c6b068e8a87b30a0c4c289711c0628c469743d387a62cbc1ec8a848db31b645b5490796a60144544477794321d6602889f28db3174462c466f873a160405583b1149e00141fb95890f361d3439e8759163a20b4337890701461b6453f87c70eee400253fc0ab14fe0acc6508da90daa3dca36cc005207a40dc6d28f710f8e1b641248fd505663caa53fd4090daa29fc6d34ca184a2093c6c14907800a028c4838a81a9ee3a2a483d0391946328432e8eba8cdf0e741fb80ab07621d6458e882d0e9a1e6c002866f00c243d474594f72072028a3accae9083919be0d980ab134a1d341fb879b073a56245278005163a) (ReplayFast.packedGroup 6 0x45043eb84f7143603042e0936509e203c45c8849d255212fc29a913f118503de8a087d709c2028445a84f7143603040908005174a22ec604936509e203c45c78b0501ee25f446b881b026e01c45de82d520be35d245dd14111e102860b491410af21f5c05093e3143502862b280c1254610ac5e388df0d3a22ec0508b04943b2ab48d94a1b970e1f645c24a159b3a1b2c6cf4a13a9ee1852506ca0d1ab6359419d8d58941b28346c983451b19283619b833f1b4127ae180862492fb0c0c3124619a0de18623f1c20d04220af23c7c50d0c4b387412f86248eef097c53a462594ea45042f289f3151e287418c839f1411097e4f9897d143e1f8c507825f073e1f8c507897d0eee27ac3c786248fc71ddc8a0897d151e27cc0288a1d063228241cf89f30eee25f450e8051151e0c64504839b0fc628324bec50d0eed1f8e3f18a13143e286c4f98c53141e1d6c8998a0d151e287c4d3968101e2285407b918d12f91f8e50d89eb151e287450f875b09da13dc50a8a110b1228348998a748c4b2a1c50b89f30bca2a3c1d186250046287450f876514361c641cd8a0d18a6284c84f87e2950f27cc2f28a8f074618940118a1d143e1d942ec8a1b150e284c27684f7142a28442c4839b14191e3e3f3914113e607044f58a1f0eca176454782c10746287431285c719ce2c2450691e712ae41dc4a388e70f1e4b3c98d8a13142e12c625895ce961327cc2f28a8f074618941cd802284bf097c3d68a0907aa277a57ac27929ed04562e48b3d150a045459b8b0909fa535c50484f7166a07cc5679141167e1aa457a8b40961317248e295db022a2cdc5998b3d150a2cfc58484fb166a4fac2868b4096132ccc08a8b37150a28241ce8b2d17ba2cfc3eb8b3d0bca14345a08d830eb61c9caf880f1220913865b98b40822b2a1427a8a0917ba0ec42b785c90a1617742f28195238a13c4276942b24e21f5ca6d8da702ea045401295f12c1a16b427091411b052bd61d8945694ff3a2c53f842e956f011c7784a938ef21e9a548c21711dd1de63b6868c8d7f1e543bc40c38d7e27cc0618a96951f097c50f4a7f832a288e2c0839f1bde23b40dd49f9832a079c16a909493ef071c08981e684ef084413b8f609233107448c47cd956a1f324d1d2cb05923aa249dc257049635ca491cf2b1dc209446ae4919905a4cd214ec29d122b2454151829f1bc524564fc8f1c91eb520cb4283a091df3cf477582511acd0f1e30b83c6915f375c147905b10f740441a08ed290a33e5c74e83411f711fe67798dd485830b0450f47e5876230d4809470d8e1a33dc147887b1db11f6e92786b48f6b2adc3c1c8f516011c5e7728f3704a23582386cde51bb20944428440b83de102c7524691a04a561480f462b816203b22f7c14901d5143631585ef0a1a55442cd8bb70d221c3438b91508d2355442cd8bb70fca302c2f780050d2236541718e4a86c70d8c5424691aaa2166c5db87e51816001434847599b0e36043c18d8a8d633f246c08fcb2b0a3d421b2c36515ad1a9654a8a97154222bc54f468b8d160af22f7c62b0bde54ecb3787e5000a302c5db8a830d230b8c15e462b8fca59bc6f845efaa7614343f28b591be254ec33a86730a1a1f946148c9f05c6001415e89f10bde0d4cae0450d8422083400282bd04220834002850d000a59e4108820d001e00744774625941e0f7450e43d787ae0f8c54645efa4ba3f0ca9d450f80ba0092160c50f0eb20b02287ca01181e0b06002825f0f5a25cc4fb425f9c3a1eb48a08b0a845f31c415a40fda15e0fa2073c0e721aa0ad47808353008e03f42d3859728921ea46e0822f0626336a117c0e7056a011c234860321aa3c041a980fd1bba01cc6f794492c66142c05d90a9051a24546718cb9183a3354601815119a61c1c09f81a515262efa09fc41f00721a4447988a881fb16a42d3813f0799039e28580bb215216a42d2850f0aa6165c16084d101ce293c15996b70f6a0c9c6d580fd04be14dc1478073045e0edc1658a2303de12dc7b14537949e16a42d385a50a1e14442cb8be917c229fc5f5832f071628c45ed425f8a1602ec854850f0a2234045a28bcb04be3424197838b08de31d41288b0881fb0c9c527850f0a220cc49f08b4517c20a3c03940e78582142c28880fd29be039a07ec5a70b2e18fcab387490f4d039e2d285970a1602ec85482c109a216a42d3850f0a2203f40738219065e0a9c4d142c181560da41a9836b01f904fe16483c881fb165c2d4850b017642a42d385a509a21ea407382a700e60f3407e813f0c4a248c67187db19920ea4547413f8a16336c3588cc504be0ea454840fd8a1602ec8548b85172e2d9cb6389150752330205dc0bb10ae0e7c28580bb1eb648da05dc0bb06d202ec1b580bb015608342d485110aa603f449d80730a6e04fc6718cb104fe18ac2f782c08c5714dc09f80fd127632c405d80ab1a2e341420f8c2b0072011c3158bcf06a601cc67185a90b4e14441e68cc9075205443528c0d00ce31e41268af48d4b0824054965f00aa5772315c537027e03f449d8073196202ec0558ce3041a16a42d394b7181a0d4c1e68cc9025a0ea4507453781fa3dc42a785452c660ad424c814501d504fe05d813f11b602ac64e85a70a16165c3d48cab0f0a2e5a09fc0fd127601cc02380bb01563dc410685a70b2e)))) (q (q (ReplayFast.packedGroup 6 0x3dc01144e18a12074c5a844df8eb61a744c843e198820f8454244dd830602c43e085cf008a55a4ac584d71706104444b44d9991e3a5a25acfeb1d460d047df43d9815636e46e28a4f096a0f6464782831de638e401c88ed1a6e12ec6fb824d100236ac71e44bb871620c21eccdc5096a02ac6dc8a4f1c0a324c6e683411bf623b46d5883107160f6225aca4f05020a6c11d44b1949e00143f495d10e411026457885084773ecc11d8dd11d3508ee19a8db91f4e0d047ca88ed1afe36ac4188fab06f20e2cb598f4f1152192412890bd04750fb670482891c8d0f3e7368ade86df371463889f0869f1d24ae884d7069d0d6eb0f80d4869b2f0c0cd42b7857200141b683b115d2028c0ee836d05721c440c1834d07ea19bc2f1961f073a06cc3a683b115d21d3c3cd83d113be4e0c15b8a690982502416d8153263e0afa15bc36d05721c440c1834d07ea19bc3a681b30e9e1e7c00282b713f253dc2d6815521de1344919434d85721e6c527800506da0ec41f8884306b60dbc0db9685079e2ba43a6839d069a028c0ee83ed06e60b1c204434d87e2001498f80a3069a07760ee87dd01ee2a8a1a6ca4f069a28a40a98a908587293c26f8a2521c616ec5688ad90ac62b8c39382c288132a441a643cf8e220ae21b7c2b906da5bda1adc2b906da06ccb7b4153802a14440a99472869f48fc1768c0a857300141fb83fb057253dc0ccc199085d0ae61fb83fb2c3e3ac41fb83fb0e9a1cf41b6874f2dc6011415c834f06b606cc0d7968513ae30445dd91be86b70db41d0434f87620e74204818314ee1494ab4870b0e2a06748a183ce84bb216440b939a83bb2a7407bc25d0142161456e80f72ba2031c3898b3b115a0f7c3888b9302d21bdc3e38217069e221c8e394f1110903de2c280a12ba2031c389825d15ba077405085852ba203dc12e8add07e222e4152d641085d03de1ce825d0142161456e95d1018e1c4c5cf80f703bb12cc3b68e5e81ef2d4c0ca871316761c445c981690b82142438486f70bb2272c1f88b63065a07043b291e3062e224444988950d5a1b4c36786cb0d6644d44758fbf201233145c5851f09360adca7b873b0a5210a45fe81dc818f02842c289cb173e097456e95d10fae136407b80c7073a0e7c5a98b3b0f460fc45b1831711221ab436986cb0d662e2c26e81dd823a50b4274969317f653dc8e5835b1f7d031e05085850fae574412e8add1396136407b836f17260774521856702ca031c2e28b9f0bb21e8c1f88b6303821d9425a84b1054912d628484b7096a33ea1b7c50b0ae64d742e891772ab212ec02684450f4622e43d0836f159107762c280a1148603dc26c80c7173e097456e95d10fae144c0b284e103ba12c62be85e30f4635541f881831172309c39781a109221d5a0eec1650a1217142ec87a307a20fc45b181c10eca0774417883311d244d425844e18b0a028452184d9018e0a965ba861d0f8d03de05095d101ee02842c287d72ba214fc5b195591726136406380c90d420f44527816909c221bc15287c689c303242e28837119649ec98e44d989c20284ae88585173e097456e87d709b236cc8de85af0b7e520c45c45bf8fae46f43b485ab1b662d8c52780ab139616041ce819516a60cb444883170da61b3c36590091f7e004415b86391bb513662708a4f014257442e987d709b222b22c2c25d00a217da12ec1f504b913663b687a0897717449ae8a6d1ad64cb4397876d11710976050825d03e2290a12ec0a10fae574412e8b93073a2d4c0c78b9f073a2d4c2e8962516761c44aa1876d11162d8a12ec1bf0142574428985c103e2136406381f5173e290c12e8713167605a42ed8b8b0b0a2dd48bc92a311b2237c471888f228e232441c94f9073a45345a9872723c62d8c1f8818b03b212f425d86cb0b7d176e0fa80a12ba209743898b3b02d207c45218b9f09b2031c0df86b303e618942ed839d16a622445b183f104d653dc72545db893a0f7c37f458583be13cc745425d814207d45cf81f11486136406385c10a1206fc0ef95d10b0a236446f888f11923a2c2ed80c90d42334412e8b748bb71f5c1ce8b53073e176c59d458583e202840fa8a430b0a0e7c59d45858fae0284ae884d9018e07d40f88a430b0a2e7c1ce8b5302d24a8c0f98b750c4a1eec41a84f317161acc4488b6307e207640c5483582d217040df81dd07a21e8a3ddc7d7105e223c2edd1e316c60fc43d145858b8214240df80c90d420e7c59d8169254653e40f98b75105e20d431288c904bb161412e44d983ea0284ae884d903e22e7c52191230e262cec28481df031e1c9c2ed8e8b09f22dd42b2919325c9176e0b486f70b82236428e856516ea077c27c8e8a89b302840f881df09c207d45cf8a43073a45345a9818f0e4e3a2c27c85090bb62dd42b284ef1dba113435988c111a2256426c85bf8b1a1eea270c0a12ba203de3eb87a2818f02840638b808143028431284fd2282028431288b509ea58c48a080f70142189427d8a1b085615942e084e1174a2e4434e893f093a113489b44e188561f645c78d43089a1acc468893d23c21b5441f40a1a28202840fe85be814358c48a080f7073e028207bcb13173102868a084e102421f5c05088b509ee235c45d80f718124d944d580eb05aa437246bd141014222d427b8a1b02d21f64380869d26fa) (q (ReplayFast.packedGroup 6 0x2b8a143c1990ea2293c05587d70fc234b41ce8a2513ae1be45518a8905fe0b942028fd884fb0014a658ada847702ac0028c8b133e36e4412823b07b2273c3cf84d8847702ac025823b176a526c0c341b782ba02cc113879b076e0ed46458dd1036d09de4d48198836f293c1ec8f8313720d0426c415d833226a40db83bd076e0ee40598199042a089c3cb879d0f3602ac1d88751149e00143eb87e101461a54350869b133e3d8c1ce82c713ae0b2c13a82cd04ee45dc0ae8ac10bb613e46dc827d0cd62b545128a9484fb0edc1dc8a4f28360a24143827d20160d0476542899d263d741a08f7884fb293c1dc83b728360a1c13e805900ae34fa143ce41201a3b3473a81d506f6295213ec3b70772293c13e8ead0f66400a13ec64b06821ba41bd827d1d8509de34d86951ba209dc2d881b31246358c36484c51e2a3b8c4078f331abe0a4c79d427d883e2bba13bc14b176506de0db8199000a0cf411387e101461a848bb80b3033208543cb879d0ea2293c05587d7073a26a41c68f6304ee09f467b89b10cd61e7c0b48a2084fb36e441886fd09a109de05186a113523d8c277838d07fa0b5c16184f9152a19ac2a08e3f051e3eb20dbc22701661d440db87e10146374467b82d70d921dfa0dbc0b3042a089c3cd8dd10ea209dc01f800d04fa46dc4eb870d13ba06da13bc0b30ea2089c0cc8dd119ee085405583b1000a2ca44cf89d71a5a1b243bf814b05a61c32059c0ab1e020fd40cc8215044e1e5c3ce879b0ea20a241e38005133e09dcb7180b3077a0ac40d9842305be4f3c62a85e1189a1b2405140b3815609dcb7182870db25b8c0598045279e13342dd44239aa6275a1e3c6ab03310eee4158d2c84ef26a4002899f231e02ac1d88a4f0776108c5338a65077a13243218277279e3d8c35080a2877700144cf80ab07620eec1dc83b5050e319c99583c7011202543cf85170c3a1324926851118d10f1e6338005133e506426487b30c390a260a48199800a06641fa4287986e0a0c5e44269949e02ac6f58bd9130e322c6e48341078e377a10ac79b044e09a43ce8797051208541434289852a0a2410a8a4f0b0a12d403989ef17924cac70087088b0b0a5410a8a4f0b0a02c477689ef13b5161652789ef0b091c261a48c668b0b0854991833f265509a61fa8a4f042e0e32113ca4f04d2085c11383f5071b26a44eb427d8156060c52e852126b9089e134827d044e1e6c143ca4f000a0fd43e383b5076e3bbc19f828684d309f411385850f9627bc1fa800504d20cf64d4899e84d31aac11382690f36293c1fa83b5067a06cc3844269834a048411385851df209f43e583f507461d4479b8de7175a46dc3fc8e89006207544008d61071a275c16982d1153e1dfc729866b04d2015467c807e9003052c3e547f983660fd48db8709844e09f42c287cb07ea1d446278c5113ae1c5c0dbc1b71d3e1c243eec7411d7516161fa82270ea23cdc13e8de70f36293c00283b9076e0cf43e381211352267c0d281b31ac21f3c772871700ae161448247cf858e29423e3ce8b0f7746dc217438d82423b9479b87171366050c729427d844e1e5c3ce879b04fa0e345278f411d12313c628833d07760fd426483b50a623cd43d9c5170f3f293c002816717262a6c8db9200871b1e6c1138a4f04fa0cf41c6834907ea0ee42518c66871b1e7c3cd8227149e09f419e838d07770eec1fa479f8f36293c13e8227067a03ac1fa83b90292505a1c6c79b0f2e345c68c93ce867b0e343cf900f067a3b423cfc349067e3aba1c6cf411d120d0478b427d844e1e6c3ce879704fa5b8c5278cc716d602cc1fa8045071a4f3c2ddc0ab039255a4b288bb4871b1e74b718797149e089c3cd827d198e13345b5427d87ea5b8c1c683b9077613246488c5104fa36f465644b587720fd21c6c0ab0f665944880408180ae11bc01780812ca61ff211dca77104a320a113c0ab1b721e743cd87511ba23c0452c823b044e413c8218e3d1d920754426423b800a048453f422787ea02ac113883122660e340028a23133d089e0558f0111da37446dc879b0ef6293c3fc879f0f76270411d8227096a0f6412c82dd0df2280a113c77b0f3637440558f01149e1fe46dc87bb04760b1c113423b9d2a3df46788f5e844f27bc6e88a4f0f3602ac6dc87bb11da1e7c11380270f3a29643bd800504761f1c2dd87c982d2349a3e3c3f513de26a405582290c0237440028e95133e156451145bb88de048420f85bb201e050c0d481511cf2015447987fd00fd16ee23796492d663d7c45981a905a2200c2dd8e628f77411c762834120091e7e6da8d4d06823642384c9ef073a0014ac1899e8bb7176c73e82511e763a1c1a08f14878f0ee43d783c68dff14345b146cf944e01445214625a8b2138a0e1c1c303821f3a0e1c1c314ad138e0bc8abc87db1f245cd4287932e0fb414382a11f65119628b8a1680d301a424884e308c918767838f3505063bd22fbc38f249d176e77b8be71b260d246a24277ab8209da2dfcab50fa916ee02a807e8b0b31b442c453fa5c2267a294c1a90e0d0d665808a690f064e82149c055083e1ba41bd8ebe85030a4c294829b052e0a048188fb5149e371482d853f00960d6443d453f85360a5c81880ab044d14a64c28e49053238c46e28a4f0156089c6e883591bad1496b6e8a028a3f) (ReplayFast.packedGroup 6 0x4cc75340c781560d2c039839d068209bc37a81ad0b020ec4002847d018d0d060d6834b00e60e74055800507e236ac35a872b03bb077405141ad81560d2c039839d035a0fc44768dab064e1f6a0d6c409163a02ac1a5885726ba01cc1ce800527c209bc1b982b30b2a108c0d6834108a71094416434180e6293c820900106823b020d6c58100e602ac0d78f1319c24254a39882d1b5206b4534440981560d2c42b90d500e60e742c080050812108c22981b30be2012c35a855b2b261cac20e968717fa141a229c073069610249f080ab073a09bc1b984230566293c0028ea708e61074229878288fb1cac92087570c764542229c0a3083a5a1c4be4373a1aa01cc52780ab06e5102686a8073149e02ac1f883b5076e0dce1938408869701cc527845307e211f4254821706960edc0da807313de05241b9434b949e114c1f884a9042e11f4039839d015600146028f31236e04ec1a5838195462a242028a56869707d426c845307e2293c254821708fa01cc0558c05236e3cc46308c5f18b60e74665858107a22b6c5718ad10ac605a43938e8d035e06cc67084b5048a2a44775874306f60e042b0834b0896239444144d988a601cc3b6954288fb114c039800508fa4a9c0ee447d80e64a9c051445388a6001423980c7818e028a239c0730ece46f423980052d3a13fa239c0730ece1e842cb92410b021cac3ab8595073a02ac1d886752b8211f4248445388e6114c039842313f1114e7278452899301cc52788ef2d920cfc6b644b58b0201cc05586010c16194c3f2447380e6108c2ca839d1996160452784730e4206bc0d984a90a7643ac039839d19961604a618ebb03ce1cac22944a9800a127e3c189d688e701cc2ca839d199602ac19686050c1a184c39487e51cfe120433b445380e60e7420e882d149e02ac7f48f0b1f3110969c18051120e2e7c2008b628847167441e40c7818e43e21e3d5d1078e1f5c2868b1d1742483c5b28b9b07ee062c1ee88dc87b318dc34343c7963a0f1c3ef83d915c2014455043d98fbe4eba1e3c7d7241e2c741fb850d163a1f5c90784a8877b2cfc3ef8b3a87773c6446e40ff9bba0b3415d400381fe000c080438d9a2a58f465386c9195d02ce3648fcf054602ca1b8cfd1053638ba1aec2bb0ba229f219ed27f0f5d0b0e14b8d3685630a641518d308527180c5f8428985320a3474b427f84fe35fa143ce9b04fe3a8a13ecfcd204a1b44816427786ee0ec2115c183213e08aa134c35d29c108ce119945e84771dcc346423394c20a7c14a8fd0833309247bc407380e60fdc0cc8aca837b51f43b28b66833301cc05583d10fae06f41fb8199032a46244ef42278f86527a0ccc199000a06f4745807307f60fdc3a880ab0bc208ec5ce839d0e56275c1348b8b2a661ab43e2826b18c609dc1438233049e09341138c3d1b59089e0028e8b073a275c52780ab06e213e41138b7504fa11340b487010aca114c23b42338ea20014745823b00e60fec4eb839d16a60a1c11983f7015634b413594f7149e27345ce83a305123f847c586970e92249437d8fe4851319ac1288b75012a13e48d08d86850f01cc1fb800504761d441fd8e8b073a1cac0558d2d2a66318c2f085810f8a09ac13b8ebb29ee275c5ce82871ea63d5433594e506e10a1e03983f7000a08ec3a883fb1d160e7439580ab1a5a54cc63185e10b021f1413582771d76293c4eb8b9d050e1d247bc82270e0209f2143c66b0dae09645ba80951ae509de2d48f7a84d301cc1fb872b25f508ee0de807303ea2b843a88a4f0fae08ec13e81690c3508ee1fd89d7073a001474583f70156089e39585e10a1616041d894f70822318c8268ebb1d6a3e8c084810510ae138c4114215a36e0fda0dec199000a2a740398aa10b720fec4bf898307ee1d4405583d10fae1cac6968581037a0e7453492fb1532085454a809509f22a5c34e849d044e54d4849893d22ba233c46686270cce23144a388fb097e54443c593d9006a1d7437392f4844f16e422585350932179c214849e842b1cac2f0856921b619ac22688fb11fe23348f08473082253dca99826b08521ab4187871d01e22a5c48980e11262167449c41bd833201cc1fb89f3237200149e54199800a1fa4039c199037a01cc1f887d7073a1f840d641bd80e60fc45468199149e0f443eb81bd03861f841ce8aa313162a220dec199073a01cc1f881990fae1f840dbc005120e2a3454e8a4f07a22a8c9c1898b23ce1c9c0de85870b1e256cb0688d301e2047454c84db0a6a4bb20d6c0ab07a2008c4ef8a4f03ea5bbc569419983321f8403987d70f12001405583f1054a3ec20ccc7d7033207fc3f08972833300140aec6cf278a28b2059c6c91c2d01ce1fa80b303320854113879d0f361d4452780ab000a05742a285530aa2153c2cf85a9036e039c0a18bd71896079c5fc828f133e01cc1dc83b714ce3114ac581ad03c201345d88499189211bc56a41b78b4a142c05589871b72134478988ed0a6e0a6c46d84251949057613487510f361e5c0cc80b302ba09dc11381b704763744002899f03661f3c21142698f361e5c11380b302ba09dc0db823b077208543ce8a4f050e276c14d8268850f09dc002899f016606640558db911da1e6c3cb822702ba09dc0db823b029a044492782e524ae03c4298800504fa0a1c56e8ad90776))) (q (ReplayFast.packedGroup 6 0x3da21a7c00506e240ba1a5c24301450d0610a8f90800319240008670864b00140c583f311ba07d446e805115be1f7c5704267800a18dc1338d2f07910c2e4b8842e85e30ccc30982788517001406a8dab05161d444d7428b800a0a2c06a863b1b560bc43a8831300b50bc600280d5041a0ca43f482f0851700144f889ef0242179428684fb03a21d443d1824313563dd41458fb485e300143d1805b19e60a2c7da82a31c150a2e145828d1c91021601f8084833336c40cc8f3a8583119c8a542bf96c627fc54642b9807a02b428742ada5c228aa055c14513dd009e17282e303d90016013800480e72e6c0288a9e800b1e2403980ab000a349415642b79fc61b6c50242818502414c82886cd1fcd04c66b381311bd90ace7c0899e855b02ac01383a08503568c7f686c90dae3fba034c51f1735001600281dd01560f4403489df004e0a045658fb08503009c0348005054909862f2850d0045090e07b858301ee2a8210bced31daa1b24767421587ae123455041b78c1a18145648c1a836b3a8c750829f1d0106be2668049171906b6620851e82b7056c2d84139800a173454940cb800a17344c740c789fa13ec2224099850226fa042c573140d01a63c48027873a021401380690b0201cc52780ab2b120d849af83b9076a00340c9920f2872031c388809907e2032cb6c8bad0702445c10b89b102d21e7a065ca4f000a31dc63387c90701031e03480ab004e4d7c00694392b12064c1dc83610b02031c1fd87b10375031e042886c813302acac4935f07e20ee44f78c870f95009e042802710d90216b42839d015600141e8808503ba277c0db408580d202ac1d88ae907ed009e034874d0e7a0e742c080ab0762021404c8cbb018e009c1fd80ab076232ec52794f713ae3ac406e80d70272032c4058c9b187104e60448b3114bd032e6a98bbb0cbe3aec2b081930485009e09080690e9a0e742c080ab21aa215c31f82292d6e2694b5582ad004e275c0d78685019604e40d68d791f1627047c441afad56002405589a52d6e215c86a8005048a43d4acb860d151654c42cc85cf1fae3aca065c073254e0e8c09080690e9a02ac0028685014e0984434880d019606bc1a5834f029906be0538261214a21c418580f706e610220d6c24f049a35f209ccd691e9a09647a440c7810a0fda04cc085057201a2042c0690e221d341ce85810156031c051808507e2365415b800503ba02ac1d88073149e32ec04c9495076e04e410b89d682733cf47a181b50d920b5c7a2409980e6293c00283810276445c10b8e8d02d2438a042c0690b0202ac1d880852c3e06b2042c58100d20e7406381390e9a01cc00281af036602140ee8099084a50220d7c58101560ec40d6ccbb010904e605583b1083a0adc65d40c780d202ac1d88ae8813300143c1408580d20fd4337406980d2275c04c8231027201a404280c707f601cc00281af03662a042604099835a0264042839d035e01cc5278ccb199a228453c41af818e0fdc039800519e504e60398099010a031c1fb92a7096101a603980c707ee06542f181ad010a0e742c080ab27e604e466586530e8601a471a4139818e01cc1fb9541027106b62c08073073a031c042809901561ad4396872b035a0fdc0028e8b039223d20d6c5570abe01cc527800502721c840d9849f149e01cc39083fb07ee02ac1d88005099256cc12294c302a600249f98a1301c23d8c05191a10d3a1e4c5704139800a574204cc085018e0fdc039839d0b0202ac00283b9076a483c04c86b52c9a1cb41c78015048a04e40d791b72ba20fec0398a4f1f32445c3d881ac835f0c442fb41ad80e6293c0d68ffa8273031c1fb83b5027208520d6c8ef2d920d2412b8d50827301cc1ce80ab01321ad404a85f68133031c1fb8073076a02ac1ce9525197e02141fd8005078e026458f86050c1a1ca433b81af0366425474589d709222f4c630825329ee32d204cc0c707ee0ed400283c701560e74a928743013219cc09c886d0bc606542484139949e021403980c707ee0ed47cc920f073a0fec8db8095222e53dc1ce853b2806091204cca4f010a001406383f7076a0f1c0398f990772483c055839d2a4a0fec2c082b3236e445ca7b8fc701320afc2a3813881331d0ca7b8fc70a7619dca618ebb0c06177c04c413982720bba042c0c707ee01cc00281ad076a483cae88084842b001410a8e8a810b06b404281210567031c1fb83b5236e21b2042c0c707ee06b41da8073241e0b041fd80ab05660ab41ce80a3010a18ecac6800d2abe0cbc30686130cee13cc36382f0810b031c1fb81ad076a01cc1fd83a321aa02ac42b82b3055a0d2c1ce85810d6a1024211838f0a5e11cc1a080850f663b4a0d6c0c707f60ab415980ab10ae43541fb83a300e60e7400281ad0be21ad40d9872d0e56028cae8832505820534a61834b0812108c1b984739c921b5c72144239f6a1b5c7d74409a0921b5c8224373810a3dfc6db89c120a10d2e7f68e1b1fbe02147c9432580e63fcc00283030f6906b606383fb056643540398a4f064a06b409080c707ee001469c8e8a864b031c1fd82ad0156215c86a83f7074601cc0028cf300e6293c4288dd706820d2c7fc808510ca3b1c1929006869701cc43d8a4e810b00d40538ff9096e02121a0c0a700e6293c82d904b1dae249c7fc41ad9bae) (q (ReplayFast.packedGroup 6 0x36747918033034e00140168fcd007258220d3c0051f9a04ac1298101109221cc1824101800a2c5410d8101204905ae0028033007a00b415e80b11f9a39a4791803902d63da402c824726fe215442481a7043619f480f41a7800a00b401c89ba82d70014019802d1f9a39a479186ad007205ac812827d04aa19b2016c005006639a47918cdb19be00b46ce813f05563e7459188650fe6069c0e8c8771ed1069e0028cdb19be4e140b6c24b092e409209fc03913dd00b600280331cd23c8c01c89ef000a0aac7ce8b2310ca212c58a9025005a086c080c3b3203d00b600282ab1f3a2c8c432884b162a4094016813f043e18cc080413f800a09247b48cdb19be22841c58ff5067e04063a6902e806700147348f231c560aec06a80331b3a001402a8123014a0b241639019027e3da2019c005057600cc06a8039092a0b1c04f8311121a3da4587826b05920e7480c83331fea0dec5aa80050072027c3a8874d073e40c460287a3048500ce00280d505763c8c812803304960b1c7b44033800a035415d82c7000a3c8c8128e2b00660aec01c8f69270a215442489ef2255033e23385268073001408080391b3901f602a81e12cba241201cc00503a239a403e80cf01aa00e41638f6900b20b2480c82cd205a3c8c71580a5024204fe124825d2731033e00280cf1d7200e46f794f68203052c01c40cf800a033c03e8e2b03aa29a2067c0050072033c1db40ff8c76519a067c00503a239a403e8e2b014a00e402a802901fe409431d80cf1f3a0a9c16382cd0f7e36ac2348f69205a407c005804b040e192c20f8eb91e120d4c8178ff50c620544374910f0fea19e444096e104f1033e00280ff204a18ec03e8e2b005207447348055014a0484a338eb90202144c3a6902f0a2e407c42b923706a612bc7fa81510f7e08240674101820253dc01c4101800a03fc812863b28ce3ae4104807d1c5600a40e88e6900aa02943df8dab1e12407c19a8353205e107c7fa81510fd62074454816d00f643da07fc00503a239a401c82511ed20b1c7ce80ff29ed033e0678809100a001c85285fc81ff00143df8f091bde407c8178eb90a2e04fc0a88ff501030d4c25d407d829200e60028081007209f481680ff1f9900e60028039020240940028f230c523f3412a8081205a191c15d80bd057a0744734812119b2337466d8cdf028e367402a802d06ae407c02484cd161a12f446192d908ce11c42358373296a489c3008603040a01f40d481a71d72239429185210e4612844a98a6d1ed237741ae855910fa3aec20687e8840b18a412a8f1b1005040600287510e9a26b481887a3019714341a54039800a07447348fcd010240b409080cb1ed20bcc1038059020209341278d9d204a0104ac78b1b2d160da431d82e91c5602941028039203e123c4ea935a840b001407fc6d301fd04060028fcd010240b4080820485d32b941574205800a3f340e88e69010240b49c290bd10e2048418640cb81962c0c0028fcd0102040481640cb800a02048168fcd01960406369827d01ff1d4481840cb800a3f3466d8cdf01964af481282591b3a1a9caad40cb800a032c4f882db1f9a13f44d680ff1b3a09641e840ff800a13f43f181d10082025457883ce819700147e680cb204a03fc12c810081ff001404080cb04fa03fc812902d1f9a074473487bf203e0d5c080c1471b3903fe0028081205a3f340e88e6902420abc9b48f9c8197001404087e30c76195c3a88005135a40c464f80ca810300143f180811ed2197407f81010c760ba43a88005135a40c43b880cb81960d2a080c005204a00140408f6905be27c40a3800501fe02047b482df13e2011c0e88e691f9a1f8c6ce825905d24064578820481ff00140408f6905be0af2040c0051f9a0744734808101fe040479182bb01c217b4016803b1b3a4d1c80f4101800a03fc04081d11cd23f340808d9d029a09341d982af203e3e74017961b0ffa5b5c1e3c4671505040635b808081ff00140408fcd01fe09341238d9d16363c8a07fc0050102074473481011b3a2c6c15e868b01fe26a417182052031040600280810ca207447348059024201c40a683b3203e00bc1e3807d034a06a475c8ae51e460af434580ff0c6a0e8c4d482e3203207840808847043a0cd41e486c709ea267a1e4c00509b9040640888a302010f1e002808103a201c40a686511cd2016409087fd1022228c57282bd0d1603fc1d182e320320784080c40702021eb426986c6810300140e88e691f9a40943d58121078e093c4f882bd217a21c41828005028e36747e69025049e048404083c8878f001481283c71b3a051c0028fcd03a239a43d58859102e01640908e2b014a03ec0f082e320310f1e00280711f9a07440a680050162074473487ab217a21c41278121060a020480f83b5899a0ed20e8c005028604f44f882e5000a05046ce813d1c5600a40a189f105763f34090902d03a209f431d82dd1ed20f1c18fc24d00ae214a0e8c3ed063e00140a1813d13e23f3409089ad20621794172902d0da614340e843d18ea2409218fc7d702421794286831e87931efc80f43c78352519c75c437586ea2e6a1dcc00504b2094c8128ae51e450ede0a58d9c8073001420f835306d23fd475c815100721fd432243b5809203b21b9c00508ce11bc222901e86e30014126836185ba) (ReplayFast.packedGroup 6 0x1406a8053015600141d88cb701c6061c38880a7183502ae00280ab00a6035407182bd024e0db48f289f903021334b5d413f8aca2652095c96f1395049e1cf800501aa0406070842e8157001406a80e122823a2a053c76b0b42061c87f8575087a065c2318ac880a7450402940838e66507203fca8500a22cea029c00501aa0384029405b800a1d343a887a280a7001415e8e8b0077066c16a92e0807300142f58f288067001402d4031800a4cdc7e582471e4100b60028082805742447454029800a37cc1478f4a800300a400080390f1d00a600080391c39000600280291f9a00ac0028001205a00a401682e5057900b60028001205a0b940028039000240b401892d5005227c426682eb1ed202b417684e5095e1f8c01686911b3a0ab415c402d800a000481680291f9a1adc0164031800a00a47e6802d000a00a47e68001205a00c4272802a80630014018803d00521f8c000902d007200cc734805d05724c4c9bd81c509ee0bb484a921680670014014812d1f9900c600280291f9a00048168e2b13e2049c1728e68805b04d46ce402b825a39a2014c005005239a400082d9205900a60028029024a38aa014c03913de00140148f690056367400282b51e46000481682cd1f3a00e466d8cdf05b239a40168de10cfa407c0b68c2e805b001424a848b204a418c80f402b800a0004816812905b239a2014c00500020b4c8164001800a00046ce802b1f9a00a401c83ea8003001401d8f69006601740158fcd00623e7434189f1005a010401486ad00721f4435d84670916409413e901f0c4e000468584af156d00ee002802b006227c466d8cdf10ed00ce002802b006227c466d8cdf03a21ab411882f2806300140158fcd005a00cc1578e2b007639a40938030807700140209581205e00e43e8944b0926122c0d9901f1d7214bc0998464806700140158fcd006204cc0968e2b1bfe39a2018c0290072280a015c005005636740028029005a00e44f782b51c5604bc501402b800a00a40168039008202ac715802b1cd20494501402b8fa229a45018525040213dc5804029800a00e40158029006639a401680ab1c56049401880591ed20b3c12f85f9203100c6002802b005200e40198e69005a02ac715812513de0a9c7ce8b2310d2205c05280fb03be1e3c7454029800a00ac016813f00520a9c7ce4029800a00b401580331cd200c409f8d9d1c5600a40918055007202a459195c310ca21a426987ff101a205c311957d01f612bc280846703e201fa018c039040900ae00280331cd200b401c8fcd006200ec6ce8055025609641dc896d204a0abc728863b28ce3e741a98eb9041202a45918ff50056081a01dc005005a3f3401c803b154a027c7b4824f02d500ee016803100721c1400281b9007200b401880472c9e3f3401986ad19b6337c01d9025049e3da403082f528e500ee0028039005a00c40238cdb19be1212018c005005a00ec6ce8041006639a47e68e2b024e00e40538101070a519c19a83531d723fd40ea8151041600c4093896d014a43cc404881f000e56bc02981a5012d0406002802d006639a47e68e2b024e00ec6ce80a70d5a00e4300863b204a09f485a84271ed1029e002968b1c5600e463e8def0f7e23b46758a1706ce030a01dc005006639a47e68e2b024e27c4016803900aa09641268029204a3da431d865705b6519c01d8469045200249e083990eed00ee0028eb9006639a471580a5005a0834356826b1042187c01d8353071609ba01dc005203200e44b68ff5041605443f7881301f6077c48f86eb0e6100ce002802d0076367408080331f9a0dc44f84033800a00b401d8d9d020238ac01c803313de069c1538f9d0d06029c13288652142001431d94671d721d3433b902f08ce1d4487b89ad203e13dc23641a7800a00e401689ef1b3a0b447b48057034e38ac30682cb05aa3e7480c8683014e099443287f3047a0de41bd8ff506a64b8cac64033800a00ec6ce902504a200ca103cf5910c90406002803902023f34102c9ef056904060028259049a40947b484171f8500ee002802d041a00e402e8041013600ec05682b901563f34080816b892a4092080c00500720104a25819300ba026c2bf8cdb19be093c7b482e728e64b8435c8459145502ae05582b4807700147158039005a010402e809b092a409401d8fcd13e2093c1b0403b800a00b401c89ef054e3e740538005005a00e44f782a71f3a0174020809b0916407c233938f2d1657d4432902f15663ae2016c0051e4600b401d81011b3a01740b582bb059603520b5c00519b6337c35d902504960742080c00504a609240b5403b800a00ec08082bb057a3f343f1802d1e461ab416e82e104d63da480c82051b3a0ae4970820710aa42f4424887104360c1c80f83b304f9081e00280391f9a081c11b8ac703e60dfa103c3051402283c43a83ff0fe608da102c13513d100ee002802d02020aec15e8fcd1e4600e4102901f007618d416e8f691bfe3674a69813510aa0c7c3be8849034a06a410e8eb9066a0f244f541a7800a192c0194101800a3c8c0d38d9d005a0b447b4939910aa212416580d509460402102c4cd00923bc20d3c005005a3c8c01c8cdb19be57d44f78eb9006e0b441658f691f3a03544888497108e44ac812416b9f9a00ce1688f68805b0014734802d02d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd412245b59d020a64744440985be014a1dec34506863b5a188cf4706220d1c74643bb8ea20eea1a7ca9700a22e020cbc19721910c964c985b50001077678482ba83170d3c19281dd23022b7454e818b0fae4a9c5b183d503e22cec1cf8a42869f07741929181069e0ef41cf8844877b07741929181133d00863b38213001e008410683b1073e1c4c3f68ca2877710243a6867315920f5a192c3252ba10d3e1a787d7066a0ec4574837a869f062c1de83350fae0d3caa08ae103ea23721a7c34103150c960c58325073e0d3c1dd8b9d07c62a721ddc32507760e7c1a7818b077b0f8c46e4325864a1f5c90a434f877a2cf214dc4b705460a6c1e241ef9c8e386414c834e803f199c00f81ef0621007e00f903a8ccf00cc00f8fec8c6f18dc00046518f7e37bc78485e68c9304ac10f463784361b241ab46359c9239ec0918db6867b18d431b4005800a0cf20dbc005036d02660028098836b00140da40b3800a02ca1adc00506b5191e0028aec8c8b001448a4637800a2ac231ac005155d18ce0028e908c6300144d74233800a08ca317c0050fc50c8e00283228c5300145064627800a26f2311c0051231187e0028e848c3b00143ac4619800a186230dc0051439184e00289a28c23001467a460f800a1e02305c00514e10a76002829c8bfb00145d44285800a0a122fcc00518ad17de002885a8be300148d945ed800a38822f5c0051a25179e0028cea8bb7001472f44b3800a12ca2ddc0051e19168e0028a4c8b3f00149214597800a306a057c005015d165600289d88b1f001443c4587800a298a261c0050985161600289a08b0700144e8455f800a4d222a9c0050c1d151e00289ba8a8b00144904223800a088a29dc0051df914de0028efa858b0014162418b800a062a298c0050d11149e002969a855300141544525800a1f4a074c00501d1148e00291e48033001400c451b800a4342287c0051d51141e0028f8c8a0300147c244dd800a384a26dc005187d13660028c3089a700145e044c9800a292a25ec00524cd0eae00283aa897700144f844b5800a5b02258c00512c912a60029464894300149fb40ef800a03ba24fc00516d9125e0028e82891f00146e5448d800a56aa242c0051aed11f6002906e8577001415d4473800a3262238c005180111b600294d088d700146194465800a51a2231c005210d10f60029410884f00146724425800a30ea211c0050b45105e0029334881b00149834409800a4a72203c00521150ffe00289e487f700146f943f7800a3b7a1fac0051c510fc60028cd687d7001466a43d9800a3d9a1ebc0050f490f460028e26879f001473243cd800a40521e5c00520450f260028d98878b00147e443b9800a40721dbc0051ec90dfe00287a886f700143d14373800a1e9a1b8c00520410db60028fce86cf00146cf4361800a409a1aec0051c590d5e0029032867f0014735431f800a3daa188c0051e510c360028f248617001478f40d5800a0352183c0051ab50c160028ea085eb001464e42e9800a3af2173c0051a8d0afe0028d8c857b001467442b7800a0f2a156c0051b2d0a4e0028d9a851b00147e54289800a40a2143c0051fa10a060028f5084ff0014781427d800a34ca13cc0051d6d09de0028d6e84cb0014707425f800a360212ec0051ccd094e00283cc849f00141e24249800a3e6a11cc0051f3d08de0028d3c843f001472c421d800a38c210dc0052055082e0028f6e840f00147e94205852e0a6c00041ef852a00020dcc0050372000474c82831d4107460e8827f1b0d074614682991af106e61448286834f0ac46c3416b800a0004350816b0dae1ac20c3c69f000106061498ddc82db0adc140416b800a38a414d8a62803f0a6400f412b9cb60a3472a4127800a2b248d940ab96ea014454a40a780a22e2a008c00501aa001400881490579004600282bd13de0042029c005057900de0958e8a8023001406a80e100a600dc0718127014e03cc0b58010814f084c13b407780ee2a1201bc7490023001409380a700a6035407180db01c2174c11c87a71e721e8c2d385a10ed61da401b80ab09ee13b405180f70af2355438783b1150a187c61a896302da4e0c0ce839d048200442b08a0b297a285438d85411ac505b600283b1030205b400086d50e9a405a0c0cf2d0d961b5479783d91e5505b61a183371a923aac28d8a0a8157001479c812701aa038c06d80e101563a2c5ef81e8815700144d783b0806f001479c812701aa038401b84ed085e3a2c08e8f04806f001409380a700a6035407084af015605b46a08eff1d3a3ed401b862f2af2213c45884cd0a0a363c7d4416d800a1dec21787a302da3af40008f290c5e43f401b891d1096087c19a851b2b5505b60c383a7057d02ae002877b095e014c09385d30f4e16842d387a31e7208e406a80e301b6038415e8ff709ee492c0d38a75030207bc90b82d902da282c6a88db71b4602ac6b3418197be184484289c3030205b20d3c5d32389061e0028ec11e623e9480d80ab207d049e8a08126830300148198f4520b202ac76a416d800a3e840b68fb6824f001409380d5057a3ce407082d5061505b677f8e9d1f523ed4abc862d0cf6585a093c00501aa049c070816b8fce3a2a093c00501aa038415e80050fce10bc3a491e513f102ae84c9578814f1bcc3a48db280a7) (q (ReplayFast.packedGroup 6 0x2ec85440a7873a034a001caa706b2295c745899f07be0304053800312a1029e7938add1d16267c1ef87d707da1fa42c091310e56029c06484f325f602ac569856924e5029e1ac872b1d162b742e287d727f202ac27980a715b103261ef8ad90e5617848988f2715ba3a2c4cf82fb019223341ef849d22623c9c56e85c5021612fc46288c911fa253498b88410a6a34ec11c410ba262076400040c9893a266c2e288c311f6251493a8a33097e4f64a108429017a076456d80ab0f16516404a86f7029a2c5c297848502f20092053c49d15ba3a2c2e280a7118624a44a292750dbe2104a7b86ad157608e2053c49d0baa233405386ad2a662b4c1ee85330d45029e1f785352125000e3f080a72282078c9dc914107be078c2e2837907da1f843eb80a700060ff409d8453080a032456c849d0d661d0408582ff0826508a085c6b30e3a02ac3b6846d17460b14211878d0b52072c08593d915b618948bb410b884609aca7b858111f6566c07880ef1d6a244c1108197281d032623687d709e602ac3359421120224bca31878d0396042a001c7270bb245041ef81e30b8a0fb43eb80a70b02000c24e934d0d6648a4a0280ab0f724d3c225853901e202544ab8add118a06fc93a88e729ee1d940a6823901ba09ac077839f2b25000e0f180a72282000c56c81f51715000e393914107be078c2e283ed0fae029c090839f2ac213cc96b80ab0cd6032411c876d039a2b744cc899d269615a4a10858d0ec21d8c8a488fd0d5a1abc462842d022253dc135890901de0bcc40a8865257a000c9d88e56839b0ec42c0818f29ee09ac0e68015001a064c2fb84c902ae051c0dd41cd84d653dc08883b10bbe1c9c1bc87d70b02042c12983152a4a0cbc37883830c1a223475d89592c8a0bca085d4f70222177c2c085a9039a2b043a0814d1686065c085423986a22d8a064c6a101924954a3141e386f245041f687e10fae029c1ef877b0242260c4bf8a9d1546295c1c085d50b6e1c9c0c7866511f623f4480883b1112451cadc88c5125e45143dc8a990b22162c2c686810d5a13cc0f180ab0cd615a4216946311ca1a348f387610d5e24242ff8451150a2a3444d89372b861c4c13583e70e0608e2346c18f12ba2a341c38231022253dc67e46658fae4c5ca108535015648a428ec4f31531029e1cf80a72d0e11ce3a4852288e32a8c0288b9e814f45041ef80c1153a16dc05384f315322a7c24e8a9d1f0e460454689e11545029e8a08a9d073a241c05580731546062c54f942111f623348a3920523ce029ca578a8c87bf2e041b1c34f1ed9030633280c10a3a0d8c03b83d516c60f7c1bd847324ba11c228ec0770cca0f540eb83630b8a030402881f515a61db40c5868d0ac64f6447e90770a3a1bdc1bd468dac6e2b6a332c0c100650d9604a80aa86c701dc0608f2707c600ca060c4af00ee179498d84fd015603042bd84f5225e0d8c28680a30696147c18c81d7172e1a345c743638a1a150435240c189fa02ac98d807702ce030454d850d01461a344fa40c1a63613f406084f5095e028c522832b03e20d92060d31b00ee13f405584f506c6450406043638bca0f8c286851e8183291c5cb90bb171d01de59e8a8508c24c6c59c8363166a01dc50484fd0156030451a90bb09ea2cda060c4fd01564c6c59c85e5167a471427a8d4f0b362cdc59f893f27d61ab491f8b4080ef0d8c59a8a8508c24c6c59c85c10a12179459e81f300ee030456791d9167e1a748f68b2f068207043af851f0cca0cac2788b3686c72a1423085cb09f647141b1468d98ca58d436491648d1727bc15345a3905a10742d146878b3216ac1b9468589ee02aa2fdc49d089a19ac8ae4413926649d2195c50d00e507a6a678ae680e7511c03996950a0901ce0f489070d9e0634a2380a72302062c190807308260e8c05584ff0a0a0cac1ac866b00f642e48e491e102be23fcb169359153a05945c9432b88364b8439583b100fe135c602832b0faa1d24ae085fb1286060c24b41e9883606841cd84d71a4a486c3a981e8844f369414983a71af907a62f081ed044e07a2053c0a71531104e34286ff0d0e1434209468793521a1a344c22105751a1e37f868580a22a342f28f868827104c3dd44e180a22a321edc3db000102ae27091410155138605580cb152a1384508894b073e02ac2f28b330a1a3162270cb7709c22b545bc89a92c822d6c5a580ab152a143427d8b7b18a62dba270cb790156179454a850d09c20c645998a9503e20e7c51d44e1819602ae5ba80ab15ed089e2d4822688cb19aca81435986b229a43428a0303fa2c0c517868714d21a1450184f109ee2bf457d886114d211943d680a109c25a64582468794d21194517868715f62be43d680a10bca4504582875b06322bac62188c715fd1a1e53484650f5a02842f286870fce2c1418c839f15d51a1e276857b284a1a168a084fb160a1a1457d44e18d3a1d6c2e3849d2d3e1aa4461894515fe12fc27089fa8d0b119453484fd09ea2be457e93eb160511962868b068797119c257842b08ca0f2a341c751006519f625b846f07e919ee1e484b704f919e66c4825e8cef00f402082ba87ef00c4140825507ed19c620d92210fa919be15d8ddd00a518ce1a087510a622b0a1a4c2e9069218ca307c74d0c1d19b61358340877b0ef418846678716) (ReplayFast.packedGroup 6 0x6fc34f80bf155a07742cb8b9d00021a7c1918aa1064227f205fc001017e06fc350832302d613fc4c9814d021e3db2191c0bf09f60c7e000831ba28226aa0b5c1bf062a0aec25d8001063636ac05482df02d50c6e00086a1017e13e418d8b7f0ca20aea18dc0010d421a7c05f84f9062a15c438c88a517090c5600084bb062a12240df80a905ca053218ac2bb017e42ac27d82bb215642a42e78db9017e07748d6899f0656064217ac2ff06b109962e9877906fd02fe11c80bf026a099411c40bf84be09f418080bf153d0bb628680a285d71b241b3831f14620dc2141c76706fd0a0614186d7049102a6054836d0dae0d820a7c25f029e0a32137c13504cb04bc132426386d6229a11ecb71167908268d587e8829b053410442358f9e0b74104cbe5047105860ca802e81cf09e41dc85170511031e3158052806f1d4401b409b80e612d201bc359018e08e407383030002058401e826f041208040f9809b15ba00dc0ca8235011a00bc15c92e100760a3417686c906d908d6063823900020d64073816104de08240f982010136098c56e409b84de00f41ac85dd0af608d4055809b0cd6017c11e423584de08e40f9800109ee08d43f3913084df14b404f842f09ee4ada11ec06307d6250211ac195007a13dc04692d326260074017420980020d64063823901ce058418187d70412295c11a8a9d047a098e039898d0fd211ccb06423d832a260401e8071017a023401780f1015a4c4c09b881912024f6454d84e3224908d60ca8981007a08d427b808d262600ba11ac35904720c0c05593e90a1a263433584ed2ac60a342a082d706c108260008359018e08e4073816103be3a2c8a08aa10d3a2a5c27b84ed015626348d8866b04b9039e34c80e71489058611c830304120aa414686c902c20bac1b64209847227bc15a832305a20b4c10486c906ce04a419f4209852604a412e40c7800206fc3a8814706b2052406381610526082414641618dae097c1288280818f000411e8359028e1d4c3a0813d0a62011c3178161018e08d211ec3eb0dae0bd211ac359046a0e4c1c88af110fa267a11ac3a10cbe320424c8ebb0156197433583610d9a0a32063c0470f7e215c05d8641018e035c1cd899f0cbe30820b0c001028e05841ce86d70cd602ac0a485810a62097c023839f04a2564c32f828082c31604149839d0e8205841cf804707e20fac780822d056a18041468ebb041309341ec4161829214c20a8c5770afe267a0a7c46f078900c601883f707b103f64cf94570fd1039e1d7894e805b00b41ac40a98d9a1b24146408584ee0edc23783d8805f066c6914007800e27bc0a4800713de00bc00383f5010a0c9c6ca8dd31c820d1cb508a84810b0d4c71e80070f7e38dc70f836906d6374c2948e40805f052c69a4007a9ee0a9c15a8e03047a370c0548e3d02a2215c71b862d083e19fc10483f504720c546fa80fd00b2246c43287f32142021469a814f005e003402580071ba605841a383390862390470f807926be0de411a4085856a0c546fa80fd02a20fd45f680e700822694720833b068e387c6e9838f03660214273423d856a38f41538e0302860c546fa8383047a0f9c69a423d84c60ad40a8885702860b6471f82a71c0638f433f83151bea38dc20f862d070621acb5486e50c9621943f980fd029e015c006823d06620c6c70f4263856a054442b814305b238fc1538e031c7a19fc18a8df51c6e107c316838310d65aa4372864b10ca1fcc16a824f07ce34d40a78057001a08f41bc832e82a30ad40a88df529ee0c520a8c33501fb0ad407e82a71c0638f41fa8405070503f615a8e3d07ea0a9c701838310ca219c43f8263113a2cbc1f4877b0f0a3904b0f80fd1ba6387c2fc8151260617ca131c2a7056a380c71e838310ca1fcc1fa83a3074e0ea47198e1f04de0de416a82d71b8638fc02c864b047903f615382b51c0638f433f8b2b0dde0034198832f07120e8c1fa8e030952098c3bd80fc862b27bc15a83f50d16380c71e82cf1c660e9c2118867113a0c5470f837508260fa4110877b0f0a2cbc2548e4086eb387c1fa833506ea39041a38dd30716519c302934086eb0cd4595838b2abd0c5671e8e0307ea38cc1d3831506ea093c597833b06723904b0f8dd286eb0fd41d483350846219c44e837488474ec49ca8e3f05d6370a209c9ef056a0fd43458e031c7a2cac7208785059e38cc1d383e9113242949d882d31c7d101620283a906a6387a0a7c9ef056a215c71b802f083e08b4302868b1c06082471e867f07ea08e420983a3074e0ea47198e1f05aa0b3c1988dc31bea053c05490a28827215c71b802f07ea50e47208785045a18843028e032aaa219443390a1113a0fa41a3833b1ba6387c9a0838b06f237d402b90b100f210c428994e087cf219485089ef056a1a2c7018e3d00820174a25809b08ce0f9c20289a510ae390471b90f70366374a202c867113a0fd419a837586ea0fa21f3c3f507460ea470f8c171656374cb508e4106a60d1c54243838cfe0fd447c891b074e370c16a8e3286eb1e141b58e40858b11bc055429f88b202aa11cc78f1c39078e2bb80aa839b0b9416c87ca837f028c54f850d06e90516029814501a905e66a983588217133406a40c98a360c8c064829f12750326191851b0e2e0a8c4f18d2a818315f495c40bb8a16))) (q (ReplayFast.packedGroup 6 0x17442e985b3037e09e454d8a97153a4f6435088fd118a12fc668849d0a3a02aa13cc27704fa06fc2e685d10ba609fc1ef81d71a4e2f1c13c80ab2982174c2e683df05f6062c2d9849d24ea231449593ff1c9e2e7a13fc5cd0ba609e44c9427d829600a213cc5cd0ba6092213bc5cd0ba606fc13b8e1513261a841b1427785ea06fa124c051019908ee7088e3905320f4211bc2fd06b106f61a983691c1a1c1c6e7413f8a060b2c166942c81432a84793802380462e3c27a8aa10472008c5c7813f01422e9447b890f2b6a5a145ab8b6725ae1dba011cba10142008a09fc34b01432a842868f268047179455080a1046e08e412481f315c204fc59f802304ee085209fcaa101422e9411b823916ae08ec5b381bd0382479c200895b11a609e44319691172e13dc1ac80ab14f604fa13cc6b319122e14849853916a109de2f281ad04d6072420792e109b1092655080a10bca08ec12483410045092611b82390732218a11dc2370472218c11b823923da23da11bcaa1046e2d5cb208ae1073a10fa11bcba51542028411d8a4709f62e1411b969307fa13f49a680aa846f2a8427d8b85174a028457095bb046d08ee5d28aa1047626a448b423b814206f42c4823789fa02aa114c5d72bde150a0dac4f1015506be1f0802882d72084029414f83160c441de8348827304d40948e5c826304c4787412382423a2a07dc57f0155031e12a83588153051c15d404597be009a015c053057600ac6f485fc80570aec015805301620ed2015c0450152062c00f875100e200a4042858f00560b12022c0fb018e35c411980710052021402982bb016208e47768045036a0e7c28b8a4100ea0d6207dc0a9037e031c6b880710052014c15d80b109f61f044d5835905fe06d41fc81d71535031e054807100520214063874d005502960e48e8a805700a4189805302f24ba407d84f709f20b7401580a481f7014c15d80b101d61f04076813d09fa271c9f9899e818f02ac237874d0b1d02a6038802900a60aec0588779100e02a405580c701cf0214237805b0b1d031e063924b0b2d02a605480e700a60aec05887c101d604f427e871306ee0efc9758aa681cf014c15d80b10ef21c4c2cb40cd83ea000a054c053057602c43bc87130b2e1f04677837707360bc2052c18b0149021621e8299010902963f4801e810b10f41488f3481073cfc56b408195c20f9452b407d92d202aa02cc0a90001015e20d82f8805b0cf431b40298052128c016402980ae1a0c000808300520354066802c80af053c014800100ae035402c802d0a3611bc055816b029e00a428d80590002015c23780d5005a0b1c0d7405787a20a841854029810201640a7802d000200a409c80e7035e021402b807d08de19f44f783f50242050c12e80a5059217ac0f080fb1bde3c2440a8279164a0a2203ec0590102053c09c802d000200a407381af010a0f441dc807d024506be0d783d1076e0ee4091812115e506be05589ef09f206bc25b83de835f0fd451883fa81cf00a401680e7015605ae27e80cc81cf04e40148081005a01640a7808501ce0f440b581238472048c16583ce82d7053c1dc83d100b200b403ec12102860f3c052807d05920f32073c14f027225ec014800100b200b4237867d07ea05ac27d8b7f1bde3c24073416b8472048c165825c827318ec0168469001627bc01480010d0613ec0b58139135505ae3f389aa805300a4341802d000227bc041c4fb063500a60008081005201640b5825106b10206106802d058e27bc167808305a6002411f80f30102093c3118b1d035d05ae124828f07e9020e01682c713de050c0418601048a500431f82d3059e105c000814f0102093c0df81af0d4252142cf8acd15ad020e01682d3058e27bc0a18001041a016411484690096141c0d4808106d60b3c0df824f0d4206bc29181eb02d6188c1228767010505ae120839902d628f20d7c001029e26ac55684fb235602fa02cc0590c8d03360d7823880b300b40a7827d000219ec02c8293058e0b3417581be80b300b41508307058e09dc0a783c9006a18ec4f7846905920b2c090804b055a08dc1738059014a07540f089c50199053e016814f13dd06be1658524821f02c4087414f805a05240a781af0f7e0dec06a802d058e0d643a880c8843f1f9c1bd41af800206fc34f89ab005a06bc05f87bf01aa050c27c860b06562b840f082c90c8906be00084fb1355053e00081bf0f7e06bc2ca814e835f1b24365851b0e8a02ba0a7c35d05420c3205fc7e90065015624c80aa808b08e418082ec805b011411c82a9017e00b4023804512a900b602282390bfa04d402980bf005a0b7c1b68045035e0f1413f80b10bfa000477682dd060a087c02a823b029e163c298955d0be908ee02280bf115600b42fe84250c4e08e432b835900f215649e080ab072a12420b5cac90b2d031e02490ab018d0116022816b09fa13ec11d416b817e026e01b8032808b02fc1408001037e1a840228295017e0a0406c84f909f6133c019816b00a6267c087809a852b03b40588ae500a5011600080bf008e037c02285fd147a187c0d4829506090a0605f8001006e0c5211dc0ab000202fc0df823b268a42ac140814e862b00cc27d91c50b9a26aa11dc001017e163c36a86d7006e081a0b5cae5017d043e11d87790fd102fe19183150002) (q (ReplayFast.packedGroup 6 0x2961f28028813f174c1414081800a0204014409989f202aa04acb53120e29aa041c04f0c8248dc76d826310ad01ce564837e808b09bc12f401f8032122c4818c9680330064021848b088a475c2c1876d008611143018e8f013e051457a80a88033010c3208edb246e098c1c24005800a006400f82bb008a190463e4045800a007c15d80190cee01140398aad06fe18fc23440738032001400f82bb18fa001400f84bb008a0aec31f837f0ef2020c00c8073047202641ac933b05fa069404a80c3037a385204cc005003e006447682ba812b07bc14382a31fd5007e00c80050cee01cc2a3801f0fce01142698005003201cc09f837f08fa043c04a839d0b4606546614095803e1f9c039842e803f0064002837b008a0dcc3b5876d2d1619ba00cc01f0fce025400c8005008a0dcc02980b10ef1007e00c80050316007c04c876d003201cc00280450c4e014c21280d90d1e02942d840d9812a0064002805301620264022847d0eda01cc06c80531d1605e40e4840f05ba07aa06cc053096a318c20880a504cd026600c8005005200ac1e94095800a0aec00cc0190fce026404a820d00e6001402281dd01b20dfc217876b155a20940ca85810c8242a423d8c35174d03660398e8a8133450406c8045012a001425d8099016a1de41bf801900e612d43898db92b49036602284d2813302540398239000a2f9204ac095000a00a40e88073047204d404a8005005207440238073047204a44aa812a803301cc00c8705003245040398239000a01140c581dd12160f5c05a87788033001404c813d0031026602386310bd902560398704810b02140144073800a0254039809900a6011c70381470052037c1e9836901b1037e00280530c5e01143b6847d046617da06cc005012a02640a380d90cc600a407380df00a6011c0398e251c0e1844317804507a63204722879529d248dc0df80ed25d200bc55340ed834e02aa073c7e701bd036602980d90051037e04c8005027a161204cc04501da0252039c4f9000a026401584fb00e62a9a06ccae519d9026604a8147012a00a400280df01b202641328d290bfa13e426680e70155026604a8005008a014c1b7847d07a6051c0144095a2820014022809503ba0dfa04ac095000a062c04c84bb028201142d787670ef21e54b438191021a23840a6854d26d609ec99c85e71f81025600284bb0282130c022899f1e120dfc3bc800b0036185458d809506b202cc05581518cd60fb20a0c005057504f68a0818a81931334224400581920504002814922821412064c13d028202ac0648b0f005207644c4413d8192198c09e9633002217ba0a0c9ef02820524064814b005203540a180450f7e4ba4727813f0a4611f40f383d30736188a0a0c0c902920354106814080e701cc0c84141808a0eea064c0c902820524382414181920b2c164800522821efc022813f06fe148c23e8aad03d637f427f839f072d04fe3898d9481930b1c09f89ef02960d6402d80c8827f0114076c0b10ef20502002c4a313de0d640df800509e602ac335813c800b001400580450ef203b4784837e81db001400589ef09e603b40df813f06b103b63bc804501da0dfa09fc1db0155001609f800513de02ac0df83590cd6052409ec0d5161e04f44c48028827f13cc4f74005827e177c10882cd05920b2c2ae81510b4a16ac256800503720114722820506fd08ce1af8d28840b02ac0df80ed06b22cac0edc66b0a3507660d381be837313cc2788e8a8353097409283f4834f19ac1ac4151827e17bc10882cb059a0b242ae81510c160a740d384f503c2000a0d3c13f228250b20a8c2cd059613a422c845f0a9204fc02290ab23f209ec0a884f513dd0546587802901560bec022818b037e0d64234866b0c7e001c23e82a3064a2aac9fc414186e61d241bf413f89de27ba09ecae51b561c4c14540ed808a1de43a2837281d708341088010810708ec0418205078902ce2c382051a060fd2042c1a705620b0a041c23b040a0a8c7ee40458b9a174c2ce8599010a02f402282bb01aa04fc0a581430052076416489c9053a07ac3f8404580b601144f78143037e01144f78b0f00521734041835307a620c44d4889e810716742e985d10b9a02140228b0f00520a8c2d98205246e0d646f7818b0c260c949fc80ab25d2079c4cf8151037501162e885d3010a081405e85cd031616743bd809901da1e6433b8b1b018606fc0a080bd097648dc106858701d60a6c059808316fe0114b0693390bcd03ae91b80eb000103b604280bd0b9a062c04c87990ba2174c91b877b00520a5c15180eb9fd603ac1348fbf067607641b48a8481d70a5c1518feb1fba3a8c0ed83472c922a141a98fbe810b09dc04285d301d617342e8859d0bde051c09e960d1dce1b3c01485cd0ba609fc3cc80ed268a07440d481b881db00a42fe8233005606a403f83450b6902162e982770b9a062c04285ef04f902162e9827701d6051c13b80ed0156174c2e685d10bde021402983df037e0d64572907e810b17bc014924d01564d142fe808508de1d442c740ed8ba609dc2e685d104f20a0414882950162267c3e080ed138e01243a892e8852b014c91b8151133e37bc572947485231934075428184ee09e42e985cd04ff062c13ec27d268a161213ec18b003d09e62e985ee84ef09dc4f785cd0316) (ReplayFast.packedGroup 6 0x1cac4a181052a3605d41ce80892372104456e849f00ca257c0cb802904d60bbc0f982b081132d4c59d84d70142250c082951b07c6171c4e5818b004641940e0875f062e57048d583fd08360eb456e888f03e62514a5c82b1011104162e389cb03161bdc826870b1826008c5a391ab03822f345a9409b967602841f191a1000102461cf808b15ba06fc2ba850b1396062c59d851f035a0a6c1ea80a1004617443b6839d0b0607cc15880910e224d74b1b91770b76013400f8083020a035c3a884e306b230445dd819681173e1c095408180a202042ba9200810301440fa8201019a2b6c2e78081000a460c07082b112f20aea040c0810046014406685cf03ea266c10080a107ba059404d8089889e062c070810501120424271919f0e92022a084c0e104da12ea082cb170212053408280248103142c02880cd0b9e113c0fa899b040201fc050816502c6104423181a501022c5c0708109004906962e7850b0822118c3b98c630bc2113c0448b31093e138c8d381930a561cac9fa816e82cb062c17d82b106b206fc1a68029060e0afa0b1c5cf01220d3404dc9b701360aea048c07f089e062c13580e10fd213240bd808b89560ba40ea821c80ff001407082b1053100be320827c803307fc0fe81f115ba043400c80a1005e0294158807f120e272c0d282b3029a008c06e80e128ae0d3c2388c53037d01fe0f88add034a0a92017c01903e22b740d2802f01162d4c20a913329064b842d4809100fd022e01781a501160246020803d01a6052c2af408b8032028401785c703e22b744e581a503160acca2b802308e2479c4ab8947297206fa03fc72f034210542f189cb073631ac2a28c050ea6257a017c1f115ba07f408683590032272c0d289a707e606fc017803f01fa00ca017c1f115ba04344d380232802241c00c80a11396062c017834f18a621045cf8945288e0bc4a2b88cd17161ab49238090805f006405081f115ba04344d380230ebe5004483818d07e60ac403889cb0316038404c82ad0cd62e2c29391c90b1215540b18b9f091e01fc1109456803307c456e81a503160a1c01180d3021a5004483835508e2479c4ac882902ca0d441ac8071031a04340cd80051396069422a81ab0122022c2b380f3005e00945c981e504da035ca8a801926b90d460f88add050e008c1aa80690e260694069810d06a200144e5814d01ba035c2918fc486ab07c48c08adc82cb057c0b2917717250d4600281fd05610d3600283e501410c4651f81f115b207f42868b91037e04341889141134e2d3c5c7802318a6039c5be43498a1a179419a83e301450cfe5a086b3166d0cf6032811e865f05b40df432b87ca2a72192c32503dd0c9e0589386864b563c64080410e860e7c04ec95f01390c8e0ab81b306aa31fa190c35307164f2418cc6050c02199a127c24f0045069e12f85608047069c0114311821a5002178c10d05e2106c8d741a7834e07f454641a786322d8c0d3850d16d1069e0df8a3906322d8c0d38b6101be2a320d3c31916c6069c5af84ed16ba0c8c19080a10fb21d6c4638a8c80c3018409041a79472069c3938310834f1acc0118323064202843ec875b2bb258644ad812d125e069c370432386322d8c19080a100460c8c5af93ef0d0a2d72191c319036a2d8a190c31922822d8a134c26926b90c6618c8a8c863704340a6431980a20d42011c02316c60c642708ad28633008c9cb4315850200a2189c19505e1008e1ac80ed01ce2d7418582a9037e2d7c286914100462da2188c39d16910c36081802e861719ac0df43078b7226d2182c63d04f90426158810902990bf61cf834085eb03ec15f81ba85e3106c08681ec85d715b407642e7823a2c4204bc95f012d0486090864e82e304840b8427f824209fa072c12101c9025e0908096858b0484281411f8242047a161c121088108e609089ee8133026411c426584ca08e2048c0910471022e0458238857f0d9411c40e181c208e2158d4f704710ab62778238855313d411c4143828608e20a4c1490471052e0a58238828f051c11c4111822208e2086c10d0471041e08382388213042411c4103820608e206bc0d70471037606e82388113022411c4105820a08e2151c77b17550a3e28983ca846b0a3cb0841d1858e08d2093c1d1005103ae0758126835b00140d642a18fb2137a14ec6ed0d7d0a6e3bd8318853300146fc40c9809203220c0c181055d0a56006834c835f00140d74291800a0f82145c0050de50a1e0028d7a850700146d94281800a0c4a13fc4670a0909f6233844684f7119c22140ab887602aa13cc4eb015509de24480aa84df122c0554269886a02aa133c4370155099627980aa81230244055425f890602aa129c47b015508ee21c80aa846719cc05542238cea02aa102c481015507be24a80aa83cf121c05541dd892602aa045c08b0155023604680aa8127024c05541db88ba02aa0e9c45b015506f62be80aa81f31f6407c41b981d632320c8c62f0445051622f86c2828309ac12940238486137c011413f91de294c12b8abe827b07f451f41358a9e51da051c51f014501a6028807f07aa01a2095c39f096503b607680aa821f1a7424e85c50eb62d44b4f81d32d1103b627e823881cf13ec11c40df8bca1434aed8c430a3e02841f1811481b30f8c13040c3a2820282054c12f057d)))) (q (q (ReplayFast.packedGroup 6 0x47b406c4089800600fc0df805b0bca0224073805101ee47b404580a101b307cc151408b8006022c01f408980061434001803f01120316050808b8fce0a0a044c05b0006179405183e3037e03dc51a80c5000600fc0df805b0112179405183e3167228d407b877b1432037404584ed0bb607242078311067e1dd420580f12462236449494f10f0a08f436f4089800600fc0df805b0bca0224050808d0a1a037c14d8a3503fa022a03fc07f01890336208853a8113576c001403f800600fcaed803f0142022406681bf011a016c00185e50a1a037c188829b0d522d02066c05b01b22cd2044c0ef000600fc2e4856f01ba016c1d880d9022a03341a0826b01f2041400d81cb0112042421993d71ae20d6c0ab938702820ffc08885ab0289042600187151941022601f80030ade172407c80dd01aa02240294105800600fc2e4856f00b64c240bf82c127ad03e6987930101a903660018349014103160f882a2807f036402d81bf007e1dec0468b35018a014459c85091682043c59b805b16821d6c59c88c701df06d400140c580b61dec06240d9807e1dec046805b01b2000a074c7e723890376002834d019b016c062c003011a0982010c093004102a615582b500210236065800280b7016c04680a9188d02360f9808c815307f404640a5804609ac029409b81ba1a2204ad23704f6037415d40918c0218140c8408d811a00fe01f80a0811b000c073808d055203b40488b7d056201443bd834b00b62b5c001809b16fe02545ff409b970e113402d8ad70a121594932839b169902463bd8003037e0aa40768091013614341a580a521122e42052c003037e03b41548091013614349f590bb0e49026e0df8003171214349f58b988123000c073808d01da0aa415881bf0d3a016c98d87d706b20c2c04a809105d607c403d8ad923a24fac2fd88b715c61ab44a38abb1082008a04ac5c90ade36ec0bd82630e3e0aec9808432812306fc0018a3f27d61434524405b8006016c0df809101ce03b415482b10c5e0254a2b80f7021a269c011839b01362d345be8b870eca16243db409b80b6000c08689a7004606fc061869d07ba000204ac2b101ba19dc18d4091811602361a6831f0005022e073800280b7016c1cf81fd147a0e6c51b81bf00a207f40018a492282028462993ef00465a0451f408780460a1c050407f881e14ea032c7e70c61016e001914100060e7c276813d037e014407b839b073e000c34280a10b8e15e402d968f2bfa057c0fe8975146e292407987270eb60ff4207906d220a4c3426a81c11a3d016e0df839f073607f407b8a41146e2924393875b01f24414b1c802280a31434001403fa282000a017c03b032a27dc079802508420b3c04681db00dd00860468024803f09ac0114019a266008a001c019073a025402d8003003e0284032818b08c205a41f184bd0e920ba2001c021003e016c017800303ea07cc04c809a805f007c050805b08c20f8c03287010762057c1bc801903163e1c4ef802320ca515c18984b9062e00fc054400380422b740018201013100860328565003e028400c818b004203c4017811100a22e2c1cf8d5711aa1e4446c858d119a47ba028c01f0142006403285c10316436c47e907711aa021a017c0650aca007c0508019031608040f98add1f0e008c94180868043006401081bf00a22b740f9802f07be01fc1568b8a80ff014456e81f300ca159400f80a1031601fc17d82b1014a1a7c1ac807103ed01fe0288add03e600bc1ef801f014201fc05280e1029901fe22680650aca007c050807106b219ac23b88b720ee235402d846080d30ca4011405b873e0062028c01f01420064032805103ea016c5718309010d016e10081f5005e0f7c0df8019003e02840b2805100ca17040c590db11f623f447f88cd128e478402d951d01c2053403882ad06b2477456c405b8b1a1d7c011841123e229bca878ad8805f12bc12484af003e00641cf809a804306547c381ed0046106c034401f80320084017801f01162b7200fc05b005e01fc5c08021173e00640c581f3037e007c1ce809116a60444add8b8a803f016c017807f170206fc032818b00e2007c1ac866b10be44ec37b815f03ae0754147803701d1024602d802f00fe2e0400281f30562077c032842b00422e7c00c85c103160e740a68b53027602f4393946d13a6021e1cf846080b700bc03f8b8100422e7c002801900ca144c0c580fb010e2b740f982b1057e0e740df8b5302761c9c1328b8b117e48a4011844b04d603bc91b805b00a9021e00c8021011501a61cf806880ff00bc03f809903e62b747c38023003200bc4e58021000a06544fb806901224254b0689f9022e0b8428c80251c46004203fc021005e2e7c00c807f03e62b747c380230eca01a45cf818b037e0244b06948301e204745a9808717150246389852280ff00840178b9f000a01942e085130a120ac403f80e100460aec0df81c10eca1fdc00280e10ba6062c26882ad093603145c5402f8042001403285c10a2614240c585d500a207d410080cd15c60ac42e9807f01c2008c0e182bb0eca026486d88fb11d2126c2688a5b005d008692087e10d7a1b0401084da81134e1c15840818b3216ac1bf401980320572032c01902ba02045c980912ad602441cf84d7167617840df85750a1602841f1809b089e) (q (ReplayFast.packedGroup 6 0xac40b8827f023250da00dc04d0106013c081810900360764028401b8316053c590848c80170134041818b009e002c00d81bf016a035c15d80d5028602e413880b706b219ac028803301ee18e4883827d0e9a546a07bce431cee3b3c8288f3d068603da028c1030212014431c91070e8a546c13e41039902040c1bb839b2a0e0f0c19985b10c0a132c21940518e92014205ac083009e05c426680d5016a022600e800b00260504069404d809a013c04484cd04da03520a0c161024504ae0fc80c481130134041804f02e2035c044404d809a020c027812b027205c426680d504220b241658af1024504e60278537013904ae0268083009e04ac26681490766051c13d84330c5e014c0bc850b0a42180416f82db065e04e411f835917761f7209cc02509c614fa095c04f011103e607c80c481074504041410180ca0042041c083037d027615d805300920c9a041c42901060bec04e810101ce13b41ac866b00f2056c8f0892d0dc2143408241038e320c12080c0830562027404182fb014210a41ac866b00f2056c8f0892d0dc602ee34e80dc813b143412140838142013c29b82bb00a60124058827b270e0aa428680cd01ba1aa40754081827225aa027c857073e020491b8641009e020c1068719014202ec06780e90ad6267c04e839b120e0d4c131859b0b3a49440818101019a1c9c0c44103a2a219c204ec99f01a60e6c04e40c18bf2008a04ec40f013902ee04092370b92098a04ec2b1236a0434970819f0d2502060278641013a02040a0409d873e267c04e82a702ba0384027820d01762f7c0e381032a2902ee0ae812b041a013c0b18c81009e190405d820d28ce388c060962d004a158413e81da8257013c2a58641025602620b1c0130619041eb0f835f224d02761cf899f02ba0384640804f0c8202ec10680c102c602740818bdf020d02760a6809d0131041e05d8c8101c2013c32080c1020e08341868e4c820f257c083814c8277267c29f813b15e1058e07084dd186905761cf80d282b711d429a847882b33f840a8c28d0f0a3f920a0c12b0d0904f616a84ba825704ac13e413b820e0c72095d58128ce458208bc6791b0d04560f080c48007000c11a410f80060e02084c0031509041600185408203000c9c140f98006484207bc0030a7903be001898081d7000c54c40e980062a7206fc003151103760018a9681b3000c54d40cf8006289a066c003154503160018a56815309d401140a38146093a053c7e9037a1ef2051c0a31291027e109821108da008c1d5809f01470e9c1d28f96813f084c108846d004625241d5408183c615bc13e407f81420a440c34073836608aa02dc005015100fe3a4808080230014008805b007e0abc062403f80e600fc02d87110e1e060c3a485f101d6169c2d0872d00fe59a40e9914104fd01fe22f966880e700fc02d80050132038406780a6807f016c01f914100062a140c587490919016e008805b0516060442b859e80b7000c01f837b150a01fc04c8359037e0c0c04f805b0cc609a40de85970b42169c1d885d3000a125c15d85370306038c3218185073a01cc8758c10813f000c03f837b04d206f45428597002200fc00282ab054e167c24b826704a61d04051407f86b2087c1bd8011007e00140a881bf00fe03842cf885701130ac415d407f80060d6454280790606016c15384970c5206cc161405b8ea20332008c0030ba6004403f808114b6165c3b5828b0046027c02d803f000a563442b8ddb01c20ad4542835901b213b404440d982a2033418183ec819b0a347f2833b1f79031642b80a78e92186a046c68501a5016e008803f0ba60234145850f0b5a016a051c185174d02360118279013200fc03f809f0b2e02043b580898006174c0088a5b037e00141ac822d10ae0c0c3008ddb0d8e0ad42a084b11f1d01fe3a480110ba60dec343805b94b650e201fc05b01120a0c59081590be21dac2e9855300fe0ec401f872f09b6074c5d3403f80fe026401f80fb01a5022e39c856080ff01fc02d803f000a0ec404585a70eda1dac3b3829d2b122c840ac808d0c36038413f873715710236045876d00b62c84006863d0e2209f2045c5f101131d2402d407f80b600fc00287470e221c3c2c082831642003413e81010c35016e1bd8753076206dc145832d007e016c053809880b7174c30c915f076206dc145833102b2003419682190a4600fc002805b037209f42cf827f01c1016e006801506f61d440018a85000a016c32083590b3e0384090807902a20a4c6d883471a95016e0018a8503b2014201fc03f043d014620382891d9a0d0c79d403f8d0a17742e983b1007e1f5c14185f10aa615e4aed870f04322c84564872f001a056432985612d6209f432d801100a2186a01fd5db0d0a00fc31e827d001a1f9c1418b20807f00fc3f3925d0c3500fe2ee85d3000a004401f84a70ed609cc30b403f8d0a00fc0734051837e17742e98005098e0aac1c6816d07821e540ad8b20807f001400885d307621f9c55c82830aa6186c59080e305560d6400a824102421302001c05100fe008c001803f00b6179405183d5011228d40fe80e6811301fc02d80030bca00fc05183410b9603a203fc003007e0314044800301ba016c2f2877b011a022c028829b00fe28d2045c08901ba0334001803f01ce1dec046805b0bca) (ReplayFast.packedGroup 6 0x6fc335807909da177400484570c0a180404a825d1a7e39dc73781211b7e17a41d2801500920ccc73040038026002400d84030c1200a4257863b044a0d6401d82a72a2a3f140918685037e19ac00381251ce239cc0018e568077004c00d89ed002202841ac863f0c7600242018029006a1a140df866b0606056201ac0d32c1a048a017d4510435000e01a80028037004c00480b9010a004c00480950052010400d82d505b200bc09180d3015a42542d78208805f010400d82d5010a004c004809500521fa404f802f04fe048c06980bb022600ec0798195008d00be00d8085008a00a200dc01306b206fc0428009012a00a402187e9005e09e425281450cd6034400d402f80820214021802904fe048c4d3819b01a603bc0448195005e011e07d8021037602fc0bb8340808702140148043083601aa021c085024600a2020c0850026002404a8029008601040a6808f03de035c04c4041810a00a40208045823a048a020c045008602140098009012a00a425781230082014c04c827f05ba011c0f784c125ba04c2022c01309ba130c04280290246034c020841b212a07342d785be808702140148123098602140098009012a00a4020804300a602c413f804528ae2f0c04940b1a88e0474049c7e9011d011604980d28083021401480b1037e0d640698303045a5a140208341008902c6042815d005102b664a841b013d026605c87e8812b1f5c30d8082810b00a4342808509da172c0df83590cd601e4286857923aa02543a889771a6902563a881bf06b219ac03c8d8505b204146d740858052177434285cb0026002426885a5013202b43a8857b094e496c2018aad09da1f9c04284c30cee30d44af8120810b06fc1ac866b13f202140d4809508d6418204acc3512be0484020809501a902b6b3e80998d0a0b0c014408f811e39740928e1a811f04cc0968dc6810b047c19e80171869011e7ef81331c75004e00280a10052004c05d8023005702dc0df4013816a004c15d802b163602cc0ec86848057004c05a8005014200a404281bf06020262009c0b50052004c0588de901ca06bc023802a802702d40148053008e004c0728127015a023c09486488107032c0c54013805202d433b80e50026020c090868480f7154403d40d784fe0326a23812281773e1c09140b78d3e0f6a05ac2390051026634f812f1c29023e11b8028810700a40728dff011101ee2ab93ce805300a400280ba805306fc04c80e700520bec0a580b5056100a604c81bf06b219ac05080e703160ab401480e101d603a4041935900e201ec47d814d019e20ec46680f1021a566c18780c5019a1ab41ce8abb01be561c0114083831603ac07481e926b100a604c81bf06b219ac04182ad01ce00a40a380b28087010c0bc4083816e038415882bb0192028404183c70131020e05b80e1056213742618009055a02640738aad057612ec31d826d04d6020c3a887cc810718ec3bd82b10cc6062c3f480d7011e0fcc1a087850f0e320404d80eb020a41740688c35252a34843a586570caa03c43298c210105035e0c580d6811f1dec0df818b07e64d64082808e81af04141ab40c9816e02ee00480e10173167c3898010816f198c07382ad013202dc58d8029805200140df818b01420c5434f832b26b2240449786dd0d5a3ba408240b7816e0aec0158147035d02de0df809901ce0bec0a580b5805200140c580a106b20c1c195404f8f7e013a01cc039041502ae02e8120812b0e7c336408385ee0bcc136826b033a1072037c2d705c6014a005c2d308110026004850d06b245040058009037e03b418181b50d0a0284028c0dd01d64b04066404d820a358a024c1a32ced00fe15d82c701a900261ac804d001609dc137804f0092354c004818b027e2ecc12981e700a201b401f82c902160b143a081350ac20654069406d85ae01aeab180d280a30b2c08e810b058900fe005827704de013c0248009031604fc12982f916320844136803f058a099c0128bdf00dd00fe2749447007e1fa2024c0090016083c02482d105a60b3c026825303d603cc2d6826709d20b12026c1230011012609c8008804f048c077802e8013002c13b826f009e002415881788013002c00480ab04760124107835904ee094c13781e7009e0ac40b58043004e4c5406b915f0b3a3b6c7e2899f00a60e7c3f2826b0c65009e285820f17761ae40a9816b0086035c012806b1f7500261ac800b037e026413b825304de079c0278009256218042ac82b11776014c16f838d12820cba004c00b04de013c1588043262a03240288601048a083c004806b05ea009a024c00b013209bc027863d009a1124158804880a30e4c1c882f50a290136005809920f609dc137804f22ee02841ac81bf03161d2405d95b280930124021c1d10f95009e02982db0275006e73b81251c85002e005804f0036009c02980d5029213349c340278036013c02480d4803709ac00d8083052a2a0414a800d0106013c29b82bb027209ec0a38b17133d006e00d8043009a020c01382b102e209fc16582cd2472472c069402780860124041804f0a6e05340b88111274d006e108800b009a020c0278025003614dc04e82bb012a10cc8839315028e15cc31e817922be01b416f859909d24e9a00dc083004e006c26281710561009e041800b042200940e78bdf004e))) (q (ReplayFast.packedGroup 6 0x1982006c00b06d61d243a6839f18ba00341ac8d1118ba09541258cb318f64a1401f400d9a222f4412b8358801700e4005800d01061d343a480a10212007411780770a020d6200ec109014200e4005800d01061d343a4801d00c200b40398343067200540148027247a4042030c1af00c2028200ec039001600343a6801c80c30ac416c8015004e18d200ec1af056200249eb801c80533cf47a280291e8500e601c874901060034005806f2d161cf43a78109091a435c030835901420bec00a80e90b86009c0328d1d034d00e63a4808300165a2c3a680a102120d642469539063200e403bc015004e3d0c1a18ed280df5a2c62e82bd185a0d0c084400b8e9201dc3a4800d2c3e020c3a6807b06b20b34037800b007204fc19180a280f71d243a6802d2c3e020c0508359002a009c7a195b3066e0c8c808400d81061d343a4800d014201447f68f43018e4142006c0830e9a1d24b4580a100a23fb46db800d20a101460138014803b0204028400f803a003c108807b01a9014603f8009053e01f2001c1bf00060142042c00301390206001817080ff000c162407b80064e1a03cc07f037d00b601681be80e7085c0df406d854206fa035ca73037d019e1f781be80cb4fe40df4063ad3e06fa030c00308fd01762c481be80b725840df405793c206fa026d2c7037d00de18181be80670bfc0df40298d9206fa013c69d037d00963b2875b010d005e1ce80ce802b000c06e4013825603a2006c25906b1001e7f882070f0a3fb2001c359000e01ac001801306b2133c05e80e301b6018c01482fb00b60aac15a8083004e1774276868505da15ec8e28015006e005c006820f004a14440c996552ae9005e001801301c600a4013868500c6133c03582fb00b60aac15a808309da0bb400a8121238a0d6416882d90ea214340264015a38a0d643358079014202f400a8017006603c415c8067026e00dc40d89350dc61e143a88749033100ce8e283590cd601e405080bd006600dc006823104b6217449686e30f0a1d440324033a38a0d6405e8061006e00363358079001a00ec6dd80eb01b211342b28465117a478440d892d026e1b8407a86ad020a015c062400d8cd600cc07580c5089a433407a80cd0ff60034303402780e6000c00980e30052009c090805d04fe046c0368122804f000c009806b01c6009c01440738006004c02d808300d6038c014802701420d640df827f00e603243f4406b805202340018359000e016c0508083037e00a4161835900f219ac035807380f2183ca96406b8ea20a4c6d6878500cb1d246d8406380260022011c0bb0045017e4b3802280b30e8c18a40538746114a024c2b30045011e2ed8022808b0e8c1404043ad02008a020d2fb004500ee1d18340806b4a9c0114033a3da008a018d68500450086a99802280370e8cacf4011881a008a006c4110045001e003801b002200a4006815c8037001c01481bf0606004c050800d01a6062c00484af0b02006c01087492a5a18747f3839d1fbe0154ac2865f1ead008600d80290026000c00680d30b0206fc18180a10c5e038c26780db0012045c019839f00f21fa426b80550bc22ee42a781db279e00940aa81ba803700a40098003001a034c2c081bf060602840c5862f01c6133c06d802100f209e41118205046600c401987e915522ee4020801a8067062c0198fed0f0a3fc2018c18b0e8a1cec65a8cb318420cf404040219b161d1408b400d80521a140df80790cd60c0c6c281010142045c3a2861c800f001c050801100ca001c050802901a60e7c0084007800618bc00980db001200a4257877b0106001c029826b001a1a140f781dd04be06fc0698303004214440c980351fce081c7ef8f0f0cd2085493b400d8026001c029826b02d6000c3bd808301c600a416180610242017c031800d0b0206fc18180310bba13b428691c100761d1439f856100831284655403b820a3fba018c01304d6020c014827f02361b1417187e91fb60e74229400d8ef60bf401840078ef6001c00980030106038c01482af001a0b0c030812105e6017c03186b7037e0c0c3358ca71fc23f9c65481510b02022a006c01300060abc3bd80830c5e038c06d80290d0a077412f81bf01a60c0c01085110326003401ac7e9003717844f3400d832614441038fed196a1e142b08ff124ba2cac397872b020e05cc20e80a2800f000c317801301c6131c26780db00520ae49c68827296e01740c981210d761a1413c81dd04be06fc08f8561038a01ec053865902d9000e00180130012006c2018aad037e001c0068029006a0b2c13580910576004431d834100b100d625d80d505aa18ec1128359056e01e433580230156089a003c003000e003617282d90975001e0098009000e1a1404c8003155a46ac170813c800f004c004861b014206fc001801b0c06180404a8359000e18ec4f6863f021200bc33582790ab606f43ab80550e5601cc3638217005a0d1c82b400785760b2c06a4003802600242018029006a0d642e580130006035415d800908060b240f580070af21d448ea40078026006c00180d5057600a4135802305921a140df866b00f213b400484570c0a180404a803b04ba34fc73b8e6f000e0b0c6df85e9074a003407c8e6127ca0cca01dc125022a38ca003c0130036000c06a82bb005209ac01182c90d0a) (q (ReplayFast.packedGroup 5 0x2402a400d802a1bdc388859301b1002e000914100260054003818b01d215ac98b88fb228e0094005806301d5002e0c595b50086479c48340078186000e3bd800180160284041800d0006042400a8027000200743a8800c800700343a8808301420054013800706b2003c1cf80cf0562080c03a80e91b6e0b0c0014007801a020c050800b0ea20044003401d803a416a008c751084e0054013800120b60044084801d868a0d1c7a180ff1da500463a88d1b0eaa1d0c1cd83591e223dfc123824d1e860c946db400f801a020c050800b06b200cc0078751000d003e006807901420054015866304721d441cf8035019a01b407582a900910036007800d01420d640278011003a00ac010830b01d90086142851b01520ed200ec00900190046027808504720022007c0a1001a002403c802b073e0122006c359001a028400a80270002170c0778083001600a400783691a1a0e7c06c80cf005a159c00180e927b2080c47e8265118a03ac24e805b097e0334395875700220bec14b809b01f9004601383f900ce0ac4356802b0041000e28680ed036a00dc001400f821200340508015004e0004005800f209e0cec1a390091d92055c025946702fe18141ce9454801f002c0508083005200540138001007601e4084800d0022036441194670c0a007c00740118616042400a80270a261c0482d8741002236d412c82511fd63df41538321059e093a008cd191a2e042499e8ed102ce06c40d3400d81420054013800100160d640088513001a04243808f41209e095c1a18db5267a3b42006c0150142009c1ac8011005a0e7c067801d006e0032016c30b1eed00a60de8753061600ba00ec39b01be0e7c067808301420074074850d019a1d6c15480eb00ba03b200ec01106b2002c32180a1002a009c00080830bca4f6447e88c5003a03ac01487e92b66483413240298142020c1cf80cf0736037c008801527b223ec8a380270002002c32188fd118a007407580290e560102014c1f923ce0314a2380cc803b005405085c3004e03bc24e805b097e033405e806905760114158401186b2028400a802701de020c00580d91ae2208c074815f002205ec1cd817d019e037c0c6837d00e203f4ad9401181b2002c0508015004e00046b8857322ae166c03c803b0022011c091401185620292006c203001a03a2007c335001600ec06c85731046455c00880c107125152006c50d0051002e041800b06d61d243a6800d01420d6402895b2801b0034005836b0e921d3439e839f19021d3c007803d012e051a007c2bb02960e7c161800f003900a60da8002803b02bc15d80d5007e0b344108ac504be) (ReplayFast.packedGroup 4 0x1018a001c0014001802a001c0008005019a006420c9643034207b400486ad01e24b4427280ea8007077c44f80018002000c00291810199002600a80e90316001406688cf119a251c47d93d9262e03642b5956b019e02841cf803b0099000e003800301be0024075829f002a03a42db818b21b623fc8f0844b000a03341ac830b107e0364ab5800080130054074818b089603140c78005019a0004ab5924101b21ab4284856326a608a2001c007000a0334004800300be0282004c00901d2062c00280cd00021f84006837a8013031407481f9019e16040918005019a03bc15f8059001e088c0008581073e4904574801b2b810016002800701d200240758011001603140fd826480170054002800701d200240758011053e177c2db818b000203bc00580cf0f5a065400980df00a61c9c976856301b21744388935d02de08ec2dd40138016033c0ca8005000e03a400480eb00220a7c07d85df05ce16a4b3b4011802a0014003818b01d216dc86d88fb228e479c00880de801300542db849d00ad001600a8003002600c43d680c50142001400f800901b216f4003818b01d2008c9ec806b0ac60ac447d80eb073a222408880df021e1c9c0c791490d5a0bcc11883868013000c050800500124d72009c00b019d00460058016801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39539 : (runProg 6 (evenMask 217) (s39539,get4 s39539 0) p39539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h87 h92 h96 h104 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z7711,(R u1 Z3 1)⟩,⟨(R u16 Z792 16),(R (R Z4774 u32 32) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1585,Z6133,Z1585,Z1585⟩,⟨(R u113 Z2506 113),Z6964,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z164,Z3560,Z164,Z164⟩,⟨Z1098,(R (R Z5098 u78 78) u120 120),Z1098,Z1098⟩,⟨(R u104 Z1869 104),Z6404,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨(R u49 Z2692 49),Z7190,(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z325 u23 23),Z3761,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1217,(R (R (R Z5377 u32 32) u84 84) u96 96),Z1217,Z1217⟩,⟨(R (R u104 Z2098 104) u120 120),(R Z6638 u118 118),(R (R u104 Z2098 104) u120 120),(R (R u104 Z2098 104) u120 120)⟩,⟨Z2965,Z7423,Z2965,Z2965⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4150 u32 32) u78 78) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1377,(R (R Z5763 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6820,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3171,Z7566,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3417,Z7779,(R u65 Z31 65)⟩,⟨Z926,Z4888,Z926,Z926⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6204,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2522,(R Z6988 u118 118),Z2522,Z2522⟩⟩,⟨⟨(R Z193 u84 84),Z3604,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1114,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨(R u45 Z1905 45),Z6462,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2750,Z7229,Z2750,Z2750⟩⟩,⟨⟨Z353,Z3817,Z353,Z353⟩,⟨Z1275,(R (R (R Z5469 u32 32) u96 96) u120 120),Z1275,Z1275⟩,⟨Z2196,Z6706,Z2196,Z2196⟩,⟨Z2997,Z7456,Z2997,Z2997⟩⟩,⟨⟨(R u107 Z557 107),Z4236,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R (R Z5784 u32 32) u96 96) u120 120),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u109 Z2320 109),Z6854,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u118 118),Z7604,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7817,(R u65 Z64 65)⟩,⟨(R u87 Z980 87),(R (R Z5015 u32 32) u96 96),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1778,Z6314,Z1778,Z1778⟩,⟨(R u113 Z2558 113),Z7029,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3668,Z262,Z262⟩,⟨(R Z1145 u118 118),(R (R Z5189 u78 78) u120 120),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1968,Z6506,Z1968,Z1968⟩,⟨(R u87 Z2831 87),Z7271,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u104 Z386 104),Z3866,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1317,(R (R Z5616 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u43 Z2224 43),Z6747,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7484 u118 118),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4560 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1509,Z5998,Z1509,Z1509⟩,⟨(R u45 Z2336 45),Z6892,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3241,Z7640,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1063 u23 23),(R (R Z5069 u78 78) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1828 107),Z6348,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,Z7123,Z2626,Z2626⟩⟩,⟨⟨Z289,Z3713,Z289,Z289⟩,⟨(R u87 Z1188 87),(R (R Z5275 u32 32) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u104 Z2028 104),Z6590,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨(R Z2865 u40 40),Z7403,(R Z2865 u40 40),(R Z2865 u40 40)⟩⟩,⟨⟨Z469,Z3976,Z469,Z469⟩,⟨Z1343,(R (R Z5711 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u107 Z2241 107),(R Z6789 u118 118),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3117 45),Z7521,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u16 Z732 16),Z4644,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1537,Z6058,Z1537,Z1537⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6937,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 Z3291 124),(R Z7678 u118 118),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R Z7723 u118 118),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4828 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1609 87),Z6150,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2510 113),Z6969,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z172,Z3572,Z172,Z172⟩,⟨Z1102,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1102,Z1102⟩,⟨(R u104 Z1875 104),Z6420,(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u113 Z2719 113),(R Z7198 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3769,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1224 u23 23),(R Z5384 u84 84),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6674 u118 118),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2973 124),Z7429,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4160 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1387 92),(R (R Z5768 u32 32) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2306 45),Z6827,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3179,Z7571,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,Z7789,(R u1 Z36 1)⟩,⟨(R Z931 u84 84),(R (R Z4917 u78 78) u120 120),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1731,Z6222,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z7004,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1123,(R Z5163 u78 78),Z1123,Z1123⟩,⟨(R u109 Z1925 109),Z6476,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2759,Z7239,Z2759,Z2759⟩⟩,⟨⟨(R u16 Z358 16),Z3826,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1287,Z5482,Z1287,Z1287⟩,⟨Z2202,Z6713,Z2202,Z2202⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7460,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4332 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1471,Z5954,Z1471,Z1471⟩,⟨(R u109 Z2324 109),Z6862,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3209 u118 118),Z7617,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7829 u118 118),(R u65 Z68 65)⟩,⟨Z992,(R (R Z5020 u32 32) u96 96),Z992,Z992⟩,⟨Z1782,Z6322,Z1782,Z1782⟩,⟨(R u49 Z2579 49),(R Z7033 u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3675,Z267,Z267⟩,⟨(R u87 Z1176 87),(R Z5203 u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1976,Z6526,Z1976,Z1976⟩,⟨Z2841,(R Z7283 u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u104 Z395 104),Z3875,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1327,(R (R Z5653 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u107 Z2228 107),Z6756,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7489,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4569 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1515,Z6012,Z1515,Z1515⟩,⟨(R u109 Z2356 109),Z6902,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3252,Z7653,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1068 u23 23),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1841,Z6368,Z1841,Z1841⟩,⟨Z2641,(R Z7141 u118 118),Z2641,Z2641⟩⟩,⟨⟨Z296,Z3721,Z296,Z296⟩,⟨(R u87 Z1192 87),(R (R (R Z5317 u32 32) u84 84) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2048,Z6598,Z2048,Z2048⟩,⟨(R u49 Z2902 49),Z7409,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z478,Z4008,Z478,Z478⟩,⟨(R u92 Z1347 92),(R (R Z5716 u32 32) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2247 43),Z6793,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3137 109),(R Z7535 u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4733 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1541 u32 32),Z6074,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u104 Z2478 104),Z6943,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7682 u118 118),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R Z7729 u118 118),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4859 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1613 87),Z6174,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2514 113),Z6975,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,Z3591,Z180,Z180⟩,⟨Z1106,(R Z5142 u78 78),Z1106,Z1106⟩,⟨(R u104 Z1880 104),(R Z6436 u118 118),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R Z2731 u118 118),Z7207,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u87 Z336 87),Z3794,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1230 87),(R (R Z5444 u32 32) u96 96),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6686,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2984 124),Z7435,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4176 u78 78) u120 120),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u92 Z1391 92),(R (R Z5773 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2311 45),(R Z6835 u118 118),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3183,Z7576,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3452,(R Z7793 u118 118),(R u1 Z40 1)⟩,⟨Z936,(R Z4947 u84 84),Z936,Z936⟩,⟨Z1755,Z6294,Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z7008,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R Z5170 u78 78),Z1129,Z1129⟩,⟨Z1949,Z6486,Z1949,Z1949⟩,⟨Z2793,Z7246,Z2793,Z2793⟩⟩,⟨⟨Z365,Z3830,Z365,Z365⟩,⟨Z1305,Z5603,Z1305,Z1305⟩,⟨Z2206,Z6719,Z2206,Z2206⟩,⟨(R u107 Z3037 107),Z7467,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4430 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1491,Z5970,Z1491,Z1491⟩,⟨(R u109 Z2328 109),Z6876,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3220,(R Z7627 u118 118),Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z87,Z3496,(R Z7845 u118 118),Z87⟩,⟨Z999,(R (R Z5057 u78 78) u84 84),Z999,Z999⟩,⟨(R u43 Z1793 43),(R Z6336 u118 118),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),Z7077,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z271,Z3683,Z271,Z271⟩,⟨(R u87 Z1180 87),(R (R Z5248 u32 32) u96 96),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1994 u118 118),Z6572,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2847,(R Z7288 u118 118),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z414 1),Z3879,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1334 92),(R (R Z5666 u32 32) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2233 107),Z6763,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7503,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z676,(R (R (R Z4574 u32 32) u96 96) u120 120),Z676,Z676⟩,⟨Z1519,Z6026,Z1519,Z1519⟩,⟨(R u109 Z2361 109),Z6908,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3261,Z7658,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z141,Z3545,Z141,Z141⟩,⟨Z1076,(R (R (R Z5084 u78 78) u84 84) u120 120),Z1076,Z1076⟩,⟨Z1857,Z6382,Z1857,Z1857⟩,⟨Z2651,Z7153,Z2651,Z2651⟩⟩,⟨⟨Z300,Z3737,Z300,Z300⟩,⟨(R u87 Z1196 87),(R (R (R Z5353 u32 32) u84 84) u96 96),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u104 Z2080 104),Z6612,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u113 Z2934 113),Z7414,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z485,Z4032,Z485,Z485⟩,⟨Z1351,(R (R Z5754 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u107 Z2270 107),Z6801,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),Z7541,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4753 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1554,(R Z6088 u118 118),Z1554,Z1554⟩,⟨(R u49 Z2492 49),Z6947,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3321,Z7687,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3395,(R Z7772 u118 118),(R u65 Z27 65)⟩,⟨Z904,(R (R Z4863 u32 32) u96 96),Z904,Z904⟩,⟨Z1617,Z6186,Z1617,Z1617⟩,⟨(R u113 Z2518 113),Z6980,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,Z3598,Z189,Z189⟩,⟨Z1110,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨Z1887,Z6448,Z1887,Z1887⟩,⟨Z2746,Z7218,Z2746,Z2746⟩⟩,⟨⟨Z344,Z3810,Z344,Z344⟩,⟨Z1257,(R (R Z5465 u32 32) u96 96),Z1257,Z1257⟩,⟨Z2176,(R Z6696 u118 118),Z2176,Z2176⟩,⟨(R u124 Z2988 124),Z7442,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4213 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1442 92),(R (R Z5778 u32 32) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2315 109),Z6849,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3196,Z7597,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z7809,(R u1 Z44 1)⟩,⟨(R Z959 u23 23),(R (R Z5002 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1771,Z6302,Z1771,Z1771⟩,⟨(R u113 Z2551 113),(R Z7018 u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3654,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1138,(R Z5181 u78 78),Z1138,Z1138⟩,⟨(R Z1964 u40 40),Z6498,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R Z2809 u23 23),(R Z7261 u118 118),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z380,Z3847,Z380,Z380⟩,⟨Z1313,(R (R Z5611 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u43 Z2216 43),Z6730,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z3079 124),Z7480,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4514 u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1497,Z5978,Z1497,Z1497⟩,⟨(R u45 Z2332 45),Z6882,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3236,Z7632,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3505,(R Z7850 u118 118),(R u1 Z100 1)⟩,⟨Z1008,(R Z5064 u78 78),Z1008,Z1008⟩,⟨(R u107 Z1815 107),Z6344,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),Z7109,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z277,Z3707,Z277,Z277⟩,⟨(R u87 Z1184 87),(R (R Z5270 u32 32) u96 96),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R Z2017 u40 40),(R Z6585 u118 118),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2855,Z7398,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z3883,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1338,(R (R Z5671 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u107 Z2237 107),Z6782,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3105,Z7513,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4584 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1527,Z6044,Z1527,Z1527⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6932,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3266,Z7664,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z160,Z3551,Z160,Z160⟩,⟨Z1093,(R (R (R Z5092 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨(R Z1863 u40 40),Z6394,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2681,(R Z7168 u118 118),Z2681,Z2681⟩⟩,⟨⟨Z318,Z3756,Z318,Z318⟩,⟨(R u87 Z1200 87),(R (R (R Z5373 u32 32) u84 84) u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u104 Z2088 104),Z6624,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2952,(R Z7419 u118 118),Z2952,Z2952⟩⟩,⟨⟨Z500,(R (R Z4084 u32 32) u96 96),Z500,Z500⟩,⟨Z1360,(R (R Z5759 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6806,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3153,Z7559,Z3153,Z3153⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4764 u78 78) u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6110,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u49 Z2497 49),Z6959,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3328,Z7703,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3359,Z7713,(R u1 Z8 1)⟩,⟨(R u16 Z795 16),(R (R (R Z4789 u32 32) u84 84) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1588,Z6134,Z1588,Z1588⟩,⟨(R u113 Z2507 113),Z6966,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z165,Z3563,Z165,Z165⟩,⟨Z1099,(R Z5101 u78 78),Z1099,Z1099⟩,⟨(R u104 Z1870 104),Z6406,(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨(R u49 Z2694 49),Z7191,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z328,Z3762,Z328,Z328⟩,⟨Z1220,(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),Z1220,Z1220⟩,⟨(R (R u104 Z2099 104) u120 120),Z6642,(R (R u104 Z2099 104) u120 120),(R (R u104 Z2099 104) u120 120)⟩,⟨(R Z2968 u60 60),Z7425,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4151 u32 32) u78 78) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1383 u28 28),(R (R (R Z5764 u32 32) u96 96) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2299 45),Z6821,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3173,Z7567,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3418,Z7781,(R u65 Z32 65)⟩,⟨Z927,(R Z4900 u120 120),Z927,Z927⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6206,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2523 49),Z6991,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3606,Z194,Z194⟩,⟨Z1115,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1115,Z1115⟩,⟨Z1913,Z6464,Z1913,Z1913⟩,⟨Z2754,(R Z7234 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z354,Z3818,Z354,Z354⟩,⟨Z1278,(R (R Z5471 u32 32) u96 96),Z1278,Z1278⟩,⟨Z2199,Z6708,Z2199,Z2199⟩,⟨Z2999,(R Z7457 u118 118),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z558 107),(R Z4262 u84 84),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,(R (R (R Z5785 u32 32) u96 96) u120 120),Z1466,Z1466⟩,⟨(R u109 Z2321 109),Z6855,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3206 u118 118),(R Z7608 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,(R Z7823 u118 118),(R u65 Z65 65)⟩,⟨(R u87 Z981 87),(R (R Z5016 u32 32) u96 96),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1779,Z6316,Z1779,Z1779⟩,⟨(R Z2574 u118 118),Z7030,(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z263,Z3671,Z263,Z263⟩,⟨(R Z1146 u118 118),(R Z5196 u84 84),(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R Z1969 u40 40),Z6514,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u87 Z2832 87),Z7273,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u104 Z389 104),Z3868,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1324,Z5626,Z1324,Z1324⟩,⟨(R u43 Z2225 43),Z6749,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7485 u118 118),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4562 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,Z6000,Z1510,Z1510⟩,⟨(R u45 Z2337 45),Z6896,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,Z7641,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1064 u23 23),(R Z5071 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1830 107),Z6350,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2628,(R Z7124 u118 118),Z2628,Z2628⟩⟩,⟨⟨Z292,Z3715,Z292,Z292⟩,⟨(R u87 Z1189 87),(R (R Z5276 u32 32) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u104 Z2029 104),Z6594,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨(R Z2866 u40 40),Z7406,(R Z2866 u40 40),(R Z2866 u40 40)⟩⟩,⟨⟨Z471,(R Z3979 u78 78),Z471,Z471⟩,⟨(R u92 Z1344 92),(R (R Z5712 u32 32) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u43 Z2243 43),Z6790,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3119 45),Z7531,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z750,Z4676,Z750,Z750⟩,⟨Z1538,Z6066,Z1538,Z1538⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6938,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3293,Z7679,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,Z7724,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4834 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1610,Z6158,Z1610,Z1610⟩,⟨(R u113 Z2511 113),Z6970,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3574,Z174,Z174⟩,⟨Z1103,(R Z5130 u78 78),Z1103,Z1103⟩,⟨(R u104 Z1876 104),Z6422,(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u113 Z2720 113),Z7200,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z333,Z3773,Z333,Z333⟩,⟨(R (R Z1225 u23 23) u32 32),(R Z5391 u84 84),(R (R Z1225 u23 23) u32 32),(R (R Z1225 u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6676 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2975 124),(R Z7430 u118 118),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z512,(R Z4166 u78 78),Z512,Z512⟩,⟨(R u92 Z1388 92),(R (R Z5769 u32 32) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2307 45),Z6828,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3180,Z7573,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3436,Z7790,(R u1 Z37 1)⟩,⟨(R Z932 u84 84),(R Z4921 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1742,Z6226,Z1742,Z1742⟩,⟨(R u49 Z2527 49),(R Z7005 u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1124,(R Z5166 u78 78),Z1124,Z1124⟩,⟨(R u109 Z1930 109),(R Z6478 u118 118),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2760,Z7240,Z2760,Z2760⟩⟩,⟨⟨Z359,Z3827,Z359,Z359⟩,⟨Z1301,Z5487,Z1301,Z1301⟩,⟨Z2203,Z6716,Z2203,Z2203⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7463,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z589 u28 28),Z4340,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1477,Z5956,Z1477,Z1477⟩,⟨(R u109 Z2325 109),(R Z6865 u118 118),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3210 u118 118),(R Z7623 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7832,(R u65 Z69 65)⟩,⟨Z993,Z5023,Z993,Z993⟩,⟨Z1784,Z6330,Z1784,Z1784⟩,⟨(R u49 Z2588 49),Z7035,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z268,Z3677,Z268,Z268⟩,⟨(R u87 Z1177 87),(R (R Z5212 u32 32) u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u104 Z1980 104),Z6530,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2842,Z7284,Z2842,Z2842⟩⟩,⟨⟨(R u104 Z398 104),Z3876,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1328 u28 28),(R (R Z5663 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u107 Z2229 107),Z6759,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3092 124),Z7492,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4570 u32 32) u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1516,(R Z6014 u118 118),Z1516,Z1516⟩,⟨(R u109 Z2357 109),Z6903,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3255,Z7655,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1070 87),(R (R Z5080 u78 78) u84 84),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1847,Z6370,Z1847,Z1847⟩,⟨Z2647,Z7142,Z2647,Z2647⟩⟩,⟨⟨(R Z297 u78 78),Z3722,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1193 87),(R (R (R Z5342 u32 32) u84 84) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u104 Z2076 104),Z6599,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2921 113),Z7410,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z480,(R (R Z4010 u32 32) u96 96),Z480,Z480⟩,⟨(R u92 Z1348 92),Z5741,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2249 43),Z6794,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3139 109),Z7536,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4741 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1545 u32 32),Z6082,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R Z2484 u80 80),Z6944,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3317,(R Z7683 u118 118),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3384,Z7732,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4860 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1614,Z6176,Z1614,Z1614⟩,⟨(R u113 Z2515 113),Z6977,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z182,Z3593,Z182,Z182⟩,⟨Z1107,(R (R Z5144 u78 78) u120 120),Z1107,Z1107⟩,⟨(R u104 Z1881 104),Z6438,(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2736,Z7210,Z2736,Z2736⟩⟩,⟨⟨(R u87 Z340 87),Z3795,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z5454 u32 32) u96 96),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2155,Z6688,Z2155,Z2155⟩,⟨(R u124 Z2985 124),Z7436,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4183 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1394 92),(R (R Z5774 u32 32) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2312 45),Z6837,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3184,Z7577,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3454,Z7795,(R u1 Z41 1)⟩,⟨Z945,(R (R Z4956 u32 32) u96 96),Z945,Z945⟩,⟨Z1756,Z6296,Z1756,Z1756⟩,⟨(R u49 Z2531 49),Z7011,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1132,(R Z5171 u78 78),Z1132,Z1132⟩,⟨Z1950,Z6490,Z1950,Z1950⟩,⟨Z2795,Z7247,Z2795,Z2795⟩⟩,⟨⟨(R u16 Z367 16),Z3831,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1306,(R (R Z5608 u32 32) u96 96),Z1306,Z1306⟩,⟨(R u43 Z2210 43),Z6722,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3042 107),Z7469,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4432 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1492,Z5972,Z1492,Z1492⟩,⟨Z2329,Z6877,Z2329,Z2329⟩,⟨Z3232,(R Z7628 u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7847,Z88⟩,⟨Z1001,(R Z5058 u78 78),Z1001,Z1001⟩,⟨(R u43 Z1801 43),Z6338,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),(R Z7078 u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z272,Z3684,Z272,Z272⟩,⟨(R u87 Z1181 87),(R (R Z5258 u32 32) u96 96),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1996,Z6574,Z1996,Z1996⟩,⟨Z2849,(R Z7289 u118 118),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z434 65),Z3880,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1335 92),(R (R Z5667 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2234 107),Z6779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7507,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨Z679,(R (R (R Z4575 u32 32) u96 96) u120 120),Z679,Z679⟩,⟨Z1524,Z6028,Z1524,Z1524⟩,⟨(R u109 Z2363 109),Z6912,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3262,Z7659,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z148,Z3546,Z148,Z148⟩,⟨Z1077,(R (R Z5086 u78 78) u84 84),Z1077,Z1077⟩,⟨(R Z1858 u40 40),Z6384,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u124 Z2662 124),(R Z7163 u118 118),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z304,Z3738,Z304,Z304⟩,⟨(R u87 Z1197 87),(R Z5358 u84 84),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u104 Z2082 104),(R Z6614 u118 118),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u113 Z2937 113),Z7415,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z488,(R (R Z4081 u32 32) u96 96),Z488,Z488⟩,⟨Z1352,(R (R Z5755 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6802 u118 118),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3147 109),(R Z7542 u118 118),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1563,Z6094,Z1563,Z1563⟩,⟨(R u49 Z2493 49),Z6950,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3322,Z7697,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3399,Z7775,(R u65 Z28 65)⟩,⟨Z906,(R (R (R Z4864 u32 32) u96 96) u120 120),Z906,Z906⟩,⟨(R u87 Z1618 87),Z6190,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2519 113),Z6981,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3601,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1111,(R (R (R Z5151 u32 32) u78 78) u96 96),Z1111,Z1111⟩,⟨Z1890,Z6450,Z1890,Z1890⟩,⟨Z2747,(R Z7223 u118 118),Z2747,Z2747⟩⟩,⟨⟨(R u87 Z345 87),Z3811,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1258,(R (R Z5466 u32 32) u96 96),Z1258,Z1258⟩,⟨Z2177,(R Z6698 u118 118),Z2177,Z2177⟩,⟨Z2989,Z7443,Z2989,Z2989⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4214 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R (R Z5779 u32 32) u96 96) u120 120),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2316 109),Z6851,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3197,Z7600,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7810,(R u1 Z45 1)⟩,⟨Z960,(R (R Z5012 u32 32) u96 96),Z960,Z960⟩,⟨Z1772,Z6304,Z1772,Z1772⟩,⟨(R u113 Z2552 113),Z7021,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3656,Z244,Z244⟩,⟨Z1142,(R (R Z5183 u78 78) u120 120),Z1142,Z1142⟩,⟨(R Z1965 u40 40),Z6499,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2810 u23 23),Z7263,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z382,Z3848,Z382,Z382⟩,⟨Z1314,(R (R Z5612 u32 32) u96 96),Z1314,Z1314⟩,⟨(R u43 Z2217 43),Z6736,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3080 124),Z7481,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4516 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1498,Z5984,Z1498,Z1498⟩,⟨(R u45 Z2333 45),Z6883,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,Z7634,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3506,(R Z7851 u118 118),(R u1 Z104 1)⟩,⟨(R Z1014 u28 28),(R Z5065 u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u107 Z1818 107),Z6345,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z7114 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z283,Z3708,Z283,Z283⟩,⟨(R u87 Z1185 87),(R (R Z5271 u32 32) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2018 u40 40),(R Z6586 u118 118),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2858,Z7399,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z449 65),Z3884,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1339,(R (R Z5708 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u107 Z2238 107),Z6784,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3108 45),Z7514,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z688,(R (R Z4586 u32 32) u96 96),Z688,Z688⟩,⟨Z1528,Z6046,Z1528,Z1528⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6933,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3267,Z7666,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z161,Z3553,Z161,Z161⟩,⟨Z1095,(R Z5094 u78 78),Z1095,Z1095⟩,⟨(R u104 Z1864 104),Z6398,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨(R u49 Z2682 49),(R Z7169 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z321 u23 23),Z3758,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1201,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1201,Z1201⟩,⟨(R u104 Z2090 104),Z6626,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2953,Z7420,Z2953,Z2953⟩⟩,⟨⟨Z501,(R Z4124 u78 78),Z501,Z501⟩,⟨Z1371,(R (R Z5760 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u107 Z2275 107),Z6809,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3158,Z7560,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z786 16),(R Z4766 u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6114,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2499 49),Z6960,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3337,Z7704,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3372,(R Z7714 u118 118),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4795 u84 84) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,Z6138,Z1591,Z1591⟩,⟨(R u113 Z2508 113),(R Z6967 u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z166,Z3566,Z166,Z166⟩,⟨Z1100,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨Z1873,Z6414,Z1873,Z1873⟩,⟨(R u49 Z2700 49),Z7193,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3763,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1222 u23 23) u32 32),(R (R (R Z5380 u32 32) u84 84) u96 96),(R (R Z1222 u23 23) u32 32),(R (R Z1222 u23 23) u32 32)⟩,⟨(R (R u104 Z2100 104) u120 120),Z6646,(R (R u104 Z2100 104) u120 120),(R (R u104 Z2100 104) u120 120)⟩,⟨(R Z2970 u60 60),Z7426,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z509,(R (R (R Z4152 u32 32) u78 78) u96 96),Z509,Z509⟩,⟨(R Z1384 u28 28),(R (R Z5766 u32 32) u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2300 45),Z6824,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3176,Z7569,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3432,(R Z7787 u118 118),(R u65 Z34 65)⟩,⟨Z928,(R (R Z4905 u78 78) u84 84),Z928,Z928⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6214,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2524 49),Z7001,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3613,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1121,(R Z5157 u78 78),Z1121,Z1121⟩,⟨(R u109 Z1918 109),Z6466,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2756,Z7236,Z2756,Z2756⟩⟩,⟨⟨(R u16 Z355 16),Z3823,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1279,(R (R Z5472 u32 32) u96 96),Z1279,Z1279⟩,⟨Z2200,Z6710,Z2200,Z2200⟩,⟨(R u43 Z3011 43),Z7458,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z565,(R (R (R Z4276 u32 32) u84 84) u96 96),Z565,Z565⟩,⟨Z1467,(R (R Z5788 u32 32) u96 96),Z1467,Z1467⟩,⟨(R u109 Z2322 109),Z6858,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3207,Z7611,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z7826,(R u65 Z66 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5017 u32 32) u96 96) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1780,Z6318,Z1780,Z1780⟩,⟨Z2575,(R Z7031 u118 118),Z2575,Z2575⟩⟩,⟨⟨Z264,Z3672,Z264,Z264⟩,⟨(R Z1147 u118 118),(R Z5197 u84 84),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u104 Z1970 104),(R Z6518 u118 118),(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u87 Z2833 87),(R Z7274 u118 118),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z391,Z3873,Z391,Z391⟩,⟨Z1325,Z5641,Z1325,Z1325⟩,⟨(R u107 Z2226 107),Z6753,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z3089 124),Z7487,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4564 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1513,Z6002,Z1513,Z1513⟩,⟨(R u45 Z2338 45),(R Z6897 u118 118),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3246,Z7642,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1065 u23 23),(R (R Z5076 u78 78) u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1833,Z6358,Z1833,Z1833⟩,⟨Z2634,Z7138,Z2634,Z2634⟩⟩,⟨⟨(R Z294 u78 78),Z3716,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1190 87),(R Z5303 u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u104 Z2032 104),Z6596,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2893,(R Z7407 u118 118),Z2893,Z2893⟩⟩,⟨⟨Z472,(R Z3980 u78 78),Z472,Z472⟩,⟨(R u92 Z1345 92),(R (R (R Z5713 u32 32) u96 96) u120 120),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u43 Z2244 43),Z6791,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3121 45),Z7532,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z762,Z4704,Z762,Z762⟩,⟨Z1539,Z6070,Z1539,Z1539⟩,⟨Z2435,Z6941,Z2435,Z2435⟩,⟨(R u124 Z3296 124),Z7680,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7725,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4839 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,Z6162,Z1611,Z1611⟩,⟨(R u113 Z2512 113),Z6971,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z176,Z3575,Z176,Z176⟩,⟨Z1104,(R (R (R Z5138 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨Z1877,Z6430,Z1877,Z1877⟩,⟨(R u113 Z2725 113),Z7201,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3774,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1226 u23 23) u32 32),(R (R Z5393 u84 84) u120 120),(R (R Z1226 u23 23) u32 32),(R (R Z1226 u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6678,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2976 124),Z7432,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4168 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1389 92),(R (R (R Z5770 u32 32) u96 96) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2309 45),Z6830,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3181,(R Z7574 u118 118),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R Z7791 u118 118),(R u1 Z38 1)⟩,⟨(R Z933 u84 84),(R (R Z4927 u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1743,Z6230,Z1743,Z1743⟩,⟨(R u49 Z2528 49),Z7006,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1126,(R Z5167 u78 78),Z1126,Z1126⟩,⟨(R u109 Z1931 109),(R Z6480 u118 118),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,Z7243,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z361 16),Z3828,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1302,(R (R Z5588 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2204,Z6717,Z2204,Z2204⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7464 u118 118),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z593,(R Z4356 u120 120),Z593,Z593⟩,⟨Z1489,Z5958,Z1489,Z1489⟩,⟨(R u109 Z2326 109),(R Z6874 u118 118),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,Z7624,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,(R Z7843 u118 118),(R u65 Z70 65)⟩,⟨Z995,Z5024,Z995,Z995⟩,⟨(R u43 Z1789 43),Z6332,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2590 49),Z7036,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z269,Z3680,Z269,Z269⟩,⟨(R u87 Z1178 87),Z5214,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u104 Z1982 104),Z6532,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2844,Z7285,Z2844,Z2844⟩⟩,⟨⟨(R Z400 u80 80),Z3877,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1330 u28 28),(R (R Z5664 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2230 107),(R Z6760 u118 118),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7496,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4571 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1517,Z6018,Z1517,Z1517⟩,⟨(R u109 Z2358 109),Z6904,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3258,(R Z7656 u118 118),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3531,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1071 87),(R (R Z5082 u78 78) u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1852,Z6372,Z1852,Z1852⟩,⟨(R Z2649 u60 60),Z7144,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z298 u78 78),Z3733,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1194 87),(R Z5343 u84 84),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u104 Z2077 104),Z6600,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u113 Z2924 113),Z7411,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z483,(R (R Z4011 u32 32) u96 96),Z483,Z483⟩,⟨(R u92 Z1349 92),Z5745,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2251 43),Z6795,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3141 109),Z7537,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4747 u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1550,Z6084,Z1550,Z1550⟩,⟨(R u49 Z2490 49),Z6945,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,(R Z7684 u118 118),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3385,Z7769,(R u65 Z25 65)⟩,⟨Z883,(R (R Z4861 u32 32) u96 96),Z883,Z883⟩,⟨(R u87 Z1615 87),Z6178,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2516 113),(R Z6978 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z3595,Z185,Z185⟩,⟨Z1108,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨(R u104 Z1882 104),Z6442,(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2738,(R Z7211 u118 118),Z2738,Z2738⟩⟩,⟨⟨Z341,Z3799,Z341,Z341⟩,⟨Z1254,Z5456,Z1254,Z1254⟩,⟨Z2169,(R Z6690 u118 118),Z2169,Z2169⟩,⟨(R u124 Z2986 124),Z7439,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4184 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1395 92),(R (R (R Z5775 u32 32) u96 96) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2313 109),Z6838,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3185,(R Z7584 u118 118),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,Z7796,(R u1 Z42 1)⟩,⟨(R Z957 u23 23),(R (R Z4981 u32 32) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1768,Z6298,Z1768,Z1768⟩,⟨(R u49 Z2532 49),(R Z7012 u118 118),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3652,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,(R Z5176 u78 78),Z1133,Z1133⟩,⟨Z1953,Z6492,Z1953,Z1953⟩,⟨Z2801,Z7258,Z2801,Z2801⟩⟩,⟨⟨(R u16 Z370 16),Z3832,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1307,(R (R Z5609 u32 32) u96 96),Z1307,Z1307⟩,⟨(R u43 Z2212 43),Z6726,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3044 107),(R Z7470 u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z606,(R (R Z4474 u32 32) u96 96),Z606,Z606⟩,⟨Z1493,Z5974,Z1493,Z1493⟩,⟨(R u45 Z2330 45),(R Z6879 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3234,(R Z7629 u118 118),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,Z7848,(R u1 Z89 1)⟩,⟨Z1002,(R Z5061 u78 78),Z1002,Z1002⟩,⟨(R u43 Z1802 43),Z6340,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2604 113),Z7095,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z273,Z3686,Z273,Z273⟩,⟨(R u87 Z1182 87),(R (R Z5268 u32 32) u96 96),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2008,Z6582,Z2008,Z2008⟩,⟨Z2851,Z7291,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z437 65),Z3881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1336 92),(R (R (R Z5668 u32 32) u96 96) u120 120),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2235 107),Z6780,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7508 u118 118),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R u16 Z682 16),(R (R (R Z4576 u32 32) u96 96) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1525,Z6034,Z1525,Z1525⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6913 u118 118),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3263,Z7662,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z158,Z3547,Z158,Z158⟩,⟨(R u87 Z1082 87),(R Z5089 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1860 u40 40),(R Z6386 u118 118),(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨(R u124 Z2668 124),Z7165,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z309,Z3739,Z309,Z309⟩,⟨(R u87 Z1198 87),(R (R (R Z5363 u32 32) u84 84) u96 96),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u104 Z2084 104),(R Z6616 u118 118),(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2942,Z7416,Z2942,Z2942⟩⟩,⟨⟨Z489,(R (R Z4082 u32 32) u96 96),Z489,Z489⟩,⟨Z1353,(R (R Z5756 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2272 107),Z6803,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3150 109),Z7545,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z781 16),(R Z4760 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6098,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u49 Z2495 49),Z6954,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3325,(R Z7701 u118 118),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3412,Z7777,(R u65 Z29 65)⟩,⟨Z907,(R (R Z4866 u32 32) u96 96),Z907,Z907⟩,⟨(R Z1621 u96 96),Z6198,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2520 113),Z6984,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3602,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1112,(R (R (R Z5152 u32 32) u78 78) u96 96),Z1112,Z1112⟩,⟨(R u45 Z1892 45),Z6458,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2748,Z7226,Z2748,Z2748⟩⟩,⟨⟨(R u87 Z346 87),Z3813,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1266,(R (R Z5467 u32 32) u96 96),Z1266,Z1266⟩,⟨Z2178,(R Z6700 u118 118),Z2178,Z2178⟩,⟨Z2991,Z7453,Z2991,Z2991⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4215 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5781 u32 32) u96 96),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2317 109),(R Z6852 u118 118),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3200,(R Z7601 u118 118),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,Z7811,(R u65 Z62 65)⟩,⟨(R Z962 u23 23),(R (R Z5013 u32 32) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1774,Z6306,Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R Z7027 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z3660,Z247,Z247⟩,⟨(R Z1143 u118 118),(R Z5185 u78 78),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1966 u40 40),Z6502,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u87 Z2828 87),Z7264,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u104 Z383 104),Z3854,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1315,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1315,Z1315⟩,⟨(R u43 Z2219 43),Z6739,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7482,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z618,(R (R Z4556 u32 32) u96 96),Z618,Z618⟩,⟨Z1500,Z5986,Z1500,Z1500⟩,⟨(R u45 Z2334 45),Z6886,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3238,Z7638,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3510,Z7852,(R u65 Z115 65)⟩,⟨(R Z1015 u28 28),(R Z5066 u78 78),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u107 Z1819 107),Z6346,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),Z7117,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z285,Z3710,Z285,Z285⟩,⟨(R u87 Z1186 87),(R (R Z5272 u32 32) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2020 u40 40),(R Z6587 u118 118),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨(R Z2861 u40 40),Z7400,(R Z2861 u40 40),(R Z2861 u40 40)⟩⟩,⟨⟨Z455,Z3885,Z455,Z455⟩,⟨Z1341,(R (R Z5709 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u107 Z2239 107),Z6785,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3113 45),Z7517,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z696,(R (R Z4588 u32 32) u96 96),Z696,Z696⟩,⟨Z1529,Z6050,Z1529,Z1529⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6934,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3272,(R Z7669 u118 118),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z162,Z3555,Z162,Z162⟩,⟨Z1096,(R Z5096 u78 78),Z1096,Z1096⟩,⟨Z1866,Z6400,Z1866,Z1866⟩,⟨(R u49 Z2687 49),Z7188,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z323 u23 23),Z3759,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1213,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1213,Z1213⟩,⟨(R u104 Z2093 104),Z6628,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2963,Z7421,Z2963,Z2963⟩⟩,⟨⟨Z505,(R Z4148 u78 78),Z505,Z505⟩,⟨Z1372,(R (R Z5761 u32 32) u96 96),Z1372,Z1372⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6813,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3163,(R Z7562 u118 118),Z3163,Z3163⟩⟩,⟨⟨(R u16 Z788 16),(R Z4768 u84 84),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1572,Z6118,Z1572,Z1572⟩,⟨(R u49 Z2500 49),Z6962,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3351,Z7707,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7717,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4803 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1596 u23 23) u32 32),Z6142,(R (R Z1596 u23 23) u32 32),(R (R Z1596 u23 23) u32 32)⟩,⟨(R u113 Z2509 113),Z6968,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z167,Z3569,Z167,Z167⟩,⟨Z1101,(R Z5127 u78 78),Z1101,Z1101⟩,⟨(R u104 Z1874 104),Z6418,(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2718 113),Z7197,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z331,Z3765,Z331,Z331⟩,⟨(R (R Z1223 u23 23) u32 32),(R (R (R Z5381 u32 32) u84 84) u96 96),(R (R Z1223 u23 23) u32 32),(R (R Z1223 u23 23) u32 32)⟩,⟨(R (R u104 Z2101 104) u120 120),Z6650,(R (R u104 Z2101 104) u120 120),(R (R u104 Z2101 104) u120 120)⟩,⟨Z2971,Z7427,Z2971,Z2971⟩⟩,⟨⟨(R Z510 u78 78),(R Z4156 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1385 u28 28),(R (R Z5767 u32 32) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2301 45),(R Z6825 u118 118),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3178,Z7570,Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z7788,Z35⟩,⟨(R Z930 u84 84),(R (R (R Z4911 u32 32) u78 78) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6218 u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),Z7002,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1122,(R (R Z5161 u78 78) u120 120),Z1122,Z1122⟩,⟨(R u109 Z1924 109),Z6474,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2757,Z7237,Z2757,Z2757⟩⟩,⟨⟨Z356,Z3825,Z356,Z356⟩,⟨Z1286,Z5473,Z1286,Z1286⟩,⟨Z2201,Z6712,Z2201,Z2201⟩,⟨(R u43 Z3018 43),Z7459,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4330 u32 32) u96 96),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1468,(R Z5849 u120 120),Z1468,Z1468⟩,⟨(R u109 Z2323 109),(R Z6859 u118 118),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u118 118),(R Z7614 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,(R Z7828 u118 118),(R u65 Z67 65)⟩,⟨Z990,(R (R Z5019 u32 32) u96 96),Z990,Z990⟩,⟨Z1781,Z6320,Z1781,Z1781⟩,⟨(R u49 Z2576 49),(R Z7032 u118 118),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z265,Z3674,Z265,Z265⟩,⟨(R u87 Z1175 87),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u104 Z1973 104),(R Z6520 u118 118),(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨(R Z2834 u120 120),Z7277,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u104 Z392 104),Z3874,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1326,Z5645,Z1326,Z1326⟩,⟨(R u107 Z2227 107),Z6755,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z3090 124),Z7488,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4568 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1514,Z6010,Z1514,Z1514⟩,⟨(R u45 Z2339 45),Z6900,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3248,Z7652,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1067,(R (R Z5077 u78 78) u84 84),Z1067,Z1067⟩,⟨Z1837,Z6366,Z1837,Z1837⟩,⟨Z2635,Z7140,Z2635,Z2635⟩⟩,⟨⟨(R Z295 u78 78),Z3719,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1191 87),(R Z5309 u120 120),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2041,Z6597,Z2041,Z2041⟩,⟨(R u49 Z2898 49),Z7408,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z475,Z3984,Z475,Z475⟩,⟨(R u92 Z1346 92),(R (R Z5715 u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u43 Z2246 43),Z6792,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3134 109),Z7534,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4716 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1540 u32 32),Z6072,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R Z2456 u40 40),(R Z6942 u118 118),(R Z2456 u40 40),(R Z2456 u40 40)⟩,⟨(R u124 Z3302 124),Z7681,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R Z7728 u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4849 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1612 87),Z6168,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2513 113),Z6973,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z178,Z3589,Z178,Z178⟩,⟨Z1105,(R Z5140 u78 78),Z1105,Z1105⟩,⟨Z1879,(R Z6434 u118 118),Z1879,Z1879⟩,⟨(R u113 Z2726 113),Z7206,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z335,Z3793,Z335,Z335⟩,⟨(R Z1227 u32 32),(R (R Z5433 u32 32) u96 96),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6682,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2983 124),Z7433,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4172 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1390 92),(R (R Z5772 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2310 45),Z6834,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3182,Z7575,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3451,(R Z7792 u118 118),(R u1 Z39 1)⟩,⟨Z934,(R (R (R Z4942 u32 32) u84 84) u96 96),Z934,Z934⟩,⟨Z1754,Z6232,Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z7007,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,(R (R Z5168 u78 78) u120 120),Z1127,Z1127⟩,⟨Z1943,Z6482,Z1943,Z1943⟩,⟨Z2792,(R Z7244 u118 118),Z2792,Z2792⟩⟩,⟨⟨(R u16 Z364 16),Z3829,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1304,(R (R Z5598 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2205,Z6718,Z2205,Z2205⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7465,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u92 Z594 92),Z4364,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1490,Z5962,Z1490,Z1490⟩,⟨(R u109 Z2327 109),Z6875,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3216,Z7626,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R Z7844 u118 118),(R u65 Z71 65)⟩,⟨Z996,Z5030,Z996,Z996⟩,⟨(R u43 Z1792 43),(R Z6334 u118 118),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2591 49),Z7073,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,Z3682,Z270,Z270⟩,⟨(R u87 Z1179 87),(R (R Z5237 u32 32) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u104 Z1984 104),Z6570,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2845,Z7286,Z2845,Z2845⟩⟩,⟨⟨Z406,Z3878,Z406,Z406⟩,⟨(R Z1333 u28 28),(R (R Z5665 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2232 107),Z6762,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z7497 u118 118),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4572 u32 32) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1518,Z6022,Z1518,Z1518⟩,⟨(R u109 Z2360 109),Z6905,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3260,Z7657,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z139,Z3533,Z139,Z139⟩,⟨(R u87 Z1072 87),(R (R Z5083 u78 78) u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1853,Z6374,Z1853,Z1853⟩,⟨(R Z2650 u60 60),Z7147,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z299 u78 78),Z3735,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1195 87),(R Z5347 u84 84),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u104 Z2079 104),Z6610,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u113 Z2928 113),Z7412,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z484,(R (R Z4012 u32 32) u96 96),Z484,Z484⟩,⟨Z1350,(R (R Z5753 u32 32) u96 96),Z1350,Z1350⟩,⟨(R u107 Z2269 107),Z6797,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),Z7538,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z776,(R (R Z4752 u78 78) u84 84),Z776,Z776⟩,⟨Z1552,(R Z6086 u118 118),Z1552,Z1552⟩,⟨(R u49 Z2491 49),Z6946,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,Z7686,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3388,Z7771,(R u65 Z26 65)⟩,⟨Z894,(R (R Z4862 u32 32) u96 96),Z894,Z894⟩,⟨(R u87 Z1616 87),Z6182,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2517 113),Z6979,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3596,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1109,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1109,Z1109⟩,⟨Z1883,Z6446,Z1883,Z1883⟩,⟨Z2745,Z7215,Z2745,Z2745⟩⟩,⟨⟨(R u87 Z343 87),Z3800,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1255,(R (R Z5464 u32 32) u96 96),Z1255,Z1255⟩,⟨Z2175,(R Z6694 u118 118),Z2175,Z2175⟩,⟨(R u124 Z2987 124),(R Z7440 u118 118),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4188 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1412,(R (R Z5777 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6848,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3188,Z7587,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R Z7808 u118 118),(R u1 Z43 1)⟩,⟨(R Z958 u23 23),(R (R Z4992 u32 32) u96 96),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1770,Z6300,Z1770,Z1770⟩,⟨(R u113 Z2550 113),Z7017,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3653,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1135,(R (R Z5179 u78 78) u120 120),Z1135,Z1135⟩,⟨Z1962,Z6497,Z1962,Z1962⟩,⟨Z2804,Z7260,Z2804,Z2804⟩⟩,⟨⟨(R Z376 u40 40),Z3842,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1312,(R (R Z5610 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u43 Z2213 43),(R Z6727 u118 118),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3045 107),(R Z7479 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4476 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1494,Z5976,Z1494,Z1494⟩,⟨(R u45 Z2331 45),(R Z6880 u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3235,Z7631,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,(R Z7849 u118 118),(R u1 Z91 1)⟩,⟨Z1005,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1005,Z1005⟩,⟨(R u43 Z1804 43),Z6342,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u113 Z2605 113),Z7102,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z276,Z3688,Z276,Z276⟩,⟨(R u87 Z1183 87),(R (R Z5269 u32 32) u96 96),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2012,Z6584,Z2012,Z2012⟩,⟨Z2853,Z7292,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1337 92),(R (R Z5670 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2236 107),Z6781,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3099 124),Z7511,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u16 Z683 16),(R (R Z4582 u32 32) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1526,Z6042,Z1526,Z1526⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6916,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3264,(R Z7663 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z159,Z3550,Z159,Z159⟩,⟨(R u87 Z1083 87),(R Z5090 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1862 u40 40),Z6390,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7166,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z315,Z3741,Z315,Z315⟩,⟨(R u87 Z1199 87),(R Z5368 u84 84),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u104 Z2086 104),Z6622,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2946,Z7418,Z2946,Z2946⟩⟩,⟨⟨Z499,(R (R Z4083 u32 32) u96 96),Z499,Z499⟩,⟨Z1358,(R (R (R Z5757 u32 32) u96 96) u120 120),Z1358,Z1358⟩,⟨(R u107 Z2273 107),Z6805,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3151 109),Z7558,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z782 16),(R Z4763 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6102,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u49 Z2496 49),(R Z6955 u118 118),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3326,Z7702,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3415,(R Z7778 u118 118),(R u65 Z30 65)⟩,⟨Z908,(R (R Z4867 u32 32) u96 96),Z908,Z908⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6202,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6987,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3603,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1113,(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),Z1113,Z1113⟩,⟨(R u45 Z1904 45),Z6460,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2749,Z7227,Z2749,Z2749⟩⟩,⟨⟨Z348,Z3816,Z348,Z348⟩,⟨Z1267,(R (R Z5468 u32 32) u96 96),Z1267,Z1267⟩,⟨Z2180,Z6702,Z2180,Z2180⟩,⟨Z2992,Z7454,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4216 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5782 u32 32) u96 96),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2318 109),Z6853,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3203,Z7603,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R Z7814 u118 118),(R u65 Z63 65)⟩,⟨(R u87 Z979 87),(R (R Z5014 u32 32) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1775,Z6308,Z1775,Z1775⟩,⟨(R u113 Z2557 113),Z7028,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3665,Z261,Z261⟩,⟨(R Z1144 u118 118),(R (R Z5188 u78 78) u120 120),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1967 u40 40),Z6504,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u87 Z2829 87),Z7267,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z385,Z3861,Z385,Z385⟩,⟨Z1316,(R (R Z5615 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u43 Z2222 43),Z6743,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3083 124),(R Z7483 u118 118),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4557 u32 32) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1503,Z5994,Z1503,Z1503⟩,⟨(R u45 Z2335 45),Z6889,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3239,(R Z7639 u118 118),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R Z5067 u78 78),Z1042,Z1042⟩,⟨(R u107 Z1827 107),Z6347,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),Z7119,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,Z3712,Z286,Z286⟩,⟨(R u87 Z1187 87),(R (R (R Z5273 u32 32) u96 96) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z2021 u40 40),(R Z6588 u118 118),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨(R Z2864 u40 40),Z7402,(R Z2864 u40 40),(R Z2864 u40 40)⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨Z1342,(R (R Z5710 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u107 Z2240 107),Z6788,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3115 45),(R Z7518 u118 118),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z724,(R Z4636 u120 120),Z724,Z724⟩,⟨Z1536,Z6052,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6935,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3278,Z7672,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z163,Z3557,Z163,Z163⟩,⟨Z1097,(R Z5097 u78 78),Z1097,Z1097⟩,⟨Z1867,Z6402,Z1867,Z1867⟩,⟨(R u49 Z2688 49),Z7189,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z324 u23 23),Z3760,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1214,(R (R (R Z5376 u32 32) u84 84) u96 96),Z1214,Z1214⟩,⟨(R (R u104 Z2096 104) u120 120),Z6634,(R (R u104 Z2096 104) u120 120),(R (R u104 Z2096 104) u120 120)⟩,⟨Z2964,Z7422,Z2964,Z2964⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4149 u32 32) u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1373,(R (R Z5762 u32 32) u96 96),Z1373,Z1373⟩,⟨(R u107 Z2277 107),(R Z6814 u118 118),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3169,(R Z7563 u118 118),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z790 16),Z4773,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1584,Z6126,Z1584,Z1584⟩,⟨(R u49 Z2505 49),Z6963,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3353,(R Z7708 u118 118),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39539 ok39539)
