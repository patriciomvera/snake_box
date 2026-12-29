import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31544 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 64874167) (lf 3589) (lf 3589)) (node (lf 7824008685366414) (lf 37763088) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16525325867) (lf 52465722) (lf 16525325867) (lf 16525325867)) (node (lf 126663) (lf 12938067865612) (lf 126663) (lf 126663))) (node (node (lf 27017941639) (lf 203659) (lf 27017941639) (lf 27017941639)) (node (lf 14105727525) (lf 8457463871340568) (lf 14105727525) (lf 14105727525)) (node (lf 17480430476446) (lf 11288269572104) (lf 17480430476446) (lf 17480430476446)) (node (lf 58987) (lf 8599300335509524) (lf 58987) (lf 58987))) (node (node (lf 27821153927) (lf 217399) (lf 27821153927) (lf 27821153927)) (node (lf 32123997839) (lf 8738115021727774) (lf 32123997839) (lf 32123997839)) (node (lf 5912387943877871624) (lf 16797525927972) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 33483510473) (lf 12942094393386) (lf 33483510473) (lf 33483510473))) (node (node (lf 24333593235) (lf 205173) (lf 24333593235) (lf 24333593235)) (node (lf 32932981427) (lf 17065815602222) (lf 32932981427) (lf 32932981427)) (node (lf 8389164252632206) (lf 15972899016766) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8953285932850350) (lf 8177093236006972) (lf 8953285932850350) (lf 8953285932850350)))) (node (node (node (lf 13351210519684) (lf 33484820696) (lf 13351210519684) (lf 13351210519684)) (node (lf 10277415441155076) (lf 24196966416) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 16793233949) (lf 8881056097806400) (lf 16793233949) (lf 16793233949)) (node (lf 65385113) (lf 19073622030) (lf 65385113) (lf 65385113))) (node (node (lf 71179) (lf 214291) (lf 71179) (lf 71179)) (node (lf 15965644998792) (lf 16515252375580) (lf 15965644998792) (lf 15965644998792)) (node (lf 17068593) (lf 15346760174604) (lf 17068593) (lf 17068593)) (node (lf 30722629) (lf 16789594464292) (lf 30722629) (lf 30722629))) (node (node (lf 7259959083209862) (lf 222127) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 15183667729) (lf 27421874206) (lf 15183667729) (lf 15183667729)) (node (lf 8177644761352328) (lf 15350794586154) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 120491) (lf 16379155080240) (lf 120491) (lf 120491))) (node (node (lf 14433815) (lf 215423) (lf 14433815) (lf 14433815)) (node (lf 15986880051) (lf 32257925166) (lf 15986880051) (lf 15986880051)) (node (lf 28105874065) (lf 11288260397064) (lf 28105874065) (lf 28105874065)) (lf 32408981712))) (node (node (node (lf 51714693) (lf 13378667733366844) (lf 51714693) (lf 51714693)) (node (lf 13838863879) (lf 8458424870280208) (lf 13838863879) (lf 13838863879)) (node (lf 17062723127) (lf 33875359816) (lf 17062723127) (lf 17062723127)) (node (lf 108235) (lf 6274108103346196) (lf 108235) (lf 108235))) (node (node (lf 72205) (lf 198949) (lf 72205) (lf 72205)) (node (lf 84621) (lf 47737884) (lf 84621) (lf 84621)) (node (lf 13576213061) (lf 29967802382) (lf 13576213061) (lf 13576213061)) (node (lf 29150791) (lf 6909215659555876) (lf 29150791) (lf 29150791))) (node (node (lf 10884489741) (lf 215375) (lf 10884489741) (lf 10884489741)) (node (lf 32662972051) (lf 6767379195386920) (lf 32662972051) (lf 32662972051)) (node (lf 5984022775292528652) (lf 29980392496) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 123597) (lf 16795500060720) (lf 123597) (lf 123597))) (node (node (lf 5047131659050690568) (lf 13423695911976) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 16930540709014) (lf 8738942608244788) (lf 16930540709014) (lf 16930540709014)) (node (lf 124627) (lf 18268315656) (lf 124627) (lf 124627)) (lf 6705727369736931380))) (node (node (node (lf 52240007) (lf 17556546632894) (lf 52240007) (lf 52240007)) (node (lf 15828877659782) (lf 8736602387921944) (lf 15828877659782) (lf 15828877659782)) (node (lf 5733016363414871070) (lf 32267886676) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 66435789) (lf 13488899514388) (lf 66435789) (lf 66435789))) (node (node (lf 73231) (lf 203051) (lf 73231) (lf 73231)) (node (lf 14910510631) (lf 66123804) (lf 14910510631) (lf 14910510631)) (node (lf 60658375) (lf 15972888006676) (lf 60658375) (lf 60658375)) (node (lf 15194165801) (lf 6697285060158502) (lf 15194165801) (lf 15194165801))) (node (node (lf 4938833749578622995) (lf 215387) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8202250773) (lf 32256352296) (lf 8202250773) (lf 8202250773)) (node (lf 14919441935) (lf 29980392504) (lf 14919441935) (lf 14919441935)) (node (lf 32409243343) (lf 14318905096248) (lf 32409243343) (lf 32409243343))) (node (node (lf 16005659) (lf 16519569137736) (lf 16005659) (lf 16005659)) (node (lf 16257413685) (lf 8879680366084150) (lf 16257413685) (lf 16257413685)) (node (lf 45591) (lf 7331836686534664) (lf 45591) (lf 45591)) (lf 34021419701)))) (node (node (node (node (lf 9735) (lf 127609) (lf 9735) (lf 9735)) (node (lf 8139281) (lf 6133644954980368) (lf 8139281) (lf 8139281)) (node (lf 5660817894048289818) (lf 55617594) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 111193) (lf 7331287467587596) (lf 111193) (lf 111193))) (node (node (lf 22722974341) (lf 208131) (lf 22722974341) (lf 22722974341)) (node (lf 7663276553) (lf 27688737816) (lf 7663276553) (lf 7663276553)) (node (lf 17071677) (lf 18275393544) (lf 17071677) (lf 17071677)) (node (lf 124645) (lf 6274247689784356) (lf 124645) (lf 124645))) (node (node (lf 23529856651) (lf 202041) (lf 23529856651) (lf 23529856651)) (node (lf 16378768215182) (lf 8738252460682270) (lf 16378768215182) (lf 16378768215182)) (node (lf 28104298121) (lf 29974097958) (lf 28104298121) (lf 28104298121)) (node (lf 8742248285587656) (lf 12942094397482) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 28635902613) (lf 215971) (lf 28635902613) (lf 28635902613)) (node (lf 25414683285) (lf 7472304398303278) (lf 25414683285) (lf 25414683285)) (node (lf 10892384841) (lf 16795926849616) (lf 10892384841) (lf 10892384841)) (node (lf 29679185) (lf 8600956045414468) (lf 29679185) (lf 29679185)))) (node (node (node (lf 18092549) (lf 32831035) (lf 18092549) (lf 18092549)) (node (lf 10280715586651140) (lf 7050087903559696) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 50690741) (lf 34141699136) (lf 50690741) (lf 50690741)) (node (lf 42571) (lf 7330600541250574) (lf 42571) (lf 42571))) (node (node (lf 11286027) (lf 213273) (lf 11286027) (lf 11286027)) (node (lf 7931188747) (lf 13217510218780) (lf 7931188747) (lf 7931188747)) (node (lf 50691260) (lf 29967282188) (lf 50691260) (lf 50691260)) (node (lf 64344805) (lf 7330603494040612) (lf 64344805) (lf 64344805))) (node (node (lf 6581132813) (lf 211273) (lf 6581132813) (lf 6581132813)) (node (lf 10703754299202576) (lf 28495620126) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 20748875) (lf 16797527500842) (lf 20748875) (lf 20748875)) (node (lf 65918635) (lf 27938287664) (lf 65918635) (lf 65918635))) (node (node (lf 40185479) (lf 26210220048) (lf 40185479) (lf 40185479)) (node (lf 8470160935) (lf 8742240337846318) (lf 8470160935) (lf 8470160935)) (node (lf 28105347729) (lf 8174062599686152) (lf 28105347729) (lf 28105347729)) (lf 64874163))) (node (node (node (lf 6907426824589445) (lf 66448061) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 5299825684776764422) (lf 33860679696) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471211567) (lf 28507678796) (lf 8471211567) (lf 8471211567)) (node (lf 104091) (lf 7329639273875476) (lf 104091) (lf 104091))) (node (node (lf 10342375949) (lf 207141) (lf 10342375949) (lf 10342375949)) (node (lf 6589011495) (lf 25786610716) (lf 6589011495) (lf 6589011495)) (node (lf 28642218693) (lf 15352397864974) (lf 28642218693) (lf 28642218693)) (node (lf 61198023) (lf 6907841538446374) (lf 61198023) (lf 61198023))) (node (node (lf 21258769) (lf 212309) (lf 21258769) (lf 21258769)) (node (lf 32528492178) (lf 8456229068233768) (lf 32528492178) (lf 32528492178)) (node (lf 54893259) (lf 31197024304) (lf 54893259) (lf 54893259)) (node (lf 129741) (lf 15966836650034) (lf 129741) (lf 129741))) (node (node (lf 14863981684872) (lf 26218099758) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739122741) (lf 27696077876) (lf 8739122741) (lf 8739122741)) (node (lf 6128983214411523140) (lf 15961199501320) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 33484564181))) (node (node (node (lf 70153) (lf 33356353) (lf 70153) (lf 70153)) (node (lf 6587436581) (lf 24199063576) (lf 6587436581) (lf 6587436581)) (node (lf 25954180767) (lf 8954176305952852) (lf 25954180767) (lf 25954180767)) (node (lf 65119) (lf 8597238751192084) (lf 65119) (lf 65119))) (node (node (lf 10611334667) (lf 201009) (lf 10611334667) (lf 10611334667)) (node (lf 14910508559) (lf 8737290388000798) (lf 14910508559) (lf 14910508559)) (node (lf 8106588688450694) (lf 29973569572) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 6489413298765205544) (lf 13078997004326) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 47001235) (lf 200035) (lf 47001235) (lf 47001235)) (node (lf 15718443541) (lf 8742239532539944) (lf 15718443541) (lf 15718443541)) (node (lf 6020121941324106766) (lf 31197024312) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32409231023) (lf 16380765699128) (lf 32409231023) (lf 32409231023))) (node (node (lf 16005645) (lf 55674452) (lf 16005645) (lf 16005645)) (node (lf 16257413673) (lf 27696602166) (lf 16257413673) (lf 16257413673)) (node (lf 60951) (lf 9776968768524) (lf 60951) (lf 60951)) (lf 8883330578753716)))) (node (node (node (node (lf 75397) (lf 31773241) (lf 75397) (lf 75397)) (node (lf 17054233) (lf 8737288508952592) (lf 17054233) (lf 17054233)) (node (lf 8740173341) (lf 66649146) (lf 8740173341) (lf 8740173341)) (node (lf 31765065) (lf 8598062311177228) (lf 31765065) (lf 31765065))) (node (node (lf 27022140041) (lf 198925) (lf 27022140041) (lf 27022140041)) (node (lf 5335924987307509768) (lf 33325903896) (lf 5335924987307509768) (lf 5335924987307509768)) (node (lf 17071665) (lf 15349980363784) (lf 17071665) (lf 17071665)) (node (lf 118467) (lf 7329778860313636) (lf 118467) (lf 118467))) (node (node (lf 27824823943) (lf 219451) (lf 27824823943) (lf 27824823943)) (node (lf 6589010449) (lf 41448478) (lf 6589010449) (lf 6589010449)) (node (lf 31329718981) (lf 15352404156454) (lf 31329718981) (lf 31329718981)) (node (lf 8742248285573288) (lf 7331291494119466) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 14592728181394) (lf 211325) (lf 14592728181394) (lf 14592728181394)) (node (lf 12943601780884) (lf 8879679292342318) (lf 12943601780884) (lf 12943601780884)) (node (lf 10892382737) (lf 9638992943112) (lf 10892382737) (lf 10892382737)) (lf 29676081))) (node (node (node (lf 9710085) (lf 66976507) (lf 9710085) (lf 9710085)) (node (lf 47532677) (lf 7191375148781584) (lf 47532677) (lf 47532677)) (node (lf 33873296052) (lf 7262026287585352) (lf 33873296052) (lf 33873296052)) (node (lf 114397) (lf 16786641678350) (lf 114397) (lf 114397))) (node (node (lf 44898955) (lf 215325) (lf 44898955) (lf 44898955)) (node (lf 10492233332311050) (lf 24174422044) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 99004) (lf 15350786721804) (lf 99004) (lf 99004)) (node (lf 117445) (lf 15964957601828) (lf 117445) (lf 117445))) (node (node (lf 10876100105) (lf 218441) (lf 10876100105) (lf 10876100105)) (node (lf 7933290003) (lf 33327476766) (lf 7933290003) (lf 7933290003)) (node (lf 61710027) (lf 29977240624) (lf 61710027) (lf 61710027)) (node (lf 123627) (lf 13081949796400) (lf 123627) (lf 123627))) (node (node (lf 41758343) (lf 13424765463576) (lf 41758343) (lf 41758343)) (node (lf 5588619561984085014) (lf 24474840116) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 14390073069712) (lf 7329775102217224) (lf 14390073069712) (lf 14390073069712)) (lf 15733664309))) (node (node (node (lf 18616839) (lf 33349183) (lf 18616839) (lf 18616839)) (node (lf 24606232199) (lf 12527360030744) (lf 24606232199) (lf 24606232199)) (node (lf 17062196783) (lf 34144844876) (lf 17062196783) (lf 17062196783)) (node (lf 24422989) (lf 6626089265810452) (lf 24422989) (lf 24422989))) (node (node (lf 9434638161548292) (lf 202023) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 8468586023) (lf 14594320924700) (lf 8468586023) (lf 8468586023)) (node (lf 8036632260609156) (lf 15346493835284) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770855) (lf 12941557522470) (lf 62770855) (lf 62770855))) (node (node (lf 28089588361) (lf 221525) (lf 28089588361) (lf 28089588361)) (node (lf 7664330261) (lf 44069928) (lf 7664330261) (lf 7664330261)) (node (lf 58041037) (lf 12943174170674) (lf 58041037) (lf 58041037)) (node (lf 17075330607) (lf 7331292567861298) (lf 17075330607) (lf 17075330607))) (node (node (lf 29031213192) (lf 51211318) (lf 29031213192) (lf 29031213192)) (node (lf 8739122729) (lf 33870116916) (lf 8739122729) (lf 8739122729)) (node (lf 32941386389) (lf 14311925772296) (lf 32941386389) (lf 32941386389)) (lf 34022484709))) (node (node (node (lf 9808654857) (lf 32830065) (lf 9808654857) (lf 9808654857)) (node (lf 7663276583) (lf 24467500056) (lf 7663276583) (lf 7663276583)) (node (lf 34275684015) (lf 33887942776) (lf 34275684015) (lf 34275684015)) (node (lf 114335) (lf 16787446984724) (lf 114335) (lf 114335))) (node (node (lf 10615537167) (lf 211253) (lf 10615537167) (lf 10615537167)) (node (lf 25681548967) (lf 6767377853209630) (lf 25681548967) (lf 25681548967)) (node (lf 10890807817) (lf 14525085546532) (lf 10890807817) (lf 10890807817)) (node (lf 32407670441) (lf 6697972254930982) (lf 32407670441) (lf 32407670441))) (node (node (lf 11415071251) (lf 207209) (lf 11415071251) (lf 11415071251)) (node (lf 15717386773) (lf 6767792317556782) (lf 15717386773) (lf 15717386773)) (node (lf 32132931275) (lf 15350799304764) (lf 32132931275) (lf 32132931275)) (node (lf 34288291503) (lf 16795500060728) (lf 34288291503) (lf 34288291503))) (node (node (lf 5155429569463331854) (lf 65073219) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5624718865320142888) (lf 33870641206) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 111303) (lf 10189285632012) (lf 111303) (lf 111303)) (lf 31780407)))) (node (node (node (node (lf 99975) (lf 17144231350488) (lf 99975) (lf 99975)) (node (lf 20003) (lf 8456225847008272) (lf 20003) (lf 20003)) (node (lf 16793237021) (lf 27699223616) (lf 16793237021) (lf 16793237021)) (node (lf 65385173) (lf 6626088460504078) (lf 65385173) (lf 65385173))) (node (node (lf 7048438653193348) (lf 206093) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 31317118601) (lf 41434140) (lf 31317118601) (lf 31317118601)) (node (lf 17070641) (lf 16797518587912) (lf 17070641) (lf 17070641)) (node (lf 16661580728514) (lf 22026412068) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 7258857692533894) (lf 205117) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 15179472401) (lf 25811255326) (lf 15179472401) (lf 15179472401)) (node (lf 31329718921) (lf 29975142442) (lf 31329718921) (lf 31329718921)) (node (lf 29152811) (lf 23905461296) (lf 29152811) (lf 29152811))) (node (node (lf 77335) (lf 219517) (lf 77335) (lf 77335)) (node (lf 93751) (lf 27694505006) (lf 93751) (lf 93751)) (node (lf 15187876369) (lf 6624438387743752) (lf 15187876369) (lf 15187876369)) (lf 63299305))) (node (node (node (lf 39129733) (lf 66975467) (lf 39129733) (lf 39129733)) (node (lf 7394316839) (lf 7262018771392528) (lf 7394316839) (lf 7394316839)) (node (lf 8740697631) (lf 8458432386473032) (lf 8740697631) (lf 8740697631)) (node (lf 113307) (lf 8175712672446478) (lf 113307) (lf 113307))) (node (node (lf 53288587) (lf 213279) (lf 53288587) (lf 53288587)) (node (lf 96939) (lf 24442858524) (lf 96939) (lf 96939)) (node (lf 102083) (lf 16797519636492) (lf 102083) (lf 102083)) (node (lf 60132005) (lf 7331290688813092) (lf 60132005) (lf 60132005))) (node (node (lf 6581131785) (lf 216397) (lf 6581131785) (lf 6581131785)) (node (lf 5516420955041973266) (lf 8883525435584542) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 10891859469) (lf 25254721584) (lf 10891859469) (lf 10891859469)) (node (lf 63294157) (lf 16380497262640) (lf 63294157) (lf 63294157))) (node (node (lf 78361) (lf 34332) (lf 78361) (lf 78361)) (node (lf 25683644055) (lf 17066620908596) (lf 25683644055) (lf 25683644055)) (node (lf 43603) (lf 6696731277808648) (lf 43603) (lf 43603)) (lf 16271067733))) (node (node (node (lf 43848327) (lf 34290392767) (lf 43848327) (lf 43848327)) (node (lf 31050256007) (lf 6344065068055576) (lf 31050256007) (lf 31050256007)) (node (lf 17062194719) (lf 33340059726) (lf 17062194719) (lf 17062194719)) (node (lf 24418845) (lf 12251944214548) (lf 24418845) (lf 24418845))) (node (node (lf 38083205) (lf 216361) (lf 38083205) (lf 38083205)) (node (lf 14914708015) (lf 54041628) (lf 14914708015) (lf 14914708015)) (node (lf 27038279) (lf 29969379348) (lf 27038279) (lf 27038279)) (node (lf 119401) (lf 15965226033190) (lf 119401) (lf 119401))) (node (node (lf 27955371144) (lf 218455) (lf 27955371144) (lf 27955371144)) (node (lf 7126927893) (lf 26887622696) (lf 7126927893) (lf 7126927893)) (node (lf 58038925) (lf 14317566861362) (lf 58038925) (lf 58038925)) (node (lf 6597710796860988462) (lf 8176267260102706) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 41760403) (lf 50366016) (lf 41760403) (lf 41760403)) (node (lf 16255315497) (lf 17066889344054) (lf 16255315497) (lf 16255315497)) (node (lf 8600134121530516) (lf 8175711867140104) (lf 8600134121530516) (lf 8600134121530516)) (lf 33484556981))) (node (node (node (lf 4758337233298133508) (lf 199555) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14107824679) (lf 17062862812184) (lf 14107824679) (lf 14107824679)) (node (lf 17480567057582) (lf 8954181137791096) (lf 17480567057582) (lf 17480567057582)) (node (lf 51747) (lf 8386957150813204) (lf 51747) (lf 51747))) (node (node (lf 23526186635) (lf 220469) (lf 23526186635) (lf 23526186635)) (node (lf 32128196267) (lf 8948808938970142) (lf 32128196267) (lf 32128196267)) (node (lf 5912387943877872708) (lf 14527769911332) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407669449) (lf 8386822127777830) (lf 32407669449) (lf 32407669449))) (node (node (lf 11422413333) (lf 209263) (lf 11422413333) (lf 11422413333)) (node (lf 5552520258378024980) (lf 8738254608165934) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 32132404879) (lf 15972898492476) (lf 32132404879) (lf 32132404879)) (node (lf 8953355324476590) (lf 8386962519522364) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 15277104901262) (lf 17349571573872) (lf 15277104901262) (lf 15277104901262)) (node (lf 8202774059) (lf 16518473613370) (lf 8202774059) (lf 8202774059)) (node (lf 108183) (lf 6696456936770572) (lf 108183) (lf 108183)) (lf 66974455))))) (node (node (node (node (node (lf 5637) (lf 66973415) (lf 5637) (lf 5637)) (node (lf 8141337) (lf 16512031143952) (lf 8141337) (lf 8141337)) (node (lf 5658706694147429402) (lf 53516346) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 102039) (lf 16786373242892) (lf 102039) (lf 102039))) (node (node (lf 20573393541) (lf 204035) (lf 20573393541) (lf 20573393541)) (node (lf 7661177353) (lf 8738938850148376) (lf 7661177353) (lf 7661177353)) (node (lf 98881) (lf 15346490689544) (lf 98881) (lf 98881)) (node (lf 6381115388755739682) (lf 8600949602963476) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 23529857679) (lf 219447) (lf 23529857679) (lf 23529857679)) (node (lf 32128196239) (lf 12528166399006) (lf 32128196239) (lf 32128196239)) (node (lf 31325523653) (lf 15347303863334) (lf 31325523653) (lf 31325523653)) (node (lf 33483510441) (lf 13491852304426) (lf 33483510441) (lf 33483510441))) (node (node (lf 28628560531) (lf 203659) (lf 28628560531) (lf 28628560531)) (node (lf 24340417173) (lf 17478134035502) (lf 24340417173) (lf 24340417173)) (node (lf 8389164252630158) (lf 16385215880254) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 123505) (lf 8388199470112828) (lf 123505) (lf 123505)))) (node (node (node (lf 68101) (lf 33484296408) (lf 68101) (lf 68101)) (node (lf 10280715587439138) (lf 12526287350800) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 11122667829094428) (lf 32262643776) (lf 11122667829094428) (lf 11122667829094428)) (node (lf 47691) (lf 12938336296974) (lf 47691) (lf 47691))) (node (node (lf 3938827) (lf 220435) (lf 3938827) (lf 3938827)) (node (lf 31182900360) (lf 17065010286620) (lf 31182900360) (lf 31182900360)) (node (lf 33337) (lf 15347297047564) (lf 33337) (lf 33337)) (node (lf 30722597) (lf 12254093272100) (lf 30722597) (lf 30722597))) (node (node (lf 74257) (lf 198981) (lf 74257) (lf 74257)) (node (lf 10700453750263824) (lf 8739764289181726) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 8177645701663880) (lf 15352405205034) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65920747) (lf 16791473513520) (lf 65920747) (lf 65920747))) (node (node (lf 14429703) (lf 217471) (lf 14429703) (lf 14429703)) (node (lf 8470687271) (lf 33331671086) (lf 8470687271) (lf 8470687271)) (node (lf 32401366729) (lf 11288262494216) (lf 32401366729) (lf 32401366729)) (lf 124531))) (node (node (node (lf 43330181) (lf 66451189) (lf 43330181) (lf 43330181)) (node (lf 5298136284355380230) (lf 28491950096) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740691487) (lf 34143796296) (lf 8740691487) (lf 8740691487)) (node (lf 128723) (lf 11289873106964) (lf 128723) (lf 128723))) (node (node (lf 3896777227) (lf 199973) (lf 3896777227) (lf 3896777227)) (node (lf 96909) (lf 16517131430940) (lf 96909) (lf 96909)) (node (lf 10353936901) (lf 29967806478) (lf 10353936901) (lf 10353936901)) (node (lf 29150759) (lf 8598065532402724) (lf 29150759) (lf 29150759))) (node (node (lf 12853769) (lf 216399) (lf 12853769) (lf 12853769)) (node (lf 24474904210) (lf 7048854174194728) (lf 24474904210) (lf 24474904210)) (node (lf 11686719445829644) (lf 28371355696) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 66439885) (lf 12943168139314) (lf 66439885) (lf 66439885))) (node (node (lf 20574972553) (lf 13426111840296) (lf 20574972553) (lf 20574972553)) (node (lf 16929599868054) (lf 8879680097648692) (lf 16929599868054) (lf 16929599868054)) (node (lf 108179) (lf 12937530990600) (lf 108179) (lf 108179)) (lf 6705727163172169780))) (node (node (node (lf 43855495) (lf 8989227831901374) (lf 43855495) (lf 43855495)) (node (lf 15829951401606) (lf 6415121007530008) (lf 15829951401606) (lf 15829951401606)) (node (lf 25954184879) (lf 33341632596) (lf 25954184879) (lf 25954184879)) (node (lf 33880910028) (lf 12251945788436) (lf 33880910028) (lf 33880910028))) (node (node (lf 6316368399) (lf 207147) (lf 6316368399) (lf 6316368399)) (node (lf 14914706987) (lf 66649116) (lf 14914706987) (lf 14914706987)) (node (lf 52792967) (lf 15346766466084) (lf 52792967) (lf 52792967)) (node (lf 16267907625) (lf 7330603762476070) (lf 16267907625) (lf 16267907625))) (node (node (lf 39660179) (lf 218459) (lf 39660179) (lf 39660179)) (node (lf 15719494197) (lf 33330098216) (lf 15719494197) (lf 15719494197)) (node (lf 10622897679) (lf 26328467512) (lf 10622897679) (lf 10622897679)) (node (lf 32409243311) (lf 15968178829368) (lf 32409243311) (lf 32409243311))) (node (node (lf 8194897421) (lf 53577292) (lf 8194897421) (lf 8194897421)) (node (lf 7664325145) (lf 8950049110786102) (lf 7664325145) (lf 7664325145)) (node (lf 42567) (lf 8177086256685064) (lf 42567) (lf 42567)) (lf 8883537143515348)))) (node (node (node (node (lf 4650039322884967428) (lf 31779433) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 17055257) (lf 6766963657297936) (lf 17055257) (lf 17055257)) (node (lf 5660817756472759322) (lf 62971962) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 23374409) (lf 8175712404011020) (lf 23374409) (lf 23374409))) (node (node (lf 27017941637) (lf 200969) (lf 27017941637) (lf 27017941637)) (node (lf 14107828777) (lf 28494047256) (lf 14107828777) (lf 14107828777)) (node (lf 8740696625) (lf 29966229512) (lf 8740696625) (lf 8740696625)) (node (lf 117443) (lf 11429459545124) (lf 117443) (lf 117443))) (node (node (lf 27824823947) (lf 210235) (lf 27824823947) (lf 27824823947)) (node (lf 16380782793870) (lf 8949358694788126) (lf 16380782793870) (lf 16380782793870)) (node (lf 31325523593) (lf 15349719791654) (lf 31325523593) (lf 31325523593)) (node (lf 8742248285587624) (lf 16378081341482) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 28635900549) (lf 217465) (lf 28635900549) (lf 28635900549)) (node (lf 32932981413) (lf 25815449646) (lf 32932981413) (lf 32932981413)) (node (lf 15187877453) (lf 16386432490600) (lf 15187877453) (lf 15187877453)) (lf 29679153))) (node (node (node (lf 5511685) (lf 33355323) (lf 5511685) (lf 5511685)) (node (lf 47534757) (lf 25807585296) (lf 47534757) (lf 47534757)) (node (lf 34007775925) (lf 8742242753765440) (lf 34007775925) (lf 34007775925)) (node (lf 63059) (lf 8386131711779854) (lf 63059) (lf 63059))) (node (node (lf 19682827) (lf 217369) (lf 19682827) (lf 19682827)) (node (lf 14376785419) (lf 45636636) (lf 14376785419) (lf 14376785419)) (node (lf 50691260) (lf 15349712975884) (lf 50691260) (lf 50691260)) (node (lf 61196997) (lf 8597240898675748) (lf 61196997) (lf 61196997))) (node (node (lf 10876100109) (lf 213321) (lf 10876100109) (lf 10876100109)) (node (lf 10703754299199504) (lf 8740314044999710) (lf 10703754299199504) (lf 10703754299199504)) (node (lf 28088907) (lf 23912539184) (lf 28088907) (lf 28088907)) (node (lf 61707947) (lf 31165804592) (lf 61707947) (lf 61707947))) (node (node (lf 48050839) (lf 51191824) (lf 48050839) (lf 48050839)) (node (lf 5586648824694721558) (lf 8882977827250222) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32401365649) (lf 11425699351560) (lf 32401365649) (lf 32401365649)) (lf 65922739))) (node (node (node (lf 69127) (lf 66435773) (lf 69127) (lf 69127)) (node (lf 24607806119) (lf 34129116176) (lf 24607806119) (lf 24607806119)) (node (lf 8471211551) (lf 32265789516) (lf 8471211551) (lf 8471211551)) (node (lf 128667) (lf 8596276678510612) (lf 128667) (lf 128667))) (node (node (lf 10342373893) (lf 208165) (lf 10342373893) (lf 10342373893)) (node (lf 8468586027) (lf 29724) (lf 8468586027) (lf 8468586027)) (node (lf 8036632798268098) (lf 15972886433806) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61197991) (lf 8385585177187366) (lf 61197991) (lf 61197991))) (node (node (lf 19499129481) (lf 214357) (lf 19499129481) (lf 19499129481)) (node (lf 92725) (lf 8948810281147432) (lf 92725) (lf 92725)) (node (lf 53843653) (lf 32002333744) (lf 53843653) (lf 53843653)) (node (lf 17349581850828) (lf 16379155083314) (lf 17349581850828) (lf 17349581850828))) (node (node (lf 29031214228) (lf 51207214) (lf 29031214228) (lf 29031214228)) (node (lf 7664855593) (lf 28501387316) (lf 7664855593) (lf 7664855593)) (node (lf 6128138514200037396) (lf 16373517934600) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33484564149))) (node (node (node (lf 9808646661) (lf 33354353) (lf 9808646661) (lf 9808646661)) (node (lf 7661178405) (lf 8738114216421400) (lf 7661178405) (lf 7661178405)) (node (lf 34276212399) (lf 33348972656) (lf 34276212399) (lf 34276212399)) (node (lf 48671) (lf 12939141607444) (lf 48671) (lf 48671))) (node (node (lf 10615528971) (lf 203057) (lf 10615528971) (lf 10615528971)) (node (lf 14914706959) (lf 8878027877404702) (lf 14914706959) (lf 14914706959)) (node (lf 102985) (lf 15348377084964) (lf 102985) (lf 102985)) (node (lf 6489413298764681256) (lf 14315952304166) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 47003283) (lf 207203) (lf 47003283) (lf 47003283)) (node (lf 8201194005) (lf 8954170400372776) (lf 8201194005) (lf 8201194005)) (node (lf 6020685853485732878) (lf 32002333752) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288293583) (lf 16793084132408) (lf 34288293583) (lf 34288293583))) (node (node (lf 8194894349) (lf 16521179750484) (lf 8194894349) (lf 8194894349)) (node (lf 16257413657) (lf 28501911606) (lf 16257413657) (lf 16257413657)) (node (lf 6165082517612825622) (lf 6624438924614668) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 8883537139837108)))) (node (node (node (node (lf 99973) (lf 6777679273082794040) (lf 99973) (lf 99973)) (node (lf 17054225) (lf 6345163505949712) (lf 17054225) (lf 17054225)) (node (lf 16794286651) (lf 26893914176) (lf 16794286651) (lf 16794286651)) (node (lf 23368217) (lf 10189554067470) (lf 23368217) (lf 23368217))) (node (node (lf 27022144137) (lf 199949) (lf 27022144137) (lf 27022144137)) (node (lf 5335924988247821320) (lf 33862776856) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 33343) (lf 15352396292104) (lf 33343) (lf 33343)) (node (lf 124651) (lf 8174203796737060) (lf 124651) (lf 124651))) (node (node (lf 27829018247) (lf 220475) (lf 27829018247) (lf 27829018247)) (node (lf 15179472425) (lf 17063668118558) (lf 15179472425) (lf 15179472425)) (node (lf 31325522569) (lf 15972892725286) (lf 31325522569) (lf 31325522569)) (node (lf 8742248285049000) (lf 8175716430542890) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 7471476828873860) (lf 212349) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 16792832795812) (lf 8950048037044270) (lf 16792832795812) (lf 16792832795812)) (node (lf 15187877393) (lf 6624300948789256) (lf 15187877393) (lf 15187877393)) (lf 15194169905))) (node (node (node (lf 18098693) (lf 66451187) (lf 18098693) (lf 18098693)) (node (lf 60123813) (lf 7261743893483536) (lf 60123813) (lf 60123813)) (node (lf 97855) (lf 27432884296) (lf 97855) (lf 97855)) (node (lf 113363) (lf 6697969033705486) (lf 113363) (lf 113363))) (node (node (lf 53287563) (lf 218397) (lf 53287563) (lf 53287563)) (node (lf 45962891) (lf 47212572) (lf 45962891) (lf 45962891)) (node (lf 35395) (lf 15352397340684) (lf 35395) (lf 35395)) (node (lf 117413) (lf 16789594468388) (lf 117413) (lf 117413))) (node (node (lf 12853775) (lf 209227) (lf 12853775) (lf 12853775)) (node (lf 15450533427) (lf 33864349726) (lf 15450533427) (lf 15450533427)) (node (lf 54367883) (lf 21786672) (lf 54367883) (lf 54367883)) (node (lf 66442957) (lf 13494268229680) (lf 66442957) (lf 66442957))) (node (node (lf 48053911) (lf 51195928) (lf 48053911) (lf 48053911)) (node (lf 5588619561848556566) (lf 8738255413472308) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 16520780028048) (lf 8174200038640648) (lf 16520780028048) (lf 16520780028048)) (lf 16808995429))) (node (node (node (lf 10231303) (lf 6885977045520137278) (lf 10231303) (lf 10231303)) (node (lf 31052354215) (lf 13214557419544) (lf 31052354215) (lf 31052354215)) (node (lf 17062196767) (lf 8883531609600076) (lf 17062196767) (lf 17062196767)) (node (lf 32815701) (lf 6696458010512404) (lf 32815701) (lf 32815701))) (node (node (lf 38083211) (lf 207143) (lf 38083211) (lf 38083211)) (node (lf 6589009423) (lf 50364444) (lf 6589009423) (lf 6589009423)) (node (lf 8036632797480068) (lf 15347299144724) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64868007) (lf 13078997000230) (lf 64868007) (lf 64868007))) (node (node (lf 19498866824) (lf 210263) (lf 19498866824) (lf 19498866824)) (node (lf 15718443571) (lf 25813876776) (lf 15718443571) (lf 15718443571)) (node (lf 54893197) (lf 12943177316402) (lf 54893197) (lf 54893197)) (node (lf 15195741743) (lf 8386823738390578) (lf 15195741743) (lf 15195741743))) (node (node (lf 8141339) (lf 26222821434) (lf 8141339) (lf 8141339)) (node (lf 8739122713) (lf 34138553396) (lf 8739122713) (lf 8739122713)) (node (lf 32939281045) (lf 15961199505416) (lf 32939281045) (lf 32939281045)) (lf 34022484693))) (node (node (node (lf 4757210232804084740) (lf 32830017) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 6587436553) (lf 8738251655375896) (lf 6587436553) (lf 6587436553)) (node (lf 34275683999) (lf 34156379256) (lf 34275683999) (lf 34275683999)) (node (lf 52837) (lf 6909076073117716) (lf 52837) (lf 52837))) (node (node (lf 4865508142411944966) (lf 212277) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23533014671) (lf 23395327006) (lf 23533014671) (lf 23533014671)) (node (lf 14116229701) (lf 15349719267364) (lf 14116229701) (lf 14116229701)) (node (lf 33481412297) (lf 6909078489036838) (lf 33481412297) (lf 33481412297))) (node (node (lf 7121154581) (lf 209257) (lf 7121154581) (lf 7121154581)) (node (lf 5550549658663143444) (lf 24204830766) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 32132931271) (lf 14527776202812) (lf 32132931271) (lf 32132931271)) (node (lf 32138698415) (lf 16798721298488) (lf 32138698415) (lf 32138698415))) (node (node (lf 21381328527) (lf 65111672) (lf 21381328527) (lf 21381328527)) (node (lf 5624718865319612440) (lf 34139077686) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 126681) (lf 6625950753114124) (lf 126681) (lf 126681)) (lf 33353271)))) (node (node (node (node (lf 75403) (lf 33484826856) (lf 75403) (lf 75403)) (node (lf 22051) (lf 8737700825816080) (lf 22051) (lf 22051)) (node (lf 8740170269) (lf 8951012525644864) (lf 8740170269) (lf 8740170269)) (node (lf 56994457) (lf 8385307078052878) (lf 56994457) (lf 56994457))) (node (node (lf 7048439726935172) (lf 197903) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 31317117577) (lf 17063668104220) (lf 31317117577) (lf 31317117577)) (node (lf 17070641) (lf 15343538936844) (lf 17070641) (lf 17070641)) (node (lf 117349) (lf 12941289087012) (lf 117349) (lf 117349))) (node (node (lf 7259957204161670) (lf 197951) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8737018385) (lf 8457464676646942) (lf 8737018385) (lf 8737018385)) (node (lf 8177645701663940) (lf 29975146538) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 122603) (lf 12943168136240) (lf 122603) (lf 122603))) (node (node (lf 8139287) (lf 210303) (lf 8139287) (lf 8139287)) (node (lf 8470687283) (lf 8458428896812078) (lf 8470687283) (lf 8470687283)) (node (lf 15187874321) (lf 7328125834763272) (lf 15187874321) (lf 15187874321)) (lf 63299281))) (node (node (node (lf 43324037) (lf 129661) (lf 43324037) (lf 43324037)) (node (lf 13838864935) (lf 27418204176) (lf 13838864935) (lf 13838864935)) (node (lf 17062723131) (lf 28506630216) (lf 17062723131) (lf 17062723131)) (node (lf 114379) (lf 8386818906552334) (lf 114379) (lf 114379))) (node (node (lf 44906123) (lf 215327) (lf 44906123) (lf 44906123)) (node (lf 87693) (lf 13218583964700) (lf 87693) (lf 87693)) (node (lf 104131) (lf 15346492262414) (lf 104131) (lf 104131)) (node (lf 118375) (lf 8175715625236516) (lf 118375) (lf 118375))) (node (node (lf 10876099081) (lf 218445) (lf 10876099081) (lf 10876099081)) (node (lf 24609384083) (lf 6345166727175208) (lf 24609384083) (lf 24609384083)) (node (lf 10354461197) (lf 28369254448) (lf 10354461197) (lf 10354461197)) (node (lf 123621) (lf 16792815695920) (lf 123621) (lf 123621))) (node (node (lf 6564361) (lf 99868) (lf 6564361) (lf 6564361)) (node (lf 33201942183) (lf 7472305203609652) (lf 33201942183) (lf 33201942183)) (node (lf 42515) (lf 7330049980126216) (lf 42515) (lf 42515)) (lf 16271059509))) (node (node (node (lf 52236935) (lf 17557085609182) (lf 52236935) (lf 52236935)) (node (lf 31052353159) (lf 6414433812757528) (lf 31052353159) (lf 31052353159)) (node (lf 17062190623) (lf 33876932686) (lf 17062190623) (lf 17062190623)) (node (lf 32815645) (lf 19878928404) (lf 32815645) (lf 32815645))) (node (node (lf 27552717445) (lf 219433) (lf 27552717445) (lf 27552717445)) (node (lf 14911036943) (lf 55617564) (lf 14911036943) (lf 14911036943)) (node (lf 19172871) (lf 15349983509524) (lf 19172871) (lf 19172871)) (node (lf 16270021221) (lf 16377544466470) (lf 16270021221) (lf 16270021221))) (node (node (lf 27955370120) (lf 221527) (lf 27955370120) (lf 27955370120)) (node (lf 15717393957) (lf 27424495656) (lf 15717393957) (lf 15717393957)) (node (lf 7754883078391948) (lf 16385212734514) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 34288819947) (lf 8600953629495346) (lf 34288819947) (lf 34288819947))) (node (node (lf 41760395) (lf 51216448) (lf 41760395) (lf 41760395)) (node (lf 16255315481) (lf 17479207777334) (lf 16255315481) (lf 16255315481)) (node (lf 8599858840176788) (lf 8386818101245960) (lf 8599858840176788) (lf 8599858840176788)) (lf 33484548789))) (node (node (node (lf 20573393543) (lf 199939) (lf 20573393543) (lf 20573393543)) (node (lf 14103629321) (lf 17337741767704) (lf 14103629321) (lf 14103629321)) (node (lf 17480567057566) (lf 15343269451784) (lf 17480567057566) (lf 17480567057566)) (node (lf 54887) (lf 8598063384919060) (lf 54887) (lf 54887))) (node (node (lf 27821153931) (lf 210231) (lf 27821153931) (lf 27821153931)) (node (lf 32123999887) (lf 6415946446563358) (lf 32123999887) (lf 32123999887)) (node (lf 5911824443228325896) (lf 15352403632164) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 32407669417) (lf 8597928361883686) (lf 32407669417) (lf 32407669417))) (node (node (lf 11422415381) (lf 216433) (lf 11422415381) (lf 11422415381)) (node (lf 5552520258781464596) (lf 8949360842271790) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 32132402831) (lf 16385215355964) (lf 32132402831) (lf 32132402831)) (node (lf 8460704723606702) (lf 7331843665856572) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 15281266963606) (lf 6765864145661968) (lf 15281266963606) (lf 15281266963606)) (node (lf 16524801587) (lf 17068231524410) (lf 16524801587) (lf 16524801587)) (node (lf 114375) (lf 6626363069977612) (lf 114375) (lf 114375)) (lf 65400551))))) (node (node (node (node (node (lf 9733) (lf 66973367) (lf 9733) (lf 9733)) (node (lf 8141329) (lf 6766276462525456) (lf 8141329) (lf 8141329)) (node (lf 5660817894048293930) (lf 54041658) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126615) (lf 6697968765270028) (lf 126615) (lf 126615))) (node (node (lf 22720877189) (lf 205711) (lf 22720877189) (lf 22720877189)) (node (lf 14107824677) (lf 26883428376) (lf 14107824677) (lf 14107824677)) (node (lf 8740698681) (lf 15346759126024) (lf 8740698681) (lf 8740698681)) (node (lf 118501) (lf 5992772710976548) (lf 118501) (lf 118501))) (node (node (lf 27824824975) (lf 198969) (lf 27824824975) (lf 27824824975)) (node (lf 13080233331854) (lf 6767927609027614) (lf 13080233331854) (lf 13080233331854)) (node (lf 27030030985) (lf 29974093862) (lf 27030030985) (lf 27030030985)) (node (lf 32407655081) (lf 6626916852327466) (lf 32407655081) (lf 32407655081))) (node (node (lf 24333593221) (lf 211321) (lf 24333593221) (lf 24333593221)) (node (lf 32930883237) (lf 7050091930091566) (lf 32930883237) (lf 32930883237)) (node (lf 8389164117101710) (lf 16797534316612) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 29679209) (lf 8389848737566780) (lf 29679209) (lf 29679209)))) (node (node (node (lf 3412485) (lf 128635) (lf 3412485) (lf 3412485)) (node (lf 10280713976038404) (lf 24465402896) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 11126791401141300) (lf 33336389696) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 63069) (lf 16786641674254) (lf 63069) (lf 63069))) (node (node (lf 11278859) (lf 205077) (lf 11278859) (lf 11278859)) (node (lf 31182899336) (lf 12530312829980) (lf 31182899336) (lf 31182899336)) (node (lf 33329) (lf 29967278092) (lf 33329) (lf 33329)) (node (lf 26511909) (lf 6626916047021092) (lf 26511909) (lf 26511909))) (node (node (lf 2285640201) (lf 206149) (lf 2285640201) (lf 2285640201)) (node (lf 10703754299202600) (lf 27690310686) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 8177645701662856) (lf 15972893773866) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772939) (lf 25248690224) (lf 62772939) (lf 62772939))) (node (node (lf 40185491) (lf 219519) (lf 40185491) (lf 40185491)) (node (lf 7664848407) (lf 33868544046) (lf 7664848407) (lf 7664848407)) (node (lf 28105872017) (lf 6625950216243208) (lf 28105872017) (lf 28105872017)) (lf 30729779))) (node (node (node (lf 51718789) (lf 66451133) (lf 51718789) (lf 51718789)) (node (lf 5299825684777029154) (lf 32250060816) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17062723119) (lf 27702369356) (lf 17062723119) (lf 17062723119)) (node (lf 108187) (lf 6625951826855956) (lf 108187) (lf 108187))) (node (node (lf 10342373899) (lf 202021) (lf 10342373899) (lf 10342373899)) (node (lf 25277581452) (lf 17066889341980) (lf 25277581452) (lf 25277581452)) (node (lf 5840188786643076100) (lf 15349713500174) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62771943) (lf 8599302482993188) (lf 62771943) (lf 62771943))) (node (node (lf 21242377) (lf 221519) (lf 21242377) (lf 21242377)) (node (lf 32528492723) (lf 7259960408300584) (lf 32528492723) (lf 32528492723)) (node (lf 11687544482993164) (lf 29981968432) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 129765) (lf 13080607617074) (lf 129765) (lf 129765))) (node (node (lf 29165431433) (lf 51204136) (lf 29165431433) (lf 29165431433)) (node (lf 16930540702870) (lf 26890768436) (lf 16930540702870) (lf 16930540702870)) (node (lf 109141) (lf 13074970468360) (lf 109141) (lf 109141)) (lf 6705727369733253172))) (node (node (node (lf 52252295) (lf 33356409) (lf 52252295) (lf 52252295)) (node (lf 15829952974470) (lf 22588444696) (lf 15829952974470) (lf 15829952974470)) (node (lf 25954184863) (lf 33878505556) (lf 25954184863) (lf 25954184863)) (node (lf 114271) (lf 6697282644239380) (lf 114271) (lf 114271))) (node (node (lf 10611335695) (lf 216367) (lf 10611335695) (lf 10611335695)) (node (lf 14910510607) (lf 17350626701340) (lf 14910510607) (lf 14910510607)) (node (lf 60661447) (lf 15347303339044) (lf 60661447) (lf 60661447)) (node (lf 6489413298765219880) (lf 8386134933005350) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 40708755) (lf 207763) (lf 40708755) (lf 40708755)) (node (lf 7664323093) (lf 33866971176) (lf 7664323093) (lf 7664323093)) (node (lf 14918915599) (lf 28371355704) (lf 14918915599) (lf 14918915599)) (node (lf 34288819919) (lf 16380497262648) (lf 34288819919) (lf 34288819919))) (node (node (lf 7612941) (lf 16520106008652) (lf 7612941) (lf 7612941)) (node (lf 16255314473) (lf 26891292726) (lf 16255314473) (lf 16255314473)) (node (lf 60999) (lf 8388192490790920) (lf 60999) (lf 60999)) (lf 8883537143515316)))) (node (node (node (node (lf 69253) (lf 31779385) (lf 69253) (lf 69253)) (node (lf 17055249) (lf 22586347536) (lf 17055249) (lf 17055249)) (node (lf 96829) (lf 65073210) (lf 96829) (lf 96829)) (node (lf 31765077) (lf 8386818638116876) (lf 31765077) (lf 31765077))) (node (node (lf 22722978441) (lf 201993) (lf 22722978441) (lf 22722978441)) (node (lf 14105727497) (lf 8740313239693336) (lf 14105727497) (lf 14105727497)) (node (lf 17071673) (lf 29966233608) (lf 17071673) (lf 17071673)) (node (lf 120551) (lf 6626091413294116) (lf 120551) (lf 120551))) (node (node (lf 27829018251) (lf 212283) (lf 27829018251) (lf 27829018251)) (node (lf 16380782791822) (lf 13215362741278) (lf 16380782791822) (lf 16380782791822)) (node (lf 31327621829) (lf 15349988228134) (lf 31327621829) (lf 31327621829)) (node (lf 8460291869348008) (lf 6697972791801898) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 12389946041476) (lf 199555) (lf 12389946041476) (lf 12389946041476)) (node (lf 32932981397) (lf 8457466824130606) (lf 32932981397) (lf 32932981397)) (node (lf 10892384785) (lf 16798749354088) (lf 10892384785) (lf 10892384785)) (lf 15195742769))) (node (node (node (lf 9705989) (lf 32302651) (lf 9705989) (lf 9705989)) (node (lf 44386949) (lf 8457462797598736) (lf 44386949) (lf 44386949)) (node (lf 66421437) (lf 8953348987871296) (lf 66421437) (lf 66421437)) (node (lf 63003) (lf 12938336301070) (lf 63003) (lf 63003))) (node (node (lf 37558923) (lf 218393) (lf 37558923) (lf 37558923)) (node (lf 10488934797427722) (lf 16516057685020) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 50691260) (lf 14525347691532) (lf 50691260) (lf 50691260)) (node (lf 61196965) (lf 12941289091108) (lf 61196965) (lf 61196965))) (node (node (lf 4464137) (lf 214345) (lf 4464137) (lf 4464137)) (node (lf 91699) (lf 8881051534403614) (lf 91699) (lf 91699)) (node (lf 5948486421909898250) (lf 28366627888) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 66446059) (lf 31972683824) (lf 66446059) (lf 66446059))) (node (node (lf 41758355) (lf 13421544225816) (lf 41758355) (lf 41758355)) (node (lf 5588619561984091174) (lf 8953346571952174) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32401363601) (lf 11425701448712) (lf 32401363601) (lf 32401363601)) (lf 8813030826419378))) (node (node (node (lf 3936775) (lf 17419646122172) (lf 3936775) (lf 3936775)) (node (lf 23532490375) (lf 8742236311314448) (lf 23532490375) (lf 23532490375)) (node (lf 17062196791) (lf 33339535436) (lf 17062196791) (lf 17062196791)) (node (lf 8811378329097370) (lf 11427309964308) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 9431338016052228) (lf 197927) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 6589011471) (lf 33317483548) (lf 6589011471) (lf 6589011471)) (node (lf 7473132551373956) (lf 16385203297294) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64872167) (lf 12254360133670) (lf 64872167) (lf 64872167))) (node (node (lf 28089589389) (lf 217429) (lf 28089589389) (lf 28089589389)) (node (lf 8202250803) (lf 24203257896) (lf 8202250803) (lf 8202250803)) (node (lf 53843597) (lf 32807643184) (lf 53843597) (lf 53843597)) (node (lf 122479) (lf 16791473516594) (lf 122479) (lf 122479))) (node (node (lf 14863981684872) (lf 17480965225518) (lf 14863981684872) (lf 14863981684872)) (node (lf 7664855577) (lf 32259498036) (lf 7664855577) (lf 7664855577)) (node (lf 6128983214411523092) (lf 7330599735944200) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34021435093))) (node (node (node (lf 9804456457) (lf 33354305) (lf 9804456457) (lf 9804456457)) (node (lf 5513169417) (lf 8949220450527256) (lf 5513169417) (lf 5513169417)) (node (lf 34276212383) (lf 33885845616) (lf 34276212383) (lf 34276212383)) (node (lf 114383) (lf 13488899518484) (lf 114383) (lf 114383))) (node (node (lf 10611334663) (lf 197939) (lf 10611334663) (lf 10611334663)) (node (lf 5444222897855679502) (lf 6415534129699870) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 14112034373) (lf 22033494052) (lf 14112034373) (lf 14112034373)) (node (lf 33483510503) (lf 15965226037286) (lf 33483510503) (lf 33483510503))) (node (node (lf 7400970914441363) (lf 201065) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 15719492133) (lf 6415948594047022) (lf 15719492133) (lf 15719492133)) (node (lf 6020685853485730830) (lf 32807643192) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288293551) (lf 16793889441848) (lf 34288293551) (lf 34288293551))) (node (node (lf 5119330265992800268) (lf 63014512) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 16255308313) (lf 32260022326) (lf 16255308313) (lf 16255308313)) (node (lf 111315) (lf 5780426305054732) (lf 111315) (lf 111315)) (lf 126583)))) (node (node (node (node (lf 71303) (lf 33485089513) (lf 71303) (lf 71303)) (node (lf 17052177) (lf 6767375974161424) (lf 17052177) (lf 17052177)) (node (lf 8202775069) (lf 8458018995867712) (lf 8202775069) (lf 8202775069)) (node (lf 31765017) (lf 6625951021549582) (lf 31765017) (lf 31765017))) (node (node (lf 5921439234722948) (lf 203021) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 22726658697) (lf 34131213336) (lf 22726658697) (lf 22726658697)) (node (lf 8740172337) (lf 15972884860936) (lf 8740172337) (lf 8740172337)) (node (lf 120515) (lf 6626366291203108) (lf 120515) (lf 120515))) (node (node (lf 27829026447) (lf 198973) (lf 27829026447) (lf 27829026447)) (node (lf 8737021457) (lf 17475986551838) (lf 8737021457) (lf 8737021457)) (node (lf 31329723081) (lf 16385209588774) (lf 31329723081) (lf 31329723081)) (node (lf 120427) (lf 8386822664648746) (lf 120427) (lf 120427))) (node (node (lf 14592727393412) (lf 213919) (lf 14592727393412) (lf 14592727393412)) (node (lf 16791892478100) (lf 26889195566) (lf 16791892478100) (lf 16791892478100)) (node (lf 15187876425) (lf 7327988395808776) (lf 15187876425) (lf 15187876425)) (lf 29663793))) (node (node (node (lf 18106885) (lf 66451179) (lf 18106885) (lf 18106885)) (node (lf 15692244011652) (lf 26881331216) (lf 15692244011652) (lf 15692244011652)) (node (lf 8740697655) (lf 8458294947518536) (lf 8740697655) (lf 8740697655)) (node (lf 113355) (lf 6909075267811342) (lf 113355) (lf 113355))) (node (node (lf 40705675) (lf 220445) (lf 40705675) (lf 40705675)) (node (lf 31452649098) (lf 17066620905500) (lf 31452649098) (lf 31452649098)) (node (lf 38467) (lf 15972885909516) (lf 38467) (lf 38467)) (node (lf 64342725) (lf 6697971986495524) (lf 64342725) (lf 64342725))) (node (node (lf 10884489743) (lf 211277) (lf 10884489743) (lf 10884489743)) (node (lf 5516420955310679586) (lf 34132786206) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8247326714725514) (lf 55341104) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 129771) (lf 14318905096240) (lf 129771) (lf 129771))) (node (node (lf 48049799) (lf 26222821404) (lf 48049799) (lf 48049799)) (node (lf 25683650215) (lf 8949361647578164) (lf 25683650215) (lf 25683650215)) (node (lf 16520780026000) (lf 11700577260552) (lf 16520780026000) (lf 16520780026000)) (lf 16808995413))) (node (node (node (lf 37556871) (lf 34291445439) (lf 37556871) (lf 37556871)) (node (lf 24607805063) (lf 39860248) (lf 24607805063) (lf 24607805063)) (node (lf 8470158879) (lf 28508203086) (lf 8470158879) (lf 8470158879)) (node (lf 24422941) (lf 11702187873300) (lf 24422941) (lf 24422941))) (node (node (lf 27552717451) (lf 208167) (lf 27552717451) (lf 27552717451)) (node (lf 14911036967) (lf 52465692) (lf 14911036967) (lf 14911036967)) (node (lf 101959) (lf 19886006292) (lf 101959) (lf 101959)) (node (lf 60657319) (lf 13491315433510) (lf 60657319) (lf 60657319))) (node (node (lf 14313150027912) (lf 214359) (lf 14313150027912) (lf 14313150027912)) (node (lf 8201201189) (lf 8457466018824232) (lf 8201201189) (lf 8201201189)) (node (lf 58038981) (lf 15350796683314) (lf 58038981) (lf 58038981)) (node (lf 17074789935) (lf 8597929972496434) (lf 17074789935) (lf 17074789935))) (node (node (lf 15481371) (lf 99898) (lf 15481371) (lf 15481371)) (node (lf 16257413687) (lf 13218583966774) (lf 16257413687) (lf 16257413687)) (node (lf 8600134121530564) (lf 16785836371976) (lf 8600134121530564) (lf 8600134121530564)) (lf 34022484661))) (node (node (node (lf 4758337232222555140) (lf 32825921) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14105727527) (lf 8949357889481752) (lf 14105727527) (lf 14105727527)) (node (lf 34275679903) (lf 34157427836) (lf 34275679903) (lf 34275679903)) (node (lf 54885) (lf 8597925945964564) (lf 54885) (lf 54885))) (node (node (lf 4866635141830415366) (lf 214325) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32123999911) (lf 8456227726056478) (lf 32123999911) (lf 32123999911)) (node (lf 14112033289) (lf 15349987703844) (lf 14112033289) (lf 14112033289)) (node (lf 33481412265) (lf 7331290957248550) (lf 33481412265) (lf 33481412265))) (node (node (lf 11416121877) (lf 197999) (lf 11416121877) (lf 11416121877)) (node (lf 5552520258781471780) (lf 12530313882670) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 28105870991) (lf 15352409923644) (lf 28105870991) (lf 28105870991)) (node (lf 34288279215) (lf 6909218880781372) (lf 34288279215) (lf 34288279215))) (node (node (lf 25677346447) (lf 66160252) (lf 25677346447) (lf 25677346447)) (node (lf 8471737907) (lf 14182002491450) (lf 8471737907) (lf 8471737907)) (node (lf 111255) (lf 6696319497816076) (lf 111255) (lf 111255)) (lf 31247927)))) (node (node (node (node (lf 99979) (lf 33484826840) (lf 99979) (lf 99979)) (node (lf 26147) (lf 8948807059921936) (lf 26147) (lf 26147)) (node (lf 16794286645) (lf 28504533056) (lf 16794286645) (lf 16794286645)) (node (lf 65385161) (lf 6626363338413070) (lf 65385161) (lf 65385161))) (node (node (lf 7048439728771718) (lf 206095) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 22726396040) (lf 11979749609500) (lf 22726396040) (lf 22726396040)) (node (lf 33341) (lf 15344344246284) (lf 33341) (lf 33341)) (node (lf 27576901) (lf 14315683864612) (lf 27576901) (lf 27576901))) (node (node (lf 7259959083474570) (lf 201023) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 15183667753) (lf 8950045889560606) (lf 15183667753) (lf 15183667753)) (node (lf 7614145052117128) (lf 15349720840234) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 128747) (lf 13080607614000) (lf 128747) (lf 128747))) (node (node (lf 14430743) (lf 211867) (lf 14430743) (lf 14430743)) (node (lf 7664854567) (lf 8951010109725742) (lf 7664854567) (lf 7664854567)) (node (lf 28105874121) (lf 7328538151626760) (lf 28105874121) (lf 28105874121)) (lf 32409244369))) (node (node (node (lf 51712645) (lf 32831093) (lf 51712645) (lf 51712645)) (node (lf 7394315783) (lf 8458287431325712) (lf 7394315783) (lf 7394315783)) (node (lf 8740695599) (lf 32264740936) (lf 8740695599) (lf 8740695599)) (node (lf 128735) (lf 5851895635134484) (lf 128735) (lf 128735))) (node (node (lf 53302923) (lf 217375) (lf 53302923) (lf 53302923)) (node (lf 49629837) (lf 14043220831260) (lf 49629837) (lf 49629837)) (node (lf 100933) (lf 15346760698894) (lf 100933) (lf 100933)) (node (lf 29151847) (lf 8386821859342372) (lf 29151847) (lf 29151847))) (node (node (lf 12853773) (lf 210255) (lf 12853773) (lf 12853773)) (node (lf 32662973107) (lf 6415535471877160) (lf 32662973107) (lf 32662973107)) (node (lf 10891856397) (lf 25257867312) (lf 10891856397) (lf 10891856397)) (node (lf 66446029) (lf 16793084132400) (lf 66446029) (lf 66446029))) (node (node (lf 14955029) (lf 33874049052) (lf 14955029) (lf 14955029)) (node (lf 13081309170838) (lf 25817022516) (lf 13081309170838) (lf 13081309170838)) (node (lf 109267) (lf 8385581150655496) (lf 109267) (lf 109267)) (lf 16807930421))) (node (node (node (lf 39657095) (lf 17557085600958) (lf 39657095) (lf 39657095)) (node (lf 12530342776454) (lf 7469964983286808) (lf 12530342776454) (lf 12530342776454)) (node (lf 5730834862954798110) (lf 34145369166) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 58043085) (lf 12939141603348) (lf 58043085) (lf 58043085))) (node (node (lf 53813901) (lf 197931) (lf 53813901) (lf 53813901)) (node (lf 8468059687) (lf 62971932) (lf 8468059687) (lf 8468059687)) (node (lf 5876288089845695494) (lf 14526155098132) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 16270021193) (lf 12254361707558) (lf 16270021193) (lf 16270021193))) (node (node (lf 75283) (lf 210267) (lf 75283) (lf 75283)) (node (lf 15717393941) (lf 27692932136) (lf 15717393941) (lf 15717393941)) (node (lf 106063) (lf 28369254456) (lf 106063) (lf 106063)) (node (lf 32409245359) (lf 13081949796408) (lf 32409245359) (lf 32409245359))) (node (node (lf 21247108234) (lf 16518897262656) (lf 21247108234) (lf 21247108234)) (node (lf 8739121705) (lf 25817546806) (lf 8739121705) (lf 8739121705)) (node (lf 8600133718083732) (lf 7331424369671176) (lf 8600133718083732) (lf 8600133718083732)) (lf 34021427925))) (node (node (node (lf 22720877191) (lf 201607) (lf 22720877191) (lf 22720877191)) (node (lf 7663276581) (lf 7472301445513240) (lf 7663276581) (lf 7663276581)) (node (lf 17480567053470) (lf 15343537888264) (lf 17480567053470) (lf 17480567053470)) (node (lf 58983) (lf 8176263233570836) (lf 58983) (lf 58983))) (node (node (lf 21378702983) (lf 213303) (lf 21378702983) (lf 21378702983)) (node (lf 25681546895) (lf 7471477617092638) (lf 25681546895) (lf 25681546895)) (node (lf 5912387942937561096) (lf 15972892200996) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 33481411273) (lf 8177090283216934) (lf 33481411273) (lf 33481411273))) (node (node (lf 4973805503337735172) (lf 218023) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 25414690469) (lf 13217510224942) (lf 25414690469) (lf 25414690469)) (node (lf 8389164252632262) (lf 15350799829054) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8953355324464302) (lf 8176268602279996) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 15281266963598) (lf 20438855696) (lf 15281266963598) (lf 15281266963598)) (node (lf 16524801579) (lf 17343110479930) (lf 16524801579) (lf 16524801579)) (node (lf 126687) (lf 12938067861516) (lf 126687) (lf 126687)) (lf 65400503))))) (node (node (node (node (node (lf 5639) (lf 64868023) (lf 5639) (lf 5639)) (node (lf 17055261) (lf 21244165136) (lf 17055261) (lf 17055261)) (node (lf 5660817894048293914) (lf 17482429013050) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 8670640303869078) (lf 6909074999375884) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 27015844485) (lf 206083) (lf 27015844485) (lf 27015844485)) (node (lf 14103628297) (lf 27420301336) (lf 14103628297) (lf 14103628297)) (node (lf 8740698673) (lf 15347295998984) (lf 8740698673) (lf 8740698673)) (node (lf 120549) (lf 11429457447972) (lf 120549) (lf 120549))) (node (node (lf 27829019279) (lf 201017) (lf 27829019279) (lf 27829019279)) (node (lf 16380782793894) (lf 24469072926) (lf 16380782793894) (lf 16380782793894)) (node (lf 31327621831) (lf 22301929510) (lf 31327621831) (lf 31327621831)) (node (lf 33481396905) (lf 8386135469876266) (lf 33481396905) (lf 33481396905))) (node (node (lf 28628560517) (lf 213369) (lf 28628560517) (lf 28628560517)) (node (lf 32930883221) (lf 7190829419495470) (lf 32930883221) (lf 32930883221)) (node (lf 107089) (lf 16385220598864) (lf 107089) (lf 107089)) (node (lf 15195755057) (lf 8599306777960516) (lf 15195755057) (lf 15195755057)))) (node (node (node (lf 9703941) (lf 33356411) (lf 9703941) (lf 9703941)) (node (lf 5263726380768838660) (lf 37778448) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 11126791401138204) (lf 33873262656) (lf 11126791401138204) (lf 11126791401138204)) (node (lf 48715) (lf 6626913094231054) (lf 48715) (lf 48715))) (node (node (lf 11279883) (lf 211225) (lf 11279883) (lf 11279883)) (node (lf 87595) (lf 23369112604) (lf 87595) (lf 87595)) (node (lf 50691260) (lf 18812268556) (lf 50691260) (lf 50691260)) (node (lf 119525) (lf 6697284791723044) (lf 119525) (lf 119525))) (node (node (lf 4464141) (lf 206151) (lf 4464141) (lf 4464141)) (node (lf 10703752285147152) (lf 8739901728136222) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 104011) (lf 16385210637354) (lf 104011) (lf 104011)) (node (lf 62772907) (lf 25517649968) (lf 62772907) (lf 62772907))) (node (node (lf 41759383) (lf 13420736819216) (lf 41759383) (lf 41759383)) (node (lf 15986880039) (lf 34136980526) (lf 15986880039) (lf 15986880039)) (node (lf 32401366673) (lf 7329637663262728) (lf 32401366673) (lf 32401366673)) (lf 64349875))) (node (node (node (lf 51726981) (lf 66448093) (lf 51726981) (lf 51726981)) (node (lf 5299825134215644166) (lf 33323806736) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17062723103) (lf 8458432923343948) (lf 17062723103) (lf 17062723103)) (node (lf 128715) (lf 6696320571557908) (lf 128715) (lf 128715))) (node (node (lf 3896777221) (lf 204069) (lf 3896777221) (lf 3896777221)) (node (lf 89647) (lf 17341768297500) (lf 89647) (lf 89647)) (node (lf 5840189336398889988) (lf 15350787246094) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64869095) (lf 6626366559638566) (lf 64869095) (lf 64869095))) (node (node (lf 10884489737) (lf 211285) (lf 10884489737) (lf 10884489737)) (node (lf 32527967890) (lf 23397948456) (lf 32527967890) (lf 32527967890)) (node (lf 11687544482990092) (lf 29985120304) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 117453) (lf 14317562916914) (lf 117453) (lf 117453))) (node (node (lf 20574709896) (lf 16518890971176) (lf 20574709896) (lf 20574709896)) (node (lf 8668436843023510) (lf 27427641396) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 15725791765) (lf 14311925768200) (lf 15725791765) (lf 15725791765)) (lf 34022484723))) (node (node (node (lf 6977933276680327) (lf 33356401) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 86569) (lf 23393754136) (lf 86569) (lf 86569)) (node (lf 34276212407) (lf 34146942036) (lf 34276212407) (lf 34276212407)) (node (lf 48719) (lf 7330601346556948) (lf 48719) (lf 48719))) (node (node (lf 10615529999) (lf 198961) (lf 10615529999) (lf 10615529999)) (node (lf 14914706983) (lf 22590017566) (lf 14914706983) (lf 14914706983)) (node (lf 54365831) (lf 28362956836) (lf 54365831) (lf 54365831)) (node (lf 6489131342348980264) (lf 12941557526566) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 47000211) (lf 220075) (lf 47000211) (lf 47000211)) (node (lf 15718443557) (lf 34135407656) (lf 15718443557) (lf 15718443557)) (node (lf 6020685853485732934) (lf 29981968440) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288819887) (lf 16792815695928) (lf 34288819887) (lf 34288819887))) (node (node (lf 16005653) (lf 54101582) (lf 16005653) (lf 16005653)) (node (lf 16255314457) (lf 27428165686) (lf 16255314457) (lf 16255314457)) (node (lf 36375) (lf 8599298724896776) (lf 36375) (lf 36375)) (lf 8883537143507124)))) (node (node (node (node (lf 71301) (lf 16271069753) (lf 71301) (lf 71301)) (node (lf 7614993) (lf 8455813530144784) (lf 7614993) (lf 7614993)) (node (lf 8740173365) (lf 66123834) (lf 8740173365) (lf 8740173365)) (node (lf 23374361) (lf 8597924872222732) (lf 23374361) (lf 23374361))) (node (node (lf 27017945737) (lf 206089) (lf 27017945737) (lf 27017945737)) (node (lf 14107824649) (lf 32252157976) (lf 14107824649) (lf 14107824649)) (node (lf 17071665) (lf 15349711927304) (lf 17071665) (lf 17071665)) (node (lf 124647) (lf 6696460157996068) (lf 124647) (lf 124647))) (node (node (lf 23529856647) (lf 215355) (lf 23529856647) (lf 23529856647)) (node (lf 8737021481) (lf 14589757518878) (lf 8737021481) (lf 8737021481)) (node (lf 28104297097) (lf 15350793537574) (lf 28104297097) (lf 28104297097)) (node (lf 8741766846058664) (lf 6909079025907754) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 14588969297028) (lf 201607) (lf 14588969297028) (lf 14588969297028)) (node (lf 32930876053) (lf 8738941802938414) (lf 32930876053) (lf 32930876053)) (node (lf 15187877449) (lf 5005819820644360) (lf 15187877449) (lf 15187877449)) (lf 29676113))) (node (node (node (lf 18094597) (lf 32298555) (lf 18094597) (lf 18094597)) (node (lf 60117669) (lf 8738937776406544) (lf 60117669) (lf 60117669)) (node (lf 66419381) (lf 8883529998987328) (lf 66419381) (lf 66419381)) (node (lf 6237280849675981850) (lf 16374323245070) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 40704651) (lf 211229) (lf 40704651) (lf 40704651)) (node (lf 10492234943714850) (lf 17340694551580) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 99006) (lf 15349981412364) (lf 99006) (lf 99006)) (node (lf 125669) (lf 14315683868708) (lf 125669) (lf 125669))) (node (node (lf 6581132809) (lf 216393) (lf 6581132809) (lf 6581132809)) (node (lf 7933291059) (lf 32253730846) (lf 7933291059) (lf 7933291059)) (node (lf 54368971) (lf 23915684912) (lf 54368971) (lf 54368971)) (node (lf 63297229) (lf 32779563056) (lf 63297229) (lf 63297229))) (node (node (lf 48049811) (lf 13424497027096) (lf 48049811) (lf 48049811)) (node (lf 5588619561984091158) (lf 8883527583068206) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16520780028104) (lf 6626087655197704) (lf 16520780028104) (lf 16520780028104)) (lf 125557))) (node (node (node (lf 10228231) (lf 130687) (lf 10228231) (lf 10228231)) (node (lf 31050257063) (lf 11565283686424) (lf 31050257063) (lf 31050257063)) (node (lf 8471207455) (lf 33876408396) (lf 8471207455) (lf 8471207455)) (node (lf 113245) (lf 11427312061460) (lf 113245) (lf 113245))) (node (node (lf 9434636550935556) (lf 200999) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 14911036971) (lf 33855403036) (lf 14911036971) (lf 14911036971)) (node (lf 8036082504795268) (lf 11289880184852) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770887) (lf 22294847526) (lf 62770887) (lf 62770887))) (node (node (lf 28089589385) (lf 218453) (lf 28089589385) (lf 28089589385)) (node (lf 7664330277) (lf 24471694376) (lf 7664330277) (lf 7664330277)) (node (lf 54893253) (lf 29977243698) (lf 54893253) (lf 54893253)) (node (lf 17075330639) (lf 6697973865543730) (lf 17075330639) (lf 17075330639))) (node (node (lf 29031214216) (lf 51210292) (lf 29031214216) (lf 29031214216)) (node (lf 16255315509) (lf 33333243956) (lf 16255315509) (lf 16255315509)) (node (lf 32940337813) (lf 12937530994696) (lf 32940337813) (lf 32940337813)) (lf 34021435061))) (node (node (node (lf 9808650761) (lf 33350209) (lf 9808650761) (lf 9808650761)) (node (lf 14103629349) (lf 7471614250740760) (lf 14103629349) (lf 14103629349)) (node (lf 25683648159) (lf 34154282096) (lf 25683648159) (lf 25683648159)) (node (lf 130783) (lf 14313536385044) (lf 130783) (lf 130783))) (node (node (lf 10615528967) (lf 202035) (lf 10615528967) (lf 10615528967)) (node (lf 5444222897720151054) (lf 11978410581022) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 14114132549) (lf 29973573668) (lf 14114132549) (lf 14114132549)) (node (lf 32407670473) (lf 16789862903846) (lf 32407670473) (lf 32407670473))) (node (node (lf 76309) (lf 202089) (lf 76309) (lf 76309)) (node (lf 15719492117) (lf 12392874928174) (lf 15719492117) (lf 15719492117)) (node (lf 6020685853350202382) (lf 15349993995324) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288291535) (lf 15970863194168) (lf 34288291535) (lf 34288291535))) (node (node (lf 81439) (lf 65073187) (lf 81439) (lf 81439)) (node (lf 5622748059043647512) (lf 33333768246) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 114393) (lf 5850795049756684) (lf 114393) (lf 114393)) (lf 33354359)))) (node (node (node (node (lf 75399) (lf 33484559065) (lf 75399) (lf 75399)) (node (lf 18979) (lf 23391656976) (lf 18979) (lf 18979)) (node (lf 16793237045) (lf 27430787136) (lf 16793237045) (lf 16793237045)) (node (lf 56994505) (lf 11426506755086) (lf 56994505) (lf 56994505))) (node (node (lf 7047339141565572) (lf 204045) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31317118629) (lf 13215362726940) (lf 31317118629) (lf 31317118629)) (node (lf 17070649) (lf 16385201724424) (lf 17070649) (lf 17070649)) (node (lf 124611) (lf 12254091698212) (lf 124611) (lf 124611))) (node (node (lf 6132957785691270) (lf 203069) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 15183667759) (lf 7261196016713758) (lf 15183667759) (lf 15183667759)) (node (lf 31327621769) (lf 16797526452262) (lf 31327621769) (lf 31327621769)) (node (lf 29152843) (lf 8597928898754602) (lf 29152843) (lf 29152843))) (node (node (lf 14592728181380) (lf 215421) (lf 14592728181380) (lf 14592728181380)) (node (lf 16792832788628) (lf 27426068526) (lf 16792832788628) (lf 16792832788628)) (node (lf 10891858449) (lf 9776431897608) (lf 10891858449) (lf 10891858449)) (lf 12955629020815408))) (node (node (node (lf 37032581) (lf 66975475) (lf 37032581) (lf 37032581)) (node (lf 85543) (lf 8458012553416720) (lf 85543) (lf 85543)) (node (lf 8740697647) (lf 27701320776) (lf 8740697647) (lf 8740697647)) (node (lf 128733) (lf 7331287736023054) (lf 128733) (lf 128733))) (node (node (lf 44899979) (lf 210207) (lf 44899979) (lf 44899979)) (node (lf 87717) (lf 17341499861020) (lf 87717) (lf 87717)) (node (lf 101059) (lf 16385202773004) (lf 101059) (lf 101059)) (node (lf 64342693) (lf 6909078220601380) (lf 64342693) (lf 64342693))) (node (node (lf 4463113) (lf 212301) (lf 4463113) (lf 4463113)) (node (lf 5516420680164066322) (lf 8742238190362654) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 105037) (lf 58486832) (lf 105037) (lf 105037)) (node (lf 66446053) (lf 15968178829360) (lf 66446053) (lf 66446053))) (node (node (lf 6414433838244998) (lf 17948) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25683650199) (lf 47215668) (lf 25683650199) (lf 25683650199)) (node (lf 16520779501712) (lf 6626362533106696) (lf 16520779501712) (lf 16520779501712)) (lf 16808995381))) (node (node (node (lf 39654023) (lf 34291441343) (lf 39654023) (lf 39654023)) (node (lf 31052357287) (lf 17337741752344) (lf 31052357287) (lf 31052357287)) (node (lf 17062194735) (lf 32266313806) (lf 17062194735) (lf 17062194735)) (node (lf 32815693) (lf 6626364143719444) (lf 32815693) (lf 32815693))) (node (node (lf 53811851) (lf 211241) (lf 53811851) (lf 53811851)) (node (lf 8468585999) (lf 53516316) (lf 8468585999) (lf 8468585999)) (node (lf 20746823) (lf 29969375252) (lf 20746823) (lf 20746823)) (node (lf 8671741968485542) (lf 14315952300070) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27955371148) (lf 217431) (lf 27955371148) (lf 27955371148)) (node (lf 15719492147) (lf 8879678487035944) (lf 15719492147) (lf 15719492147)) (node (lf 53840525) (lf 14527773581362) (lf 53840525) (lf 53840525)) (node (lf 6597710796861000750) (lf 8598067411450930) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 15482395) (lf 50364451) (lf 15482395) (lf 15482395)) (node (lf 7664849433) (lf 47739958) (lf 7664849433) (lf 7664849433)) (node (lf 7755433910044820) (lf 7331286930716680) (lf 7755433910044820) (lf 7755433910044820)) (lf 33484557013))) (node (node (node (lf 4758337233298133510) (lf 31777345) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 7661178377) (lf 39875608) (lf 7661178377) (lf 7661178377)) (node (lf 13219822918814) (lf 8883536441438320) (lf 13219822918814) (lf 13219822918814)) (node (lf 58981) (lf 7331425980283924) (lf 58981) (lf 58981))) (node (node (lf 21378702987) (lf 219445) (lf 21378702987) (lf 21378702987)) (node (lf 25681548943) (lf 8737702704864286) (lf 25681548943) (lf 25681548943)) (node (lf 14114132489) (lf 15350793013284) (lf 14114132489) (lf 14114132489)) (node (lf 33483510501) (lf 8175715893671974) (lf 33483510501) (lf 33483510501))) (node (node (lf 11415071237) (lf 205711) (lf 11415071237) (lf 11415071237)) (node (lf 5552520258781471764) (lf 24473267246) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32132931215) (lf 15971287879740) (lf 32132931215) (lf 32132931215)) (node (lf 8953355324476622) (lf 7331431348993084) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 25677344399) (lf 66684542) (lf 25677344399) (lf 25677344399)) (node (lf 8471737899) (lf 50364474) (lf 8471737899) (lf 8471737899)) (node (lf 126675) (lf 6626088192068620) (lf 126675) (lf 126675)) (lf 65400563)))) (node (node (node (node (lf 99987) (lf 17144231350488) (lf 99987) (lf 99987)) (node (lf 84517) (lf 6767788291024912) (lf 84517) (lf 84517)) (node (lf 16794286621) (lf 8740318608402496) (lf 16794286621) (lf 16794286621)) (node (lf 56988313) (lf 12251138908174) (lf 56988313) (lf 56988313))) (node (node (lf 7048439728771716) (lf 212243) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 31182900388) (lf 44060700) (lf 31182900388) (lf 31182900388)) (node (lf 17068593) (lf 15346491738124) (lf 17068593) (lf 17068593)) (node (lf 27576869) (lf 15964957597732) (lf 27576869) (lf 27576869))) (node (node (lf 7259959083474566) (lf 209815) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 15179469329) (lf 26885001246) (lf 15179469329) (lf 15179469329)) (node (lf 8177095005538440) (lf 15349989276714) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 120523) (lf 14317562913840) (lf 120523) (lf 120523))) (node (node (lf 14429715) (lf 213375) (lf 14429715) (lf 14429715)) (node (lf 7664854551) (lf 28499814446) (lf 7664854551) (lf 7664854551)) (node (lf 32401366733) (lf 5851894024521736) (lf 32401366733) (lf 32401366733)) (lf 63296209))) (node (node (node (lf 39131781) (lf 32827965) (lf 39131781) (lf 39131781)) (node (lf 13838868007) (lf 27686640656) (lf 13838868007) (lf 13838868007)) (node (lf 8740695583) (lf 33338486856) (lf 8740695583) (lf 8740695583)) (node (lf 114331) (lf 11289871009812) (lf 114331) (lf 114331))) (node (node (lf 7118946179815563) (lf 218399) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 96933) (lf 14180660309020) (lf 96933) (lf 96933)) (node (lf 11428729413) (lf 15347297571854) (lf 11428729413) (lf 11428729413)) (node (lf 27577895) (lf 8597928093448228) (lf 27577895) (lf 27577895))) (node (node (lf 21242381) (lf 213327) (lf 21242381) (lf 21242381)) (node (lf 32662447763) (lf 11979752758312) (lf 32662447763) (lf 32662447763)) (node (lf 11687544482993220) (lf 29979867184) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 129777) (lf 15970863194160) (lf 129777) (lf 129777))) (node (node (lf 14955017) (lf 51199006) (lf 14955017) (lf 14955017)) (node (lf 16930540709030) (lf 8457467629436980) (lf 16930540709030) (lf 16930540709030)) (node (lf 108227) (lf 12250333601800) (lf 108227) (lf 108227)) (lf 15729994293))) (node (node (node (lf 43851399) (lf 17557083503806) (lf 43851399) (lf 43851399)) (node (lf 15829952975015) (lf 21246262296) (lf 15829952975015) (lf 15829952975015)) (node (lf 5733016363415923758) (lf 8883531878035534) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 66435797) (lf 13076581081108) (lf 66435797) (lf 66435797))) (node (node (lf 14038137640068) (lf 199979) (lf 14038137640068) (lf 14038137640068)) (node (lf 6319525391) (lf 65073180) (lf 6319525391) (lf 6319525391)) (node (lf 54366919) (lf 15350788818964) (lf 54366919) (lf 54366919)) (node (lf 16270021161) (lf 6626916315456550) (lf 16270021161) (lf 16270021161))) (node (node (lf 13380115) (lf 212315) (lf 13380115) (lf 13380115)) (node (lf 8202250789) (lf 28498241576) (lf 8202250789) (lf 8202250789)) (node (lf 14919441995) (lf 29979867192) (lf 14919441995) (lf 14919441995)) (node (lf 34288819943) (lf 13494268229688) (lf 34288819943) (lf 34288819943))) (node (node (lf 7616013) (lf 52528712) (lf 7616013) (lf 7616013)) (node (lf 8739121689) (lf 8738942876680246) (lf 8739121689) (lf 8739121689)) (node (lf 61017) (lf 8386955540200456) (lf 61017) (lf 61017)) (lf 34021427893))) (node (node (node (lf 22722974343) (lf 201987) (lf 22722974343) (lf 22722974343)) (node (lf 6587435529) (lf 25809682456) (lf 6587435529) (lf 6587435529)) (node (lf 8950050333482142) (lf 15344343197704) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 52803) (lf 8598475701782548) (lf 52803) (lf 52803))) (node (node (lf 23526186631) (lf 214327) (lf 23526186631) (lf 23526186631)) (node (lf 32128196263) (lf 24200636446) (lf 32128196263) (lf 32128196263)) (node (lf 5912387943877872648) (lf 16385209064484) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33481411241) (lf 22831718442) (lf 33481411241) (lf 33481411241))) (node (node (lf 4974933052512019460) (lf 202101) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 25414690453) (lf 45642798) (lf 25414690453) (lf 25414690453)) (node (lf 7825252091006094) (lf 15352410447934) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 8953355323415726) (lf 8387374836385852) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 15281266961550) (lf 13213483677712) (lf 15281266961550) (lf 15281266961550)) (node (lf 8471209515) (lf 17480549957690) (lf 8471209515) (lf 8471209515)) (node (lf 114327) (lf 7330600272815116) (lf 114327) (lf 114327)) (lf 66973427))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33e85626e691ba46f90f243e91ce4829246467848600080960299b364bf9bba245923a19287e21f79b3a3c190120dc82ce0c99f660108b8a275896e7e152ff086856e38988461339f6e6e386065b6893e19196e209188ca08b523b0b7856e3899b7610d88461338cf615891ba43c920a6e89f6e6e389164bf523310487dd44bdbca1819b3533ec56e3899b626dd843621184ce7db8cf633e856246f91c243e91026e8919e4779231086c56e3899b626dd843621184ce7db821a6e688be46f91c243e910246791de44b8cfa6e892331ce947a121512f15b8e260869b9a22f91be43e919e6d89b7610d8846133947212248bf15b9b7610d9f9a6ef421b086857e6eb88461159232050803615b8e266d89b7610d84ce1609b2a520884615b9b7610d84ce6e3919a46790f243e91ce46f9bbe15887ee38c9bba6f286066e89b3624a912d086c57e6eb9232050856e3899b626dd843621184ce6e38cf635d8d861589bca46e91be43c90fa6e891ce48e892a19286463c1858238d9b2a0949b3608686063bb9bba42787ee1d188bd509c846115868548cdba2211845615b8e266dd9f6e48c9b9a7da87f25b752332118456050803615b8e266d89b7610d84ce509857e6eb86861a38732347848a466919e43c90fa47391be48c856238c9bc9520c48a1cc8685509c846115814200d856e3899b7610d8cf615891ba43c920a6e38686520873224f88461339f6e4bfc1661f7523300d856e6dd88461339f6e6e3892a5b8864a3c196de1a1868e1fb8d266ee922f2338ef148acd263bc51db17c9fa944bc252191512316c86493e1c58e35080a66ee8f8612350f743d8015442db2a7db9b8e6cd82aa09485a65094f8b0fb822d1d4c432163848a12387520299bba17b9b353e1cd8617c9bc9350c58e10c8746122848636180a66f285f66cd4cf30999b352a5c96e269caae269484f2aa8a96326484b4c691d9211dba215f9bae2119bce1609b2a2138cea33c8d426f09f9215b9b767e7814a15891ba43c91223e19b3a1c1907e2124f876ca814a6eb9b8e0f580563e1484f15f9bae2119bce41f884d3e1c27a066484f35985826ca9b8e15f9bae24a88466f39f6e2128f8a11a856e1c19b767e79b3a10d814a0f58056213922a48b923243c910244291ba4bf912e15881a23408a6e3e18b8a2e39bc27f0c96e2694f8b1609b2a6e3857e6eb892a2119bce7db808e0219bc26ce83d62e3884e48b91024bf901a3e2484b6e6843a6e3857e6eb892a7db856e6dd9f9e2125fbf0328c0d6e2cd8a386484b1fc9bbe6e28849211c56e2115fbb02f84c17edd1267ecd31e4745faf6f29b367eac16e3bf5fa712e84be00a8d1a15a5fa33659bc5211db7635b857e6eb88461fc9b9a1c294660088469211c5826ca857e6eb9f9e6dd84367db9b8e7e8871e2119b397e7db766e38e261669f9e02f9b357e8c5826ca857e6eb9b7610d8d6e7db9b8e11a801a0219b3a7e78847211892a6e85f9f6dd9b8e1638e2616784c23689bc97e6c7f27da5f974c691997e4c08e35c8469468d1024685f6f7db9b9a6e8869a7da40c325c80c22bd8d9e2745f8f24c86497e2ce3a38f8c997e1c98e6f05f83474923a19288be3c18f0e4279bca38d8ef17dfdb767df9b8d7dbdf6e6ce86965205f7f38985961da9bb9520c2ce1a180865205f7b466931a4735f770da87897dbdf6e6e85bbf6ef9f731609b297dbc6c27dac57e6eb5bbf05285596e5d31e46f48470f5814a211855a6e2d87248a5b7b25b808e35c899d623c96e0238d7226858734c691b9618c43a004809619b873213154830ca831a0d58c360e7547b004866d44cd2ca44c54731ce9ba151bd30646254673d3868d45bc43602985be123423f4ce916d08ec23a00a823d518d46651c94622ca8b12520546751e946251b8b16519547b51e986a2c6987151ecb322c9986151ccb362cb8b22623546351c947a2c794616dcc09e35f848d6dadb6a6dc9b8a1719b956dcc59e1659bbd6dadb6a6de85b26dc5f67151853a3568e117d8cbde2f6816a05c8c997d7c16e781ce4215a5d0b3688e363c053174c5925f4be925d389db626e385926dd4e233898d0a3885a8b3369f41288c43210b84367424a072888a063035a873938ef5657da8a6a18c0d656d95a6578c0d76accde23f99e9764dd9216f85a67815d9376a859a7645f5b7cc84027d5c3b60104a4b27089c61324a3f2928be228f5f5325b8ba635a89a5392ce4a3918c997d3cc3e0e74dd74ca9291374cdd63398dd17d2d2964c491612a0ca522a05f4733689be2978b3a2bf5f4326f8b057cfcf561a35f3b6d59b8213c9b913bfce4e15a4efb3bf8d1a3be5f37310839d0e8c3aa20a880d0e3c3a22fa838d7ccc35a0ec84017cbc6021325f2b3548e117c9ce6a3a28d317c8c79221a97bf197875d5d9c65e20786ed535d4d65d997be1e69781535d506539879253557671ef87a65d95f1f33398b1059db3a0de9ba1057c15e0598c997c6c43617187ee1575f1710b8449) (ReplayFast.packedGroup 6 0x299b761238d866f28efe0589b2a2509fad1f7dfa2269918e4bb9302461931e4b691824c691ba6e39ba20869b4e10b99261f79bba1da924633c9f2e5b688c215a9b366dd814e7c685626f28cea33d8d0236884ca12f9fda00b80ca1528ef61a48d4e2bf8f4e2979bce3a590763e04cf31f79bba7e889a6460931a46e821a6d3842e17885fe17e9f9e6dd48c302f947a15284b91f7dba20869b4e6e384fa1f7873249189167e889a6461931e474864623091be6eb9682152947a33c51bf7819b766e387de1cc92467e889a6460931a46e821a6d3842e1fb91be156854a053947a6cd5faf7e89ba20869b4e6e384fa7ed47df1f788c31639ba26e389167e8821a6d384fa26991864c791d21928646230860233c48c32309b8d1f7dba26e389167e8821a6d384fa7819b7616589a6461931e474864a1f788c33c59bc91f7cda26e39e066dd85966e889160869b4e13e9fa226991864c791d21928f0648386461f791824c6923638d88c15a0d6762149681230cef242784122305e076e89b8e2459fa20869b4e13e9fae7d79b3678181626ca9fb709489a61919fb37ec91857ebdb8e16c85ae7eb547b3659fb5269c9a66eb9ba20869b4e6e384fa7f19479269dba20869b4e6e384fa1af89a57f6dba20869b4e6e384fa3c18f326f190223725fd73688ef17f4c1763265fcf30e8c0d7f2cc420e6547b0869b4e10b84461108d4651e9bcd7f1c21a6d3842e1c086fe6f39b3a35180621135fb702f84c97e8dba20869b4e1b286ce6ce9f866f3548335a8fc93e0d01a3e042fb38c82f946fd1be12f802e5205f9f6f29b367c6ce32172814e15851bf46f9ba20869b4e1af89a6460931a46e84c212e8da21da9f1946fdba20869b4e133850a7e884c1269c21a6d3842e2694ce702985be10b91be1238ce633d84467e0855546fc42e466919e4c6931e46091be1118cea15549a750f84422699bcd7e6cd8a3bc5f870b3870e51947e310b8d3e40884461f891864c7920d155c14e16f85610bec5c23618555059c21a6d39b3a0189ba21af81660be44931d184917e0d8724605f7f006822d492d2ca4925f737e591817dbca9a2ac8c990bec3ce0be449316e87ee157855a33d800e12449c727180417dac42e053855a470930646284514b7c59a05392dd7cbcd1a34984ca00b86917c6dbca6ee9bbf38c9f19491c58e49196db00a803613294833478691491c58e52084ca00b80be1a49b36349859a49154831638d1a368856a6f2859e6dd547b0869b4e011806a0189bc26ce8ba651cc2ce0ca49a7357821a6d3804601a80620169bc26ce9b2a25b8ba6269543f10b8d461b68445509cc5e47e932a4af52ff051825206652df10b8559491c56a6dd523b30b8c0d482db8e13e9ba1449cd5238650fb3cc8e1943cc21a6d38cfb1a79ba122fc0ca13148470229f51086db8e21184ce15b9b7610d821a14b9ba26f18cfa15f9bae24a88be6ee87ee6ef91ba46f90f243e91ce19286463c39bca36885826ca82526cd80be1809f2e1cc9f8122fc8be7dc50473d3868922fdb8e211821a6e8857e6eb892a33e852e6f1856e6dd84ce05288be46e90f2473904522fccfa2118456086856e6dd843622f85626e68e321da86861a29bca00b8d1e442c5fe1324cfb15b9b7633e9f7e6e69f9a21184567db976d411cf22192503740d8be641151034c192dd33ec21a15b9b766e3859e1669bca6cd832736880be7cb421b15b8e266d89b7610d88461339ba20c9821a6e6873a122919e43e91be22f421b0c99ba215b8e266d89b7610d8846133821a6ee8746122919e43e91be6ef87ee7da455710d919a46e848e120c00e158421b0c99ba215b8e266d89b7610d88461339b8e0869bca38c8482123800e15891ba43c91ce24f856e2118e261339b8e191858209e9b29120c56e6dd9bca38c843646790fa46f8cf9086c84611583261519ba215b8e266d89b7610d84ce7db9b8e362821a1cc848a46690f247384826cd857e1609bae6ca910a0aa892a09488c650f44831cc8846115856e38984ce7db9b8e18192fe24f96e200b864a233868e3c19229086c56e3899b7610d84826ef821a1559245086c846115856e38986860b39b3a1518d8a6e884ce6e3857e1608f326eb9b2a015892a0f5821a1919fb60664cff4c79125086c21a15b8e267db9b8e09182524829b35120c8461518d8a11583266e8821a15b8e266d89b761339f6e6e391ba46f90f243e91ce467916e6cd857e6eb892a19286460918f0648243276e8856e3899b626dd84366e38cf633f83261cc873a1209b9a49191ba47090f244091ce43f923a24a9bae15e94266ca82ba0b3814a00580566ce524715b9b7610d8cfb33e856148edba26d883261d19bba1ce9b9a1cc88461158d866f28d76086856e38984ce7db9b8e19286463c1824633c920b18196e21a1802e08b88da3bc8d261a2432715b9b760c98cfb0529f710c9c846115845a6d88d866f28d7633f8cf63399ba2086856e3899b7610d84ce7db9b8e)) (q (ReplayFast.packedGroup 6 0xfdcce20fd50bb33790b9430ccde430602f418a02d806c8ce8065b773ff9b757cccce27cc60ff0d2839183ec62682060f741c906e3af8f824e09035100cce210060f32708c0d83bc9be2d28a4583acc3a839ce0240c43fb33883f9838c06e04a60df0ce87613e1d0063e14fbb3ee8f9a4c060db3969fd9835cc0a0e560d333689be30360cf1b486e275660cb7f99171831c3960e783067ff52373389235285ca1630360c3047a0bf0d39f4d49dd3324b3927582ed29e4cc60b726b8a8227d918b462926d82ccd5a38660af3fc903a4108f963e060ab46389f1800e00240941ef07b81fa010600b30a8cb680260a70c4a015828cdb23cb609f2519e49826c47276860970b7839541ad06a4198d31496d31249660933cc9035823cd323408fee40c5bcf39b9bcd822cfaa80a516b4909169821c34e04783917d0ced27d0608311c9d9d477d306477607f3fe921b3ea9039454d152486607b3fe904181dd0562269f9d81ccfaa40d606f0d38ce208182b20fc80f604183b27d5606b3378eca42d90be300900a23b820e7d45b4f33889be2d29b4d2eccc362ec475333888e61d460673388eca08290b63009f51818d27a4945f433389f4106dc1b60105f4308a9f412e5cb722e5605f26b89fd6f2cc326f2605b4108d9230360573fc9039814c97e27c510f00592ca4434bb33f08bb1813cd4e34c604b0478b5a0ac5ba326f9ba1455d25e455529f4b3929d49ed33a49e604722ba021810d0326dd8f8180dccde80d5bcb2de9bc980fcb7230682f63dd8caa2e649932de89911facb7a1fa603b3718c2203789ae2c889fd80dcece42f52f74be92f580ccbea302903980bccde3fc90b980ae02a40e5bcb3e99bc92eccb7a32f8bb1809c34e33883f20e7839607ba0257ceddb21479f3980ace6e3969bc1809c3027ff602311c8761472d2fa472601f2de8bb1802cb720baa009284c306010477f2848c0d1dec77a302877d806d00a7ed60170d5a01330d83957edccde7ed600f2dca00b3da8b99801c11e7d36003375930d7ffc10603d80417fec3ae7fc5ff74149ff31d79fef2039feb47e9fe74ca92197f8cb7225f8b9147dd33a47d5fdf3b69fd94a9d33a4a98bd57f6cffe4018d317f1d3464a1d2fa4a15fb741890b97ebcfc232f90995efcfe21e797bd7e8c8562585f9f19783a12ecc3122ec5f532d38b05781cffa40e5bcf3968d316f2ccbe2ec5bc70839f4547fd31247f5bc33fd8fee34c5bbb4ce91f61d75ba33b28af96e6ccde23690ba32583f56e3d07241b8d316ddcb8241b8f596d8c5ca79c5b4f0828afd6cecb7a32e8bb12eacb7a2ec49932648ba96cdcb7a2ea5b2b0b3868504fccde23a8ece430413b04e801a04f4f8337b8f8143ecd8a35390f95a0ceda3b88d314e0cf963ec8d314c9cff23378f8e3e890624c953371979e9d4c9d0b64c0ceb63af8d314a5cc420e552931e6875d491cc4238952370ed81ee0fc523330e8e02410520f4ce93351e3c4ae1e3520b26f8a4546fd32a4c951bb19786ed466ca02463d292462d32a495517f31090f1456d3124a551534ca933d44bd2924ca915143cc34e0e54f8736290b53e0cff23378dda34c90723ad90b5389c3560e54d432de8fae3928d31340cf8e3e88d3133ed2ce45f4cf30d5900a1e049a73fc88c33ed88bf30c903922ec3b60fd444b01a84491faccba2648bad1f7cdaa3698c0d1d4d00a42e448336a88bd0becd1a059c0b213041634b39159004c75212082fa6e381666ee858e0049b9a0869b4e6e8873613e89160589182461931a4c79236483923222e475300490f26e644836e381666ee891e1209ba1124cd4e38544836e3858e0049b9a0869b4e1a784fa1919fb205842fb0599bba0049b9a1ff9b761fa85726eb4167059821a4829b4d059c0126e6821a6d3842e0be9b6217885fe17e9b766f29b367c691c24c1918a05942fb0049b9a0869b4e33e84826dd821a6d3816233991826cd931a18182fa6f244830049b9a17c9bca3618752466931a46080126e6821a6d3816733e81630869b4e10b8442111804601a80620168d466f09b3a6ca9bce2ab9f51004c21a6d3842e6e89b8e13e9fa226991824c6919a1f79b6200481626ee81666dd85ee3e19b35059c1626ee80121f79b627e889a6460931a6e8821a6d39b8e13e82fa339912d058c01216387de6d89fa226991824c691ba4669ba20869b4e6e384fa10b8746350848a1219b7633d8481004c21a1f7853a6d89fa226991824c691ba4669ba26d39b8e13e842e2309b7638980126ee891612496826eb40131f79b627e889a6460931a6e8821a6d39b8e13e88c26dd82fa6f2853a3899382461931e474919a10b893e1928f0638d80121238d7635f8ef26f190b23538d323858e1a3d38c3a40e40130589b366e8821a6d39b8e13e87de14e88c23899fa2269893e5a0858a0569bae4e0918e4bb914a025801205982ce01f8041230c1627d79b35058c7de6d89fa226991824c6919a6e8821a6d39b8e13e842e1698ce6) (ReplayFast.packedGroup 6 0x26e62b337392674ad9195495c9ae82a89f249592660f28a818abcbea3018a418aac9ce0808afd8a9c3b20d683f58a8c65e589629f2d682b58a6d5c28a5d0ca5715f5b0ec9f598a4c3ae20b905289a628f22583425ef83ae4818cfa0f8628b10195218a1cd3e7dd51ef80f82f620a865e47b52e344792e18a0caee2d9627f01b81bd2b5ca522b5627b107944989ddfda42e627332390bd831c362831626f08183f989ac65e2259fee5ef626723482060ff62632f98bea6e6625f23690b9896c06e84c4bd733389ae2f56003306a0022e657bf0d097bd451d226451625726b913d894c65e225882e7a7624f0788adb2b683e1892cf7a73d61bf328897e86f57bf22597bd891cb9a47bd1ee1bb512b51b9129890d1ee46e623f3db8f6a5e5623b60790ca608436f0b1836d576e23a57688b62289605576d5da22996e988ee23a22688b2577623b22a889222b9629819c08a7f0529b3288a524a64a2b26ba065283ca2a2838c0d88dcd923638c0d88ccafe1818af988bcca22a2926e2e6622b1979449889c20a0fc62233388cde240621f25f8b95886cfde3f897e5885d8c643298cd47bd29e47b51bb20b91b9884c33a7fac65e2268fe681d9fea1d75b976e591d1883c1260d59f4d882cece430432f3fe92310c8c32e008832183dcff242ea0f6430620736584c9880c01e04b61ff231895187ecc164a65a872bf9a852b6e12a2b661f725d8c9987cceca2be61ef25f9ef587acd8a6e361e742e90c2815904241c906e3628d5234c61e36e390b5877c49a14e61db357a1d738d8d31874c6023bd61cf3839041872cede3b58d31871cd6226753174c590250edc2f682a42170ed82160fc61c32748c0d86fcb9249b8a8d86ed05248f61b73478fc986ccd6a2654fbb4188cbe30d8baa3eea0d642d61af26f8af986ac3560e761a748d92d5868c11e0e360db39ba0d9867ca5248f619b0208999865c9ae4ca6193310a18f3819041862c11a15261870808041860ce0640d421f084821e010617f3fc904185ecf863866177046838d85cd06285bcff242d4a5b046839d005ca5a005616b37f8d3128fce0a2d68a3e152808a35ccd727f06083188a081859cc0a0e761630d3839d857cee23b68d01856c0b214f61573008b09854c8e60fd614f4c589fd466c97e328919a2e5614b020899d851cc0a0fd614332982f23de8b9984fc36640288e61e0613b01e812d84dd00a23990c584cc0aa04b612f00b831984ad28645e61273009041497d00219e8f592f5cbd649789fd848cd1e3f14a03280918f4638b91811c35e811611f7f690b5846ce4a2bc8a69845c9be2bf611341a9099843c07a26660ef4228c997f1c12230e8e0e83b4acf7f18acd4a6c97e2e58a7e49bd26e4a6610b23aa02d82acca225fa0aa2e560cf27c918a29f60c70d6804181acc922c260674509342429604719d82d93f5cf5e4204fcf3f58d123f35f777c59fb21955f6b2948ad17d6c35a0b65f5341890bd443d10e3415dab40290b96e8c4961e25b731289f755d9d06242d533b3ee90b54caca522b3531f2978afd4c6cffa132531332e91294c1cffa40f52fb26f8a354bcc07201e8bad4bbc36a4bac0b630352e729f8ace49e9269350cf9235052d730da0c54b4cc4282b52cf819a0694b2c59a7da47e314287e14b1cce27d652c33f9a0454afcce276a52af1e497651b7c6de83352432d19ba119cccda7d4444b3528449155c432155466f13d9b71121c432121443b10e866d19ac43a19a456310e8671123c432123448b10c848910dc436158455b10d8559157c436157498b2598989263c966263444710b8445114c42e1144ad33338ad12e6cb722e64b932dc8b910f8ccd60f850a733490a52b7ccce2b74adb3338ad92b3ccce2b34ad73338ad5113c42e113444310b84410b0d2420b05227490922547cd24247c52ab4b392a944fd2ce44f51674b39165498d2ce4984cbb4c18cb9446d30644652134c1921149cd31e4ab50f74c790f5461d31e461526f4be927146cd2fa46c51434c49141444d31244451eb4c491e9493d32a49351074ca9105499d32a49b51e74ca91e548fd33a49952174ce9215296d23e29652bb48f92f14add23e4b949bb4b289b944ed2ca44e511f4b2911d452d2ee45252b34c692e944dd31a44d4d074b58d054abd2d23414c5f4b08c5d4aad2c631752674ae8c5d493d2be3174bd74ab8bd5451d2b62f551434aa8bd544fd2b22f54a5b4998a5926ed24e26e42c345182c1444d1420b0510744f82c1005d11200550ff441801532ed0fe005499330b8cba26461070d383f53e1ccde3e1607b310a079821cc3e8215f432d19f4122ecce222e5f1b10d9f19265c96e26549a325b89a13d6cb823d642db2e182d92eecb7a2ee4baf2de8bad2edcb7a2ed4a6b25d8a69266c96e266499f25b899d2bfccda2bf49d325c89d12c0ccda2c04afb3368af92c1ccda2c14b0b3368b09431ccde43150b733790b542fccde42f61030d59f350ffcce20ff43f333883f1))) (q (q (ReplayFast.packedGroup 6 0x1f999d23a6858e3368cde33899c61848d8605688f63c587321229f96473864e468c24608c80aa0a199051f9d9d21f999ca3378ce223e99ea16589225c547e724199ca3368ce267487e667f8e3216791a208e99760539b964afc26a67d8aa63cf8b65468c59e38c8cda33882460699b96191800e05391d665d91a209080be67189df361848d1f9ccda3378f323be41af527a3ce64f81ae1f989de8f199fa6728cda3378246674853e1529d0a0a599fe65d8f0e053a385407c8fa67a49df6728cda338823a65d89de16699d1277ccda3378ce257c973a072943906bd49e67ea3ce672993e1f9901e06b89de6728ce2336823a65d814e2418cde4af853e6749d0a099859a67f8e326e552bf3388cda08e997667482661669411277cbfe2f781ba801839e0e599d204682960a8831265d99f6866859a67b89de5a141af40799fa4af8bfa3378bfe3388bde0e581ae1bf88fa1e041af2ff8bde0e799de2fe8cde33899e624b88fa5a9878a12881ad4afd2be484ccde33895d9407d01e6728cde33899de23e99d267a893e16596fa22995e1407d9fa6728cda3378ce2241a3b214f854a6749d0a02c99fe38c859e3c3864a47398727c6843665d814209047e7527a3ce672993e4fd858667e87e614f99d225385fa17f997667f814e0998f0e8e147e767499e616399fa8ec87e667799e667e8bfa2ff8ce22f796a20e587f2675870e680903e40795d2508840a55147e70dc99de24186962ff8bde09186460e591d65a892121fc87e6675901e1c39a014fdd49e64fa3ce4fd99c9502c8f667a53f7674858667999de24a858e67e96a614f854a12681ae4fd82460a582a2191997667d91ce0538f2661ca38615699fe1fb85fe67a53f73388cda4fd826665d815a08c53f74fd93bb50284064ff41af01b99d216199e6677892a2ff8bde04681260e583020c494522a981ae3a099f60108f264ee545301b8cda8bd8b62266997667d99ee09989de51463d724f99dd8f4c91667763cf527857664f4e4f3368cde3938da23c063cb3368cde3938d8a3c063c733796cd8f0ccda5ae8b1a5ad63bf2fe8bde8ebd04240e8dda4e063ab02a8231527c4568ec949e2ff8bde0e5a3aa15b9945527c4562ff8bde527a3ae8eec3968ece3b28ed953d8ebc712655a3ab8eb84568eaa3b28edc40653263b333895cd8eac4562ff8ce22f7839e0c095ce102938a8ea94198ebc45654f63ab0699ffd527c4562ff8bde8eaa3ae1fc9a621c1839666b9a6e0f3837a52763af11596a16e5db9619163ab24c84565a9881a25863a73689fb98e8cf1609ea38d8e7c05a110624b3368ce2892639b1638cda338859616b9a4e666a24b05b80be0905ad38929ad269b85026774dbf36f86261ec9e558e5cc4241046c31b086ca75f624b8929a9214299d1892c4fa14599f91d6c2f689247571d68bd21d5639330e8c4204d436f0e1836d8e3c14a8e161d338d8da23cd8aee8745f170169f158e2db7a267807a152638738c859e1939b976e584358e0c0a635fa37f169864e7dedf7a12362131e6a21189bc8d289b637b30290b642e8da217f87721325ccf7339cde75786b27a362f701b82968bd5d531b286a274b5ccf8de9cce1b29d518dec69e1a89c91619cb162c798658ddce363a563732be8b0a0a78b6d8dbc0ae0e1a3518dacc3232f8fa66cd63673b089ca2be63632898d5601e89a186fcc1686f635f3538d5e40c42cb0b2816a010635b0d988ca0ff63573f88dc6409631f30d81060c383918a2c07a3558a262675dd311c88ae77454c71f2879e1f394c56d5d6628a295bd6d4db567589d2613b9b516d5db5613585066d95b576e984da7765b4332f8cc27f0586b27798696cfdb4214084ea1469b3d6d0db4214384de6d55b438c79b417dfdf7e06f635301c81358d3c72e8d2c2ce1a4634736f9db18d0c4de13a9d358cfcf32124633b2a98b658cdc3ba326633300c9fd98cbd3da4ef8b1e4f3632b506953e10794c947ccf7680f82f64a891f21bd6327560a27a5386323513840a588631f13d9d0d8a8d6028a896118c6d79e606865e5f763030eb97be225a3018c5c0360ca5eb750b955610794cd720deb68c59d561b49c818c5c6ce1b29cd17adde9a73186e27515e938c59eb64069e918c5d0224059e998c4c20a3bd630f3dda0018c2c07e0ca63070099fd98c0d1fa7f98805707dc1e4059c158bfd0be43090066e362fb020a2f705681bd8bcc0862ee62b73488d2a3bd4b3f2cfa2b54ced33a42662ef3578fc98b9db368b98ba98bac68a3d58f5242e62e702283198b8cb5a3828a458b7c7de13262db30183622bf8a6601047eb30b87e98b5ce3e29a62d347386558b3c07e0208bad2b3ceaa26b8a522b390a507be2a607b533b418a0da4ce62cb353854107bc1ee7d5e2a60ff83fa0d89f558b1dfda43062c307c81fe01062bf04280fa01062bb05682358adceca2978f422be8de237d8c028785fdf6e38c5342e9fde42f49bb2d18eca3d040a33148a5229592a634180a2) (ReplayFast.packedGroup 6 0x6e591d633a87e5055c0626668ce668a806e3368cde33881566c58d3e1119182461987247492de1fc87ee6ad9b061da88f6241864a3c18f26262e33a6c3415702c853204c8a2e6c3826a50640633368ce205540133368ce24688012692992a018815666540634689af23368cde3399a2674285fe2629b0247387ee61c92dd004ccda3378d3e111918246198724748062643991e00498fa33992de64287ee74285fe64840133368cde2638f063c98efa0048aa60a6a281263ccda338864a193890e09199221818239018cd3e11191864748cda338898a2868062055c15a055406334f844646191d2018898e1924a1b3368aa63cd89df0a88b65018cd3e11191864748062193898f3c99a466648ce6688498b38d8cda3379d0a1808da23bb8f063cd864a018864d200c00615681ae1a5857665b98f6468996a34f84464609f962008917245994217a8e4d245ccda3388d7e1238096029993605b85f609048033368cde338858e7429942169993605b870d1fec92a6b5470f02a8241054da264af9995001d5da15d8005050da161789add018c932662826a6ba404724389166af400f24c9a15001c69606b855a576993a5ce800646091927e598724ac924a44780461c38d4a01a81521fe898a278800e2a98801003ccda3389a466ba8e327c69bbe10d99926bf814200389de0189a21262d73a3368ce22628a6e200898e091825e0a39992056823202580be2779a21263c64e03a8f1a0039a46211ce3210d48033368b5e2638f06091864d1fec0d23368bf62f789d628e8a422a98f3e2d982460a6864603a809a24c9989054c70e01a8d4a64e87fa2758d7a05447fb5ce88022628a1a3c687fa2a981ba2114a1b200973a336864e091898e2118b2262b8e82622498f3368aa62d848473368ce221148035ce8cda3388a6e1fe864e0918b622008847691992638c9f1a10d9992050a3a9200ccda2c68b2e61b47fb5ce8cda3388f063c68b5e691992638c9f1a10d999205081570a5a3a9054c70e275898e2628b723288a6e5ce8cda332884638c9f1a1578436050800e05581522778a1a3c68a8a49a923e20087fa6b7998a685991e17e829602a8235286ccca2fd8bde1938aae2c38a1a28d4aaf2a2926a49e923e4158eb23ab8d822b44a1b3368b1a8f08e0a62b484768e990e6928a2e6918f1a192892a68d470f1c38e32690404700186960208aae358899e275884635e8045001c696110800611140475ce8d620208aae267804638c918261c843605081be09186461938f1a28689326bc4a1b8a28a1a64948475ce86962758d7a0118e3201388467e08441011da4a34d804535ecd3e3c38d7a8ac8445211c9d65ce86960138442464919644792b62118d3e63fcf0e35e8dcd5ceccda338858e16785aa16d9a0665f80be0568241211c8466928d372869a463c6828e1934847275808210d814200380ea09181bd1c3ccda3389a426b8859e7c684366ef998e050800e6be89de687806302f85fa09040476438a2669240073518d3e3528cee33a8d361a58046001800a01380625ce859e10d91c247788466b899be6c2870e6aa87f215848472ab899e63f88466c6a28a64c58ff63f8a26670593b10b91d6473946e61c844a1108446001806234d8cea35185765ce859e10d573b69099a66948aae2e9a065576c55a06b949e1a59956162993a5768f067e391d651b93f711093f611155db64e99561a5973a1119192461924a47495da24a9951576ccda57686463c682466598b6a2d98a9e2758a6e658806a262593b16385aa16d994289299355ced3f611091864748f1624d95db192858e57653f7351997234f996a3529962013806263d93f664e55db3368ce2192865616d824608e993550fc0a617489dd508ccde33888f9156c55a06b86963368ce26529a7e6a0943e68c942246091967e598724ad95d25769a967c69982056824202f809668285c227755db3368cde33891a238d8efa7428f026a48f063cd9a0a35d8d3e3739a8e33989ee66099160a58239574d5d26a585fe1819a0a3399981574c58e38c9f1a10d998200385fa2779a09551c92e69b54532259705156c55a50fc576652543b163848a1218d860299a9617d9981156c1ae1a58cda337994a69f9a321fb94224609f9661c9bbe6a5855a7429a0a16e96fd156c58e157855a33d800e053848e6608602682542310b8bf62fe8bfe2f7844a110943e65780626a68aae21199ad4fdcba68d852bf029848d1f9d46e11141af527993e8f381ae1f999fe468cd8a3368cde38d8f323bb47e71f9858e6728cda38c93f6241885267999d250899ea46899760539b9609192bd468c90638c858e3368ce205685fa6718d864689b96191800e7de54233a6858e3368ce22199bbe185860e61c815a02f91ce08c824619153f71f993f66748e9a16399ca3368ce2185860e05680be08c82460a6829667d99063c6a386193800600391d644699de0df80e54fdc7e667299d24fd85fa65d814e3c582668e153f7)) (q (ReplayFast.packedGroup 6 0x39c466039848a00184ce19e874616c85a2165890a6849a2a68185168f29a25242c5b227ba39919ec0e68884467039a22200180e62428745039c962286890e119848a0018cde33888fa1338bfa2ff8782039867a6b085161449b0264882fa1fb4a1b2fe8bfe5088789122c9625088489243c4fe001448b25880e66a04487613848663840e73378ce2004890e039848927bcda212f498f28b82a5262c0be12e49376b684e268b490f24d8013004890d24dccde338848a58688b65ff492b2459759072ccda338943257a81ca5cd49174339741243ccde338890e5c1888e577490f3378ce221c887657c490b3378ce248495f251496f51d1c4ce6a09ac2138851214587466864887434974d212d0ca5d148036799a7e1349a151ffc07204c47ef365864513fdad21ff84fe1fb9a6d1ffdad213399d267784e214499c6079990513fc4ce13484fa13f9a1207999191fbc4d614184ce6b49a0a07999151d1c4be12e8d9602c9929156c0b212e44436af9a7e11084e268544431339a7e6af8512145991e6bc81e702c815336584c1003da7e41f9a99001c0060038961050d6ca43296c5001c00e1d180461fb8746079800e00181821a5858a05485e217c85ee1568802110892a679998a1ff8141110d9d21109f728e74803677998668487ff8e787fb7dc943d054c1521d147ef00394221d18152011c04669f890a69b47e7125849a8d28d2e01047475a987365698bfe2f7840a101945629694fd1cdcce258c466f109940d19ac41a1039401192c88e2208876581415300381526a04647130803234c455b6bd87fa6a541e711596a633884565738456103953d003c57e079800e21480063378ce2674855a67a88fa18185ee67fa3a2672455b00399d2247885200381e6674855a00196a615c99ca8e899fe468860214f456322c889a586455b8f4848a16585b216899ca67f8e4e671448b3378ce25be95e22299725079c006003864a65d814621486963378ce2674855a09e848a000800a01599a28f5871a1bf864668099d647591ce3d291de44d843a15881e61cc8896502464b2ff8bde11587128ee455b00388520019976674814609e848a8f586464748cfe0668bfa2f783ca668871a6779a0240e901a612448b3378ce216385ae40744433378ce223e88f6178873250e9a0910dc8965ff41a3338819e11081a1039c89e2289639003c00600381ae052854e1a5a39e4649132460884a61c9f9601688520398436066848a0f299ad122c6961c686fe69b9a9a69887fe1cd8f4a19a443705298727e58cda3388246093998208e858e10d8cf638c9a961809a0a69b874612241af15c9a31003c696001a39e46191d2214800e3378ce215c827a06b9a4e3c5864e16385b223e9a3d06bd1a269281ae3c8864d06bccda3378ce216388fa7429a3e1689a05003c696001a39e46191d246491324609872016885e052855a003859606b400f052a39e46191d24649132016827a0038f168e1400f0528cda3379b0638d800e16385927429a19156c00605286968e79186474919244c918261c805a21788523378ce223e858e06be3a210d8e2a09e800f3368cde193819e3c18a6e3a58d0a3538eee3c89b15001c69606b8006214858600340e768c80e66a0400f4fd9186474800e15c9945003d94a2fd8bfa3378bfe3388bde003855a65688fa163864a193841a1099531156c5962478649110c40a1099631039ccde33895d223e404f43790ea63a40133378ce2222888621b9629003cf1665b91a23c89969001c1ae52786963368cde1568006004804e110918246491964619f9661c911e4ad91d2003866e65b8e42468996a34f89161638efa3c08f063cd8d76039996519bd49e06b855a00180121a5804e11091827e59872464911e46191d215d800d121ccde436815743998e9054c9366b740e727b8dcd003c04e034842e16280e605587e612191a215087ee003825e665866e65e400f38d91a23368cde191864e3c18eee35d815219b800d1fbd1a20348cda2fd8bde1fb8646193941a06e829a291880261996b9200c9326ba47ef3368ce2091828e08e86061fb8f063cd864a6bf890e6ba47ef3388cda05682320258e363378eee35d848e688855f2a9a281121ccda3378ce26bd9a2a0278486123873233d855e1fb9b0623d8906191864a091828e3c189891f9ccda33887e605680be08c8242091860217e86466bd890e6c147e73378ce21f99af6666825e4b786461fc87ee2419ab66c1876a23d47e73368cde38d8da23bb8f063cd864e097828e66441573368cde68e9a4e4689a4a19b9a0674285fe1809a3e65f890e0978645039c0d23368ce21638156056824208e809602f8246039837220085921f99a4d200da2a1f9d1a2150a3b1004c00615681ae52786963368ce2200858a004858e055815a018824264380be1649909055c58e3368cde0559d0a1f9997e16499791f9c59a1699a05055da4e1669999004c0126939af664b8062666814e055824624c8646) (ReplayFast.packedGroup 6 0x82a52fb30a92f9168c40e168456322085614b2c8522564b770d683f11b0c6d21b042c32dd82c1444cb7644451072dd910535accde4b2480b35a88094e9cd8a8cf436f031a37902bc0ae0db539b0d9a151490cc1e850444b337924110bc42e112536b4018ffe6e3930242f523b2de92394bfcc9a05cc1728464a0b02d8a0a27452e729492e53f1c72e1c88f4e3f152fb3f887b640952df0d3839e48d9ffd4b2cb7e25c8c423fc8c0d4afc2a64adc1222d7524b3488d163878f0e38552130468e19477c85225851c73fca395470c8d625751977b79e7e1389df9464c38630351377209ce21a79c9544ccef22c2507f3a98e9e4e64f0f2d68f0d407c96e25c8c3e290501b4dd840a4d54f4b21689613c9d16a0f64d834028d813c6de6671a859a7874f0f25b89720478c3e28e4ebb2d38e4d3accb1287b4e4f25d897287c4e4730c8bad38acc422df89723fe8d830d58c0d35ec3661e24d37115854933acc3a8734c5b34c8bfe4f98c5a4ed90de33a93ed33bc34e3034ceb3fc8cde4ed8b7e25c8cea3108c0e0d3873533ad366339c4224dd4ccb3ea8c7f310a0551cdc7364dd4c7b4d984064dd4c637b2873a77c4c5b34c89622578c5a23593ee433885a4fa4c5b219881a4e5885a4fa90ce4fb88da233937e4ea93a20d08c5a19788524e74c5b4fa90520eb8f0625d8972203922233e83e207081c607893564f38afe2d08e952ffc03a43b90d64fb93b625788da235937e15a93963188bfe3164c6343593ee43b93b643893ea25788d64e5803280684ca236937e3c1897625ca2b631681c20718afe4d58b422d293c64ef895e23593962369062337896e25d8b7e00f803a764897e4f48cbe8cd4c5b43b93b643593ee43893ea25793aa236937e80693a28a39fa24e74bff25d897207081e22c293cd2fdc4561c94ba707d8a662bf4ac38dd8e9638e90b52abcb464be4a976cf9b51202cba626848072028c5a2014a8337aa169286cd8a3918d3124dc5fa14e490f15d8615242c0823588a951d1cec63ae8d31050c1425b54737103937d1c1c0a68df46fb02c812919ec40e59a45b310894bd122cd9612f44873548e1d119c97e2c48a8110dc53211941af447919101fc0b2011cda21314013599800f1019525002c5e2254400700289620028012001804610d807e6a081ae00384861c78745121c00e3388cde23d9a7e1339ad216c8d5212b85e21da8e1668c9a6239f87f288e97f506bcce2337804601f9a8223d800a69f8436004800606b85b2178876a68c9a621fc97ed01fc046001848a12181ae01f44870018046122800a10d8012133867a6b485b212b849239f848624d984919ec6fa0018046122800a10d801231f8c76118873612a85e217e8746160817e19e83024ed80411bec006011848a00284362fe8bfe2f7878228687061be448b3378ce223d848a24241af00284360118bfa2ff8bde1cd81ae6b79ac21e087060e599b60f3837a529473700284360018bfe2f7890e1be41af0048bfa2f784aa17885fa40e846231f8c762ff8bde1c78396811873606b8042160817d06bc5a24da407f0028436011801200186966b485b21228a1a17885fa17f876a16287263578fb62b0872201f8a962ab81ad2b0c00a67999d667f99ca3c587f261193a6398a3bd2abc4fa352806a6af9a366619a9e1fc92c9286dac213e99e924dccde43298510afc41654c400f0af800d243cbfa2ff85b21c18785122c4ce3378ce223d9a826b084e21448489242dac21459b011d1cbfe2f786fb0e5867b1cd95a6168c40653f445310494a910ecd96131400f003848510dc43624c954510dda7e24f9abd068c0b202a8611011c00a01181a10afcc7a3189099068c7360af8cde614400b337885200281a21cd98520afc8a65fb41af2fd8bfa2ff8bde67b995e13e9acd068c91a2479a6d039c43658e405722997a9002c0e600280561619949015c0e6002800601584fa1619951015c0e6002857e161993d002c57e3388cde21488f61cc8012001800a16885fa17885fe1da81ae0689a0265d99ca67f871a7c699a2471805644c83ca4bf41a3001869601684fa6a79ada6619ad668d871a7c681a266c41af1a599d26989a9a06b99826a5805a1c69f1a66b81a347082be51b91de1148cee10e400b15f8ce2337885223d801200186961cc858e1338cda6b485b217e85e217f876a12b867a09e86fa65d99fe67599de672814e3d285127c6990647091c6477913244e986210e81ea0028ac206899f629b8f3e28b8b5d1bec05a35184fa1149a366619ad646098727c6467b6749a326609a960168d467c69f8211445b316c9a6e67484d668245b316c99c613e9a1116cc4e213499dd168cbfa2ff87861c089366a640e7039857e67a40e700180e66b0448b6869922119cd9602c84c5039c4fa6a040130018cde33880e621488fa004846612240133388cde039885223e80065c58012122cbfa2ff84fe1d186fa1e04467338801211988b62289619119ccde338963a22797fd)))) (q (q (q (ReplayFast.packedGroup 6 0x755cc3680746ab1aa9d567aa86be7a646ab1aa9d7e1a79ecd1aac69a1aa9d65850c65e1e59db984ac79611c865e76e49572328955849c8ce4028c328795dfb3fd8fee34c8d0277e611f2be8b02273822d846cc4240e60ff051819d83cc0a6169848d835c0b214a8135758dd3275884ea74560cb72186ba75960b71f7a1c182acb7a2e08fd16adcfe21ec9ab580dd00a4316027402856a39490b57cbcc060fc58370d383fd603c6861a2802e34784c95fad8262cd98455cedcd673886da72156db80983b24b74dfb3fca191379cdfa3799b8d21cd6da229887260d56db5fa888e60355472c59739192d546192549f108949d514cc225144173324817158ec8d680d55d330595d1395c29658e4b770ec8b7505ece5605e4c4f1da85e25b69f2e15a40a331380a14a6cb1e4a647e70b387e52b3cb122b3605f0d6a2d90edcc160ed4a033058a01814cb1282d4bff3488bfd65fcff265f604785590c1808cde640c470b1c2a00f3d38fd17e3cbe28495f8337b903d7dec7be1e697c17dccece85b5edf64d85894b0c7ae4b05843297984179fca821525e772d082a96cecc326ce5e4f00c803a25c822e2bf5dfb37b903537ccdf23778d31764cb7e87d5bbf0838b426e8ca5e2c0492f126892d6e5caa62a68af92ceca5e2cea1ad6d4d00a23390c16cfcb4e87c5b1b3a686116c5c3528015b0b6dd93016c1c2ea2e6595f217995d6c0d0624b3536b4da90b96bfcd627f05afb0a585891f5c7aa1f594e16bdc97e5455aeb5bd82a5202c08a20252bb2f9a16546ad2ba46a5ae30a982b62d282416b7cb526875adb1159a4d6b5c3da060997927dc9ae2c489f56b4c3568015acf06083d96b0c0be1315ab70d088aa8085aab3588d5e6cd51570e091568174adb2c789ae0788ad96a7d0ba42d8ece23b531f2d0931d6a6d6f61625a970d083e16a4c11a0ad4ea7233895d2b6c89e3a98ad96a3d1ea4875a8b83288116a0c0aa0105a6f2099595698cb560ad5a5301096f607c82a5693c11a0e79a4b152853a0d4a205690c1120c2838d68fc11a14e5a3b03d96f60ab5a3740288e242e5a332d582ad68bd2aa4885a2b2c4a19553acca653a5a278a49581688c41610394a9687c1ba0ad5a1b20d959d520cbae5208ba922cc41652a405722c80552e4c97e3068ca22e45a175b996065a65a07681a23e5e85a13403a0f1682c6365b047d31f487aa5a75a071a5a23e3dd98c9680cfbe3e78d3167fcb2a81449c725c89c5445ccfe44559fb40288e288259ef40290b567ad24e45c59df04899d73538e11551c88e55159d3674974218e968d674c61e18b96c13f1c72e3578fc5672cfbe3e79681671cb4a6a259c32c581e20f8a12a5ce59bf294927a48f8bc64ca59b366c97ee223982166cc8722299851618ceca61859af0ad8aee0a959a7342a1b51b5dece1b59d65668cd1634b8fc9666c4ca2728da22c259971f784c5346cd0a346598f14e947a1525133348897234a897644c598b1ec9761660c15a66059878a497d5660c0aa08b597f235a2091dec78a1de90021a3597b047a29d35cc08e35c59773cd90b565cd142317596f358899565acf8612459670218469658c5ee7d7595f115872d656e34e1c95957056822d654cd4e152594b0b3868d651d00e4009f25650e3722d74c4712e84be03187dd05ec17a15a4a8f03ea1dd2a1ca863118a8d64fd93e22988965f9593f60888b25eb593b11585895dac54a14e8d967ca54eb306a00d536d4ea53687b65da54eb1f3879e53a59373598469346cd1a3a559332f98bea1e044a32fa8be6128878564bc0aa04a592b2339da91f6c7da53487ca532435f1de878a0d7868d649d00a43059232f78c99647cd123498e95646d4d220b94ed586ccd658659173068c2261d590f8a496a128fc12228f590b0839a89641c1f686158fb4568c5d63dc20e0ab586f3428469619cd6e11a48b761988a622d96fd619d822227974d1f6c7ce1f69699618cb4e2c0444b3b28449610c9ce2c257ff3b4820e2c044a31288041112c44a26e8c8e2988df284757b75ed85495fdce6234c57b7856812d5eac8ce255578702c81315ddcd6e3f2562b2c08b0a26f8b6d551c87e21c97b5192c64a55196295cecea62b55737006801e08b4de33788df66e357275c98f6e3da97755c9d7863dd98415c1c45614e56fb25c8b7e30356f706981b201056d730d830683f493f19a953124ccbe6835492f0d480cd247cbee2e0868e1e1491b7999e762e39cb9244c91224b891a24f9e61244c91279389327ae49132478912792524b047924a407554721c954558ec0aa01b813151fcb322c5947d463cb72328924d03cd18e27c40ef0c4a175000c0ee00080f1586c3ae86e56170d58a59581c8e240283566e855f31cb87223d3869157ad06223a90b9578cb4a84555df0d988de0ff55db32483f1574cca2887554721a8876585549f10a9401106d4be10693f9514c7b28d5543b13aa381508c65e8c0540b0eba26905ccc6a05c519b30591994fdcc16) (ReplayFast.packedGroup 6 0x236963a04f8c968515fef7fb87558f8c4be27b90065d963df0ff83fa3028c9689763db12f898a12e8d220069f558f5c89277063d34879d9347f87550eec03a00f83ba764519b03882ea46663cf10294858c3c2f632aa30d44bd12e0e0533721a93357fec65e7fe533b0b791b94b8ccbe41893393accf924c04dd3275996e3ac409b02689ea03a92e2374586b29e9869847e11e08e63cb355a149871c07a87163c70469f358f0da4201061cf30e8ffa87362f31089565023c08e8bc61374e68c9684d62cf08195dd831e0c630351273fe8c4281e912640e604304682a55fccff2810487f21f88965fc6273419925d4bcc20607ba2ce4bc82a56c1ccaa6c1604789ca0458efcfb66ce63bb01b812e00a81bd8ecceaa42963ab31096d98e8cff63fb9f25755cfb6755575f0d392365d79ffd8cdc8d6310a335857e15e85c639f04683998e6cc3a410633b3bd8d0a362a3398e1c8a23aa90564294a4730e8a45803caee3be471f35b871d45bd0d65b04cf743396c9155df9661c916e33d85557b6cd4e3a55bd323a822a4318c8e3258b0a30184016c8cffa310a07a40e8d5280358570499f4d60fc34a0c092955d4c65e1e6868a7a1571f25f9ed959cc0b21ff565b0d383f1517d45e61586325c7549b5d4862a526565759696723de9655596cf6e3dd96595e0c25a0939b21360ccde36052eb0d492e95c9d726617983e3de97816cbdb2e09b9bd18e0c3560d388ed392ce4a2b88a697f3ced62a04e173868e163fe9fcd8dfcc3232f8d8d8dec50613b9d1965acd8a38d8c595ced0ce5d246df41899691b5d73a1b786d51b6c6da75146af1ab86a9752e37a1a986ce752637b75686b67a15f3f233900a33c9f3e42e63738e58d5231f6357310a1cd8d3cffa1e0634b0d587818cfd24684080720ca633b3f4903d893c9ae893527749d908185ac8da0d3a10685a83fd253c8d2253616785983fd8cdd0c281590ba4108ee23549b8d8c0c02e51962fb231895d8b6d05220c83aa203608b310a0898adc7528accc964e6472b3d787298abc4568a7ca8214f615b856983589ac0ca130624b3e0906e85b622b84092460d58c423fc906280ba05685ba07a2388f8e3e89f863628d321e185320be4d8f426903640e8d8e41a621f353903587dcff243055376119852433984d492d536489924a4359851684c35630f9a116f8c48213180c6303552f4ed93ea43993e51fed74a5d190e65c5444f1fe844d24fc3f223d466f19b866a569840a515466f24f866e58c493f24f952d6f7c02a00781316f6dbda87d83ca0f39bee1349bf96f6dbde6f683d27225bdf6f783d272e84d27285bdf6f884d26f761f70f283ce6f961f354a9526877d0ca54860bf52590ca5245d7f00a801e04a5b177999d6e1349de506bc05206b80e96b8e2fa8bd8a396b6c36680d89c73258401040cc3e27180420408a39670c20a2d39ea963bc5aa1d558bf02aa2b9629c34e0e792de5d7c29e59bc3b20fc564f0d481fa0fc56474fe842653f562751084265de5613513a22a510441b10694fd290c9c2290542b30e8b6d298ca622c2463750a863618f971950ad43218e942954dd84a63590de639524b611922743690ee6374f273c992a1346c6866ca82d20e44a3f54d97e107cc11e6b79f4e0e3834a0d481f249296f665e82a628fa2c20c2808a8ab895e75f885a346849128fc11e7d3834a0d481f249296f682f838e4899ae2007964d07cc11e0e39f4e0d5834a4898c3e07c9ada5849a4d07cc11e4899f4e0d583520d2a0be28f82a658981f2591845611695860104a3f047838e6b7922628f9f4e0d4834a5bd8d2a4f98bff2ff93d9593d1de0ca564714e85fa257562704782a67d383520d2a0be0e38c3e585885a25396266b69ae20078329589c5fa14e8456584c45a0ca55ef0d09fe9489c11e30f922649280ee585a0be3d295874ea93a24f993ea4e7a2924df41af06b842d489c11e5b592266c596f555eccb232d989d4a2c16e15a52273d2811e0ad8b4a0a981c265e96d66b79f4e0e3a0be0cc83560c4830e8b0896220692264a2957a86e83a656188aa57b90e25e6a28e60555ef63698b6670989d561d6fe5b9a2925d2557b5bb957a22797ad54dd0e25f6528b4a296f25ec889e55e528b54d97025d788964a2553722a953662f95ca62998ee0e999c154dd81a4a2d0520eb996645c9fe68c6880d489d5865849646593967254d966e589a2a257b954641483aa224880e4899289561d66655fd0e2597557b55e83a65bb97d25f399c25f6557b55f954a55e958655c83ae67061bb559a28e56561b7240895d86bc54a14f80b2132619b43290e263761973069795861c8da257615b85683f56e6c34e3fc9b9985adb9a2f9a159859cc42856c39e0e580aa01c82c9855c076356cd5a11a615311c969983bcb862de8329807d09683b5ecf232895d7aac34e48d83f20ac83b27ff59670eb834222583e11c7c71e659424b026804a09280e975fdd7e658858975fc08664d50273da9025)) (q (ReplayFast.packedGroup 6 0x23481ce3aa8f0208d84ca5ba41cb0de93ee4dd81ca1729366101a1864df45df44d9c821a986b6832437b1cd93b6177837a4df891625745df0728c790ded09e07293ce34a8d221638eaa3c0837a1d38c620709ece3aa88a21638d2e00f8d2200c86924d884ca3f9a3864d191ca177873a772865e1fc935e2149df11cec592790873a79645df34a803a163856a177907e7834c6334a803a163856a34b803e34880328d686924d884ca5ba8c627839d9641fc73a7854c6316f859a76d474f0728c7a4d6437b4278d2234a858e3c093ce072837a31e937d0deceaa228874e338802600f836623296de7b4831e0de9cf11d3c8a24e88fe68e1934247f92924e78fe68e1933e7f98032348858e1328eaa2289fa24fa937620ca2da2148c61072d13e4d585ca41f9b9a00f8d2e07287321a4913e4f38d2a00e8d2200c967a5cba43a1d384ca08d8f0207396ea3aa93ed5badc56717873a70d567b34a8d2e3488d164d2cc5a4f6507f44f901b406937d407c8d625446db1aa901e1b69d49407c6aa1b19d49172c7364ed41cb1cd93b644f8c424f38d2a2df897200e8d2200c96ea4d293a23608e2a3fe967a231a19208c856a3c085ca2daa32e07245cb0498e0e40741cb6c39992691907e17281c94d2d34a4e8572f00e80320d3a43a08d83fd5bad3a25ba934b34b803e0d58e2a3fe934a1e056eb34b803e34880320d58e2a3fe88c613087864d2c0061a3513f1cd93b65ba8d2e00f8d2200c93da2588a5a5ca86924e884c6214972d2afcfe626b8cce2f5913e450934a3178abe429572f4e28026345939e11aa1415cacc423fe9246911a44e7814a5b310a1923028a59339ccae2dc897e586926a29f473733987351cac2de1ca4ce733996ea4d993f24fb93da4348e7e4fa56eb34a8d2e3488d1631653f30d38d694f5c96e4f5a36a4fc413f3fc813d5b7cc323fe96f95a5cc323ed8bb55a2cfb630da4715a1c65e7a6513772091361a886b2759567f14da15559ecffa33883665be56775d3886e60841576398156614553b39d97f51c2cd6e1c2491754e874e23488da245974d54ec8d23d297494e4ccce294923e919525b305912e5744ad36e18a270999b31216c9ae25f8a5227da0622b4474f23496fe1d3834e21688ca23488da5d397465558a264329749289d6ee4e4973e30d8bb232f96e61e7a076197882a7fa921e2f08bce47a925a54e8f5e4058baa6cd9b2a25e839e7a480d228989fa5ca553b1e7a0961bb539347b97325b951970c4a0111d3c74e2349eb5451d2168b6485b47788da234974e5bf90561d3942e23296ee21996e645194ce0d3929625882de5559f9e4889166465885a5d251975bf95560ea881a32d83da064a489451c8d25bf88ca5bb96e6236a47e5d34fd73f590351d3c8ca23488da1d396ee5bf974e477a4811d3c74e23494cd1d3c8d2236974e23491465d197321d351471d388d24e5a3a91d3e4862e2834e23288d2236a48e91e8c424a5a0065cb839e6ca810615691964e498a67aa820a1d3914659e474f1d39676451dd22356986640d474f2dc865e9019dc66ac9e8e5a1968a54e96961d3874a30589ae451a0754e4c03e0ca51970d3839e15681065ba93925b7967e62987967489e527758d5a13a9195923c8d25bf88ca23496ee92388d25d1648f23496e692191ee2349555921c34e48d88d24e592d65cf57334329fa25d2572f0d3a006234a48e921972a5cc8b1206e972d923cb0e0d3820a0fc8c920ec8afe2f889724b764872c382ae234834e921a0065ca8b1e2c49742922ce825cb648708288d25cc64835b9a47f88495557aad8a67aa620714ea206152647b0d3a3c591dcfa642662731359e553e7cf9e89c618f3fea18d4a4c33a197929191cc3122ed646f23a983708198358efc3128ef531386c89963559035066d312066646b0d381267cd646749a8a898fbcfe622b8acd843e3ee843838d67ac3ae67a996582ddfbe82d40f3305897e2c489ae03c61431e5865e8509d461349e31918ca2e2db51533f9905681d9152429645f6ca9e31916d0562268fe67e79fe64cf90a64888cfa48791fe19783426599fea1d9879650f41e714c81e58fac3428fa5dbb74586b276e645772784d272d6453329a415913c356912df861e164470d5839e8be8165910cff6376904176bcff63fba43d748dd227949dd61349d5d748ddae74e84e27485daf13584fa76b643f8768f414b0c33a4b05b476e09b5a1349b4590ec8d2257643747d9f2190ccd1e403a42f1a3878190acc323e9a02947bcf761e791ed879c8da898a1e5909cd5287a62433de82f2490879a890642330c9041907cff230e8de6410641b776850276764173058b99904e37a6d7640f1cc8472902c796197a3f676e640719787967a361eb3fca1f687a90b9900cff2892a3958cdcff28cd63ff7689c4616f9e018fec97e81463f733789ee3118c8685b63d711ca3d5367cd9e2bd8ef58fcc5fe27b63ef0228999770e2a61a19dc18fac65e0eb882e7fc63e7) (ReplayFast.packedGroup 6 0x5b9813e5e7556320e958a559482743990ea20e956216396ea209906224188623218cde5e697625e78dfa3108c465a684721879da15bac83a534883a8bc5563325939a558883a5ba90e655a56eb20e958b10395fd558c906325939a55890ae76585b1558cc964e69d0e16c54f31f796e9535d69e19796a135bcd6e6e3483b55890e6418890621895627499c8a752883a41b8c964e6868a5669c5e562483b41b8c964e6868a20e907241290e6535a10642b88ea5d1981a5f7a31a1e49f9e7a985d28f454d724194d67a1842253c865e5395d4b55890e67229d4a76cc40e5985d4b722956243995bd722d56220e9062241886241b9c8a76c959616c9d4a743868a4cd9581752d37624185b25589062218906e42b9a1a1a29d4976cdc8a565906e325939a1a29c8a55890622418862752dc5e5605c8b5589062241886276c83de7229d4976cc40e7229621765ccde38a9a19752c422325939a20e8c8633784265eb94ee51387928418c4291e88ea31196a25bf84727735c8b558883a4188906218906e3259c8a4e6868a1089d4a4cda1065385d4b108906e325939a1a2883a75290ae325939a19794e24e890ea90097d9722d562418890621885b24df9c8a758dd0e42b9a19722c83a41b868a722960d752c94a78d5d3f24185b1520d0e66354e4730d94810c6c03e009896e0c68e45749c86641889062188911745cc968415d0f41b8c42720c35633c994a0e5556372095624189ceb1039665725cd668b2556355890626075563720906e325939a1a2906255889062189c9619797e1725cc964e690625f89072418904a1e4886a7e79e9e48790ae23a91fe7a987565d285d317485c2713dc4e4a29e09722c7927155c8341895c1686d06e41c8c863378356310a07a907a4022a0a23644944f76e184f679b55632079a19209c83e2099561717c7922099c571979e8568bd0520ea9a2e2045bd321e88825d65aef10085b12dfcb822df9bd1678d9e21409aed70dd9e213e9ab96f4ce428135b0713a9b056e9cda217a84c200a8efd6e4c76a442cda24425b832e08b7e8765b6714a8165211c59e2115b0f2e08b861a35b0735fa0f16b6c07a6bf5a833538f3e38659233629921055c1561b09849648cb822df8d4e87551a72a98b6d44ec06e2df8b860569a81343cbda64841eb469913a07a46db3428d0e3bc4157404815508bc03200e822d055c1561b090ca61346d73059fe11b1cc0242c8af91b0c15643690d263846bf62790e660b46af1b586be1b09c8a1b39ce91aac6ae75286a91abc6ae1b646bf1b586c21af86c672540eb012827603a5ab30b3831d591d64618a86425d0564750b862e522549f52794fe515841e569549f527964652a5a4f872a1712e4cf6a2e45027306902503ccca203c5153226915124bc0fe24b5a473fca371247cb8624759830a5998166fcc1e6c159a301da0d5664c5f23bf572f25d972d44cd13207241733208171393ce4e0724ebb3ae81c9028c96a02858fb5859a4d455cc2645557f733399bd4a6cc164a6491f2fc891d5cccca287e572f79381c9223c1228b8405722380555bae22213280c67ef56df3fd8d968e556d33428d1e3fd8dea596e4223f453cf0d3a31e07b512324891214f1c8f224589014efc6028e9535f524841e570535b522951e10795b94d4c4e61389b4533dd6c233d96cd4d3d34e4d49f3a14585126d953534d39b5a767851a776534f4d3935213984ea6e953534d39b8213d9e554d3c4e213c84ee6e444df4d384de75884e213c9d3d4d3d34e90684fa1429db14d3dd16743851674944df13484de89c518f31e96d145bcc3e045839122cc5f67ea477b0d9877916cc5b216888b256945b354c85b258c507f3ba9bd13f0c11a7f24c5f23a8eea08aa0452ffceea0d388ea08a9bd21008c0281a4bbb310a1612ebd74a90396c9072c1ca4ea4adb668831a2ee48570bd9cfd1d3d34e10893510dec8d687d41cb07293e60de8d2a2ff437b1d393ce333837a4dd93660ea8406107937e4d5907e4f18a5232c8fc286193ee4158fde2eb8ada4f48b724638c5e4cf915a8e1a03e4e5939e215894d44fcb7263ea0093f0d3ea4d984063f0937d41fce7a4fa8fc386190ca4fb4baf22688a24e8a2ce4e54adb2b68bae2fa93be8998ace4e54baf30b8adb32f896e009803e2eb8ada6cd4f0f0d3a2651a4cdc6776437b1d3837a4f38fc21a493a23c393ee470937e1d393ce4e581e28a391de4e74f0f3d290ca4fa46934f3874e0de8f0e4ef895e21988ce23193ee4e590563f786913f0dece0d3a2664e5a1864e888923f88f0e4ef93ee41586932b38e824f1437b1d38d2e00f9356406907e4fb8fc21a493a20de913d3f0d01a3f0874d44fd72e1d3507f00e803241f5137236a10541fc8da8f982368f74fc3232972d31ed16e5b34c6330f8d811d3cd2e3458d2a348874e4d24adb3f083191fcc206596474f0728e7e54b473b0eb8ad91cdc8e66b645cb23987520d989c50dec2464f38d2a00e8d2200c8916))) (q (q (ReplayFast.packedGroup 6 0x1a28a1a31091c6325913641b90724df960e2a0a336573a40e5794a1b31f8f5e6918c424718ff220c83aa32d906e323904a3218cde64193a22eb8de68cd9b8e28688665f296ee8168d920cc873a5f48b0a07083e245c91be420590720c83aa32d865e225880e63bd2164c890815c9c3a235493aa17490aa53e8c6e325913620c83aa32d906e418904a5c99b221a298ee39182de438a31a5f79662225840a203948e487922247a91fe4598cfa0f6996606081c281096c61e587561b9847213497462359e3963bd6863de82f6438975320c83aa8c697de5988896102880e52381f2487987e456a4515c9cc9644d8cb63048c363a996863de82f62e690e24a3a31a5f7966248588968b65687631998659454fb325913653e8ea620954fb4f6906e41c91c631094fa2a0a3365d497da5b0a40e5d0539b102944142ad0aa25785d142ac3a235493aa17488ce42b88d65e68c9644d95fe5d896e61028342510939e325913657f906e41c90623238c8633790e25e78c7e4718c42691a41e3f48c5a5e2a236364873a0d297922be8b0a0a799060c3838d209d8d65f6a29259745d342a939a20985d253e97b9174d68642a939a418886235483a24ea8832209906e1cc868a5c98c423fc834e1cc8c9684190723218cde42b85d15c9cd520e893aa20c906e1cc868a41888625a1865e6a99aa242a83aa32d8826323904a58c8896894866e4ed9f9e42b88ee4889ea633e92aa65981c22b2983261895e26ef8b022c29846609982e2c389aa2728f0a0ed97266e354fb3378e2a758539b53e882632593995c9cff231b9c8260e5507129878953ed06e1cc868a35483a24ea90622189686209883263b94fd42ac8265de94fa42a882641b8c961a287324e654fb42a90622188d520e893aa20c8826325939a19798ee7a1879e54154f30bd82e653e539b16c939a5ee50ab5c98c6e418906e391994a0b78c365a1886235483a24ea883232d882641290aa19b984a3db96328a497ba438961661196a667e87ca5c5889e42083aa4c893324cb921645991ea20483da1bd854e060843e16250ab20c90723258c86337834e4e6a10642b90aa174c8ea53c97ba5c5865e7a985d276f57275a1906235483a24ea8832209904a5c9984a32d9dca60e568720997794eac8265fb9c5e6059a3e3fc8d5241b93aa3e0a39653b84065a19621720cc327205a3f0e88d525db9a3e1019c8968fd81a53b8f6e2108cb64129a3e6049dcb80f9dc74569db74cb908168fcc9644d8c6e58883a64ea906e4188c3639182de0c19f3e5eb8fe21e78342102944e6aa96fe22a9db60f8917245d91e647f86f66ad876210f96a211b9a3d76dcc8e07081e261898096aad07231b88d63b39aaa8b15d1725c81ca3ae822e3b28b09717d76e20997ee4ea9c5e7458d5241b907210194ee4718c428cd9b222a0848a5bf97ae5a8879683e5d1720997ee722e1865885c836cd8fae40c5c5f0e89c574389819689c40653b4d5335495955bacf824714d5332596ea354913641b9c561a295660e890727179a264718c4287d88d64dd95825558a82903953d689d5be6899531354cd5252a5c5f72296e9715cea65ba5b2341b88ce72057fb3e0a17d5d4cff241b9062337868a6c89d0e6864d5355983a22098d52564882e41888620dc906e32585b24e6975255d4d5355983a241b904a470959620b8ea61a28d5242b88da5fe58ef1e69c555fec866555958254c879a19783ae7a5880e4879e3247f98ed354cea635495665658ff20e88cde87d93765609d0e89095b55f0cff222f568741b88da87d8e764c04d5355983a241b8d5256f95963db87ce5f0a2b21a2968656057c341b90628bb4d535ba83a241b906256f953256583368a495825f099a63f28d525fe9721617c41250057fb56583ae4dd906e67e9b525558e9a3b2889e56c81e20f8917a4a1a43e2c38ad63a095ad5f0d6ea0e8959656f95328a4958223387ce3db90e256e99fa555889e7b5572343895b95bac82656955a30bc95a10fdcc9631b83f68a98bea8b9535f1f382f23dd9ce10e8d0620e895c12ebd06e87d91c66918a1920ec65e1e79e890e8cc964d78bae44d883a20990625fe882a218935e2eb834e5ba906e41c904a3218cde84d868a5f0865e7a99c5e21990aa23a83a25c885d24879dbe47f94f21d58c421e7985d717cbae745935d2ebd35e5ba883a2099062613906e41c90624129b521a29c5e5f8981e4fa91c6310a3362a08bad749c5aa78c5c4f7a99e3616785b67135b373558d526cd535f4d79d264189d9710196654d7dd2620e8826418935e21897fa20a90625fe906e325939a1a297c27de9c554d7c83a5ba9d264188c9641288da87d981e638882a0ea87ce4d7a26e4e683f65d297e20cc8892752c65e3f89ff14d7d0624d75d274189525743cc9631b8c3222f90423628d41722d0ae2575c5f607966663897e220a94095bad0ae2099062257984d558c02204c483b41897a1209d06220e97a220e882655890ea439979a) (ReplayFast.packedGroup 6 0x225905232d8e5e846903680c8db237b8e025ac938a310a4423fb8d3230096ce0e983420f7840a60f919624c92ba50696be0c280d22dc8c162578abe24096ba1d1a2c22984e5f20c90523ed96be4a78e5e5ad529f3d78cb6102941a25890821c69332868929e1b596b1397cc42910938a397938155acc7e3d7905247799065a6551b54f840e5a954fb5a6969e5b2990e57354e72678bb5537c68a4118f5284654d708282ad445e0b61e1481f44588362079599445d56a2089771106d4d65a644131069116537841258c54df106842a44554c743b95b91c9c3226ac8725530d52210895bd1a9d4c21a99e461a79d411a9c6ce1a99d2d530de5e74c86b678c54b330e8ff283953bb2a090354eadf4a574521b3109219445c41a4ee8416503419f05b823503ac19e44580e93e2d87a25f98c1391ccde3368ef9355cf8e3d64d535c5974243b974528ed7165d08a0743a9749268c20a16c484f3628e363bc90b242b91a235589a20fb80ba5cd816a326884e6d0a375268cd562818c0e3848c32268996e5cd83ea21340bb02e8f89205cc3a28e475b0728ef67f78eed0fdcda227b84c20328e150e8c3a2101957d0e8d0e254743878b98321023c08e47085d10c6d06e41c96828b1408f023831a0c88e4617493aa35483a20e183f610195165388f7a41299050fdc406233906e41894ce545889e1d68d5e3f443871748ea6023831a0c88e460e185d235483a24ea83f620597da89098c1205c81659490ab890960d205c2e641b868a20c83aa41c9062325904a2368816197a27a43897de0fea2623fca1f6082a339205dcca72c90aa5f596ee49085964a3921620550ab224a2425cf43f741b868a52f94ce5389516236865e22482f6732431b02383f642a94be42a838602385d20e88c6e52c831a54790e254854b342a8e460238d520e893aa20c8cb6538865e225a2928b692164c895225f08f5e412908142ac08e1748c6e42a94b20c6c31a84954b30e894b24388d5210183f659854b30fd8d52101838659750ab35483f60e1939e0fd83a235490aa10190e259850ab3548e460fd83a24ea904a5f08f5e42a9353101960d0fdc08e174906e4188c6e33788da4d483f542ac2e620c8cb6197879a42a86ed0fde2ee0fd4e47174a18652c436b39194bd0d7d06e402835e6d48da2130802e0daa42d52ec892579539f101965d4d4cff287d831a7434adb43897990e1c5d286183851bdd06e41c93028b143870e1808e4ea8d520e8906231b93524e78ada52c94b6101960e20c83aa41c904a197833a1e696623f89ff221988921bd95e552dd4be6d5a29253854b302394b25344adb00f802625b8ad952ccd5210195fd4e7d35241b808e31b831a30c97f94d4c5d20e1808e35483a24ea8c8e0c8935265f9d164e7906e418903639d8fd14e7d06e3e0539b1e5865e26a53632eb95fd4d4d0623f393522eb95f657e94b258087b63da82ea738535320c906e1a290623f385de10f9352101939a3dba2924d894de0bd91f253190223789d054e6d4e6546865e0bd8f7a73453533f396564d494c252e91ee52d53530b99cd273887ce8a852a7006a12d44dc406391c40a4fe4baf10194d1286c41e50349ab22484727fb43873a985d1023ca1a41b808e4e796ea174808e4e78a1a41c838623586f73b38e768b1438702385d25e78c9644d95fe2868d520e893aa32396e60e182de1bd8c360c19f3e5d8840a51089aa659917647f9ab65a698fa2b1c57e25849ab07081e261897911bdcc9644d95fe5e78cd632d8c8e5e5a1962dc94ea3a997624a3840a0d08fe208f961a4a9944265989aa2b19b3e5e4438732585d244d8c6e02395fe5e78d520e8906e4188e463f3a23e3a9939a5d896e685d838e5a6855a1ec8472777408f1748a1a31b8c9644d93aa35483a241b906202382de0bd8bae3918ea65a1408f28685d232591364ea8d520e8906e023937e5ba8c9644d96620e18ea658343873db8c9644d937e41291ee1e7965246e8c3647892167e788926aa95e5023ca1a1748c9644d8d520e893aa20c9062323904a023873250288961029f9e4888cfa65981c20e18c362eb958652398626aa98b207897450e1d3aa0e8808e41b87324128d5220c940a1748c9644d90620e18c7e6918fd10e1d6863de9751023c5d23a985d22868bae325913635483a24ea8832418904a56197de3db808e53e93525f58c360e186f61f2969e6aa85d2354840a258944a3f2c57e63e438710f8c6e4188bae3259136561906e3218cde30d8e463f2969e14f9aaa152a1ae0e187dd53ec83232d90ab47a9db53f2c4ce30d8c86337843e6aa8c46137408f31b8bae5f78f6e4188c9644d958620c906e4128de25a787ca02393525f58c366cd8fca42a53533db883232d9dc942acde241b90623218c6e3378c363919b366aa9b8e122a2360e19dde4d49e5d023d7de5a787ca10f977635691f202397d52ebcc9644d906e323997e4719d163e04a1b1748d520e893aa42a94fa5c98c426c8906e)) (q (ReplayFast.packedGroup 6 0x217950e4268e363a28c6a31c929a0f2972a0829a4e6d383f2355867e542996e0d896f625f9c0d5cace9a5478ff25448ef62c58a523e18a8a40c926a30e927a68a95094a6cfaa418909a31ca17238d950e842929a082a0320fc529b5478ff25448ef64a68f86542961f30e903153dcbe281553473498ef54c7c01a116810a881505b082931d3f4ccc64bf4d47208883e53d4c4b20d883e5e846e754790ea549455359990ea59744a35f690ea5f84223085822201043476308fd2631433f20883aa21e865e7c89f9e1b992ae1d588060cf8346312905a4178d4611f85520f6805a44340cf5858be285d811a0d59236690830207b84a2010876a07e80cd3f4d0ee396983939cc4d275c4e5b56d9812661934639c93d23f498c639697713f4cfd286198ce7b397d6226905690e973e58797961e7865e7e7915248791fe1d5896216a85c215c9dfd587dfa239cd72a66193463f4a18639c9892587a43a45f82de63483aa32c98ca63397d65cf883261d948606483da45791de485a0765e558774f4834e80199c261da3ee62a561f3f4a1865874a6338a8a615cadece3f4561f88598c93f4cf4a6049d2a63299864d18fd26338cd263482465878f0639c989232c8906432965263188a65ca895e5f589023f99d2e4779796537a076916a3ea1979d5174bca4e29498aa5ffcb4e5ff595b08385860ab4fd36329652661934641488323a98fd25f598c65029d414d1d8c2604998674b8e72624995a5218b3274ca186633905643598c64f49ece29897d621989163f98ea218c90a645493465e592f6828a071656d98674b834e899995a74c973e7b39fa23a897d6454979574cdd32656dd2e86198cd34dd7061158d36365995a3448e1174bcf4a74b98c1754c7964889f964aa91ce1959a5563ec45663e5d2f74b9d3343398c974bcf4a60498ce630998639c98923a98cb26329d2e5f5883241490e26318c428158f5e42093224859f9e7505d2f59488965f54f032708f01741cff26a6e35e2b0561f0e983aa587562b58a8b652a3c4562a39a99661d98656d5c4331a8c8e4265987604951674199865f5840659491de5e5a21271098cd661d5167b39985741dd0674c592b0239929741d5b663190ca6339d2e5454e7339c9d614dac9162984e733a08e713f4d7d631098124f4a33682b8dfa5cf936a5e54e7339c95b641d9d524f498c243398ce6e6a33631f91c66919652477808e3f4a16e3e18d261028ef67419485754dd52758ce926325d5363190e23a098c139cce8239c951656d98c275498ca66198127b3a1865f598ce8849fa25e55d5356d93d243398ce6618ff28795d43477979574ccf4a6324e7356d8f4a63198ca43298ce5459d324f4840659488da39c86f574cd8c663090d674b98cd6b3c2de6b3536b537a40e5af46f71bd936974be1866615d2b8f39651743cce238aa3a9079cc4240f839a0798789741cc422d092120e7838e0d2a30a0ad52130479211738e1b65cae07a3818c429109729734c06e04b58d341590526345c8b023a16d721cb5681b5c830d388ba8f05c7f1308166006832a0e65c5f2c281c906dddae40d41ab06a81b5710c8da37b5c2f83d8ded6efc11a85855a31dc877682d54f330e812d529d4f256894a56d5d5c643495c1576c20a3b18b4e5769b370ac806e0ab5ab35b19ab25a95b2376e9c9d2c0cb0271085be7674b03164859a70b46733b2820a2d38b0219c8c927cb55db082804281795da8aa5ab343696cd6aac98a15682a56a9c1ca3b18cda08283b95cddc2a74d859a74a409b78a85b670e405301480993b1c9765cd4ec33b18ec20905aa314b8d966b05a3f25c89762be81c9689c1e256c593f64f960e588889a59a4ddf3b18dde3d042f303882f249646d732886d5661c4065944f9b32f90663e690995cdc97261881c91d1ced2072874522dd73622d95e62289669652d4661e1590f1699d8d400d53e5328406573468340080421a08f59618cb4e2bf57fb68996215f0d52a5ddd66a10195c54d4e2124d45773310a4423409dfa84651930e2a0ee464575310195293c9c2f632a8f2680f573722d9621087c21e7d557276f090392a1cb2a25f8a855bac1760fc56b73fea0321e24e2f38d8f327e6401738b80155acc126383854957ec2e657e56871f7a2361375657595968672d86b278c56871b2869e72c565774c9d5271f5603007a31557ec7c672155f73109e05566cd0a84855874b28ded55acd96059956955fcff28e6556b0d5a1027d38e21546d00a0d9878a53ee1364ef83fd31ecc7a5b153331c7967e40d522b34792292afcabe573529f021994a34484690d7c35e76a4e5f1d996c91dee2a60d983fe1dea4327ee4def3fc808e42e4abf54f840a5064a630d3a166841476757390760f7876654f96c653e840e47796a51d9d69e1d996a124cc85240747670f7953e0d0951a41488968ed956a24c96ce5a6841a3f99f9e454921e4888e9a47f8cfa25787666598962240846e0708572184493341d8cf6) (ReplayFast.packedGroup 6 0x3d8cf6200084a241789064f68426522911f8b382cd445c42652293da8ea505f108951d3d8c42600090de3d88d7a3fad49619e93ee3108b8a3dfc34e08183f248d83b27ff83928c2910535ed0de35e4f6335e94964fba3aa19e4d7b1089529341c82220d976d2fdd4964fb92de59a472f0c2872d220c88221d94452efc566184439f0d480f60e7472f21784621cb47df2178bf51bbcc0e1f7a26918bc22a6e8446710994950cfc42652442cf310a16204181ee629a06e23c40870d38c423fe9d0e491a33e8308b860b39115013c04e63690d263740030219db20218002109948d000c6ee119808e1d480865f787924f988360bd862e4c98caa241a46e5d192ae60683aa2ef8f623df894a3a4989a00083da0cf8182635997a44194364b3987e070928e62c89ae2c4927a7da40038c6981a09197de4f793e20bd8372457916247d921645687567e795d211f8472417987e3418c3e047911e34680026df433f0218466023862e4c98caa1bb88361d497de1e482f66068bbe3a4989a3df8f620eaa31a91b92ae5d193e64f793e22dc83da06081960629106070820a7c798b25518a5249f928249391e67f991fe417833e1d58bd23fa847a35e51070d392360fc83b27ff82a535ed10644346ef11980865e7462f1bb842618b46ef02186ee76c846602387511bbc08676c84664c9808691b92ae207981a251a31a5e798e21bb9a8e8b6462f021948d119c426021948e11993260219db20d588e635e83fe53e820a07280cd119c08676c9326021834e119842652397de638981a91b83aa208974618b885e4f296c68f8a09920fd33652644674c9808632a8b7220f842652393e660683aa41493463a0989a6709f1e62c8a5248f915e49a928e50d82de0f2a086119987d50dccaa0f695d2060997a61f53cb32a811a115a176615854a14e82de61f947a0a9818206e83da4ea989937dcd0a37da1ad18bd3e65d1862e187862a63596c65238e82046845683099c2626854a0e3987e62c8db20b789ae2c493f54abd2ae5ec887a5c0534743a94814cdc62e19094354c9c086530532302a819d4abc86e21a96f135ed00a2398d79317c8ea317a2a6072821d42fd76639a9fd9312dc466d89e01186c8ea18649c743090be30289c51d3dc2672a85be72640870218c4a1d3529f3bf88b25ba529b0fa8fd1431ccf21a14c4b31285d33fc8906174a16e3cca39533cc02e0d2a1c1312cc4a4b48eba4064c4b4fc92d11d3c4261d38dee2418c4a23985b1312c74e0218caa312842233c8f5e53494e253b8f820bd8bbd3e0d4d21e494e133cc42224185d285b8ece2e2832286094d253394ca33c82f61879cb5312c906174a16e3b281ca3129326824474f1d39d3d351c976745474f0218fd61d38f821088d453f5c8e684d9c2e3b281c91d3c0861d380863e0cfaa824a17133cd4ca1e894e11d3c74e33c8ff2108952653394e253ba0ae0ea90522f88bea3e08fb23e5902e4c0a16e3f58c966e383f22628dad3e0d0368608f825329b761e8865a26a4fd785b8c8e4128ff238190422f88caa2dc94ee4fe83aa6cf8f423f595122d59322333a19e543474f3ae874d3e8c4225494cf3241813e16c44034f2a1c90fdcd1e4d1439b3ba81ca5a043636e3a16d021c3f602181171099489021c3f60d889063e8866e045964624185d23108ff20d3839a239a03633c878a80b840213389062188c4a174a0362e29e6243182f672e96020b3832a8c28efe0218589431da1621b976d0e6cc422418caa1099626513944a0bd88361e48bbe3d7a055045c116241866d045c9062e2a10a23a8c4a218811610996268a9944e51286864cd411784289062188ff217488ea4318bfe4fc834e3108cde5818cf21e28d6a69d84aa17a860282d92c67cc81160e6a30a4a78589478c7a21e496991bbc2f63de86ed3e8c3f60d88cca1098d8343a9491100c8e60d38da24ef84c210080ca3228d8135ac64218e94190fdc3f60d889064a685d25e68d6a5b684a135ac2f6605882232a98da1038f7a597a47a8ad96c25f687ba2ef4d27238a02d128c40e59743f734983623108ff233789062e2929a1748dee85ba38235a84a261d88ee81e95f63e18f8e3e89212693839a7e1958a575878618b91e20fd8b8671f51e3310a35614ba0b669a9a5a1a799cd2f0cc8a0fc4bbf19792ae89191e22f08bbe90d587724185d25b6cc7e3e8a47a3108ff2410a0c285e44a30d88d264a68906312886243a97a20bd9cea5e8981e5d28c4291ea2b68fd96ca128865e11c9dbe6ca9ca14a6c3623fc921a5b6929955ad56a1e1577385497615b6cc424fc96d9575c40e5794d270d8894a103a46e5758d26588960e57f8792197972b5379e31575cff2486929b1038551349ccde81e8e2a238a42657d467f1d995d50d8c362241949d0d8dd3e10886e6418a1728428752251836253894ee2e2832253482f61979cc61a1868a0d683b23478d268c483f10d8cff210894ee20886e6842a172418936632a8b8a3ea8e92))))) (q (q (ReplayFast.packedGroup 6 0x355c62a5a447271c9995d344da3a0ac483f20f945d1facc821fa4c532399519013c04e54d4c0f3d29b01299c6fe6ca49ab3fb8d5505ccc7605c40874048085264cebe3ad8eca0728d31222c8967fe483729b8dd1201cfa68df47f335399691facc6a39247bb22296751b9c7ea1c6899118ec34e465455323a80f5036c0da6eb41ab06a82a9000c426021948e0219db218e80020218552631467b692a39d18ec08653045d33f9905647d9216483876220485d242945bf7f69975154d3e6128c34e869431b47d92161d5880616f9c3d08dc97225d9c5d03dc31a3144087128840e00089061548c42021866e594933608d80f623e863a5838ffa0d5924684096161e2830690c816518ec40e4cd95fe08d966a588890618e866d03dc40e588933657f883608d966a2de937e241866e310863a5838ffa0d5a1025858fae8c7a42a80192d603d95ce11a88621ee9abe30396862748a665ff463b21d89061cc87927fa865e23d894a0cc9e3a8c78d1108dd37e24194461768dee57d88ed021c426108808619e82364d5863908dc67a42782360d38ce224192368c78e2a23ca1068a983fe31c8c9607e9aa6010467b4cd8b7a3388c4210986e652593563fc8fd67228eb219e8eca3af90c51b9c2360d38ce2310890648da31e38a8d120e493f219ec5da5fc439323c93ee4f3423710983924d5823618ed0d290a833d0e4c7f20ec911508dd336341813e0d38c4252593ee5e998224f3a06e91ea2ce0819c860ea88662c38b5a2d3975e08d97e6628988662e83920a9865e32c89ae0b781820f6915e47d921649e8756201932a174c46e1539b19021cc4224193d252180868eaa47a5f597965af8f7e5cf887a11c85d260488f2197a3da7704553128842200095164d98552108867a30c936681585db3fc8fae3ed8f924c09c89154e42a54944a3000840e10984221b985da103863a12885524379669154c40e18e885a154463b18e89aa0d3923643793da4b549ab10990de522463b0d3842618e93ee869949518ec85a26a8639344d336310868a4118d1a6ca8d120479b3a53949ab0d392364fc92d518ec42650d45db6309652521808617690de63345db4f4a3aa5e5883691e96be18e82365f5834e91b98125cf83aa21a865e11c89aa1d5905248098ca472a1728f88e9a17681c20fc83b21a19d991b9c422545905e108924e108885a1b954470239f711efc7be5d84eb33fc9c8a3ac94b150dd49243a94893accfae3ac53e33cf82b54f7c1ca2d39a3d3ebcc323eb9f814cdcfb680c93354f2d382860534763390d26324fa33e89465190c64268253373ed83125a2a3be7f2a28a40d53276dd83994b7c0e2600523f2e995d9021d3d2021951538ace2a4b54e7b5f6974211c96c12fdcafe072485b30c8fa6815481f3fe88c11b0cc162c4885900fccce867400300f9db200f86c25e78bf660690d263890560ea82f64f98cd2207800232a8b722418426530948e4928e7a62692de48f8a5267098b14b7d15e4a39435478d66e576511f10296611b0c6c200f882260646c300f800224186c2251894a3fac85e7924bf700f800263948df79881172509eb900fcfea2378bf600f8116000840e478911e57d8f8e310a4424df9bcd478d0d2599511f24188f619295fe588960e0bd865e2529e3a6ca9cbd3fac40e00f8bf60458fea73a937e8224feb43488df103800200f966922eda3e6f048836f0a3ad119cff63fb95390b3cd6686b403f04580022fd8466109803d08dd1e25a787ba5d8403f00f82ce08d834e3108ce22e288ba2208e7a3fe95f648ca1923d7a1b232a9442341947651a941a0bd8c1625f87ba8919aca196927d220c90622094de23c961251294421e49e8922ec03e08d834e3108ce222e8ffa23795f648c87821e294666c38fa382d822a7cc48bb584944a5108792252972900fc2362e2890600f42cf08d88ba3e8403f0d38c420e5a162041832a00f82cd22ecfea08dcc4281f82363108faa60f91164d5a029119cbf600084661098b8a24188ba4fa94920b3c0860b348bb22e90d23e8cb8a4fb974e52580864b748bb43489064fb911e52542370d392960c28c42858983e24188f20ff88ba02a8236082935601042373e88235119c4662fd90d24faa3aa0cf5117310a1620d3820648d8ec67ff44670008bf64fba3aa1194fa3072a3a935ed7e65b384725d34bf70458e7e2fd4aaf30e8aad2fdc0022fd488b22288765bf4bf71088fa219ed0d254a41172fd800219e8d7a12893da2e291160218115445d1165e6883663797da1e498160ea9056197842626a948a91e96c1445d1161284f6369a8c467674d7b19e905d2fdc67a3d8974119ec0022fd90de19e4bf72fd8d7a3d8800243792ae2e293ee4b7808611952df60897a63388c4224188f25f9865e109a1068a99496322868691e8c468f596cd4abd0de5d340870d38ce231092de02183b28894bf735e8c420008426103983e4378bf54a0cffa8d2527f1bb878535ec00235e524f4379529) (ReplayFast.packedGroup 5 0x19d9f59021c0ce3928002439808691b8bfe072833e57a900607ecffe7c940870218906040c15603cce7e49240ef38c809e36185c212391aa3ab40cf392842603b80f28ada20e0d3800202189064fb9822525988603388220ea9236046a1765e992d60b787c26338caa47ca03e3dd843e4a8854a45a8db20f6a0020608bca4929a923a08b0e0ed98a103cc0ee31480ee00092265b3842652593ee0d3800267098ba03ca0a63a0a00663398a237487aa62140f34fb842652599c262e98220ea88225b380025e980f26338e8232aa03e0bd98a24a887aa45a9ad662140f34fb84a103bc4260d380860e480f20c688220ea869204080ee0469bbe85d985630482de07e834632a800202184565da998e34d82a606081ba0f691624568b9653a988225f989d07ee1760c0811a4ae9a420d392363ae804259381fa32582b2115854a3ce90b5040c31a03c810200088221f490e61ee885e43ba3e239e9dcd1eed0ee63641031a4831a03c800219c8eba1f4882218e8e822528fea00090e6374834e48d96ca632989e62d87aa620a0862d68e760c2830281981011eacc1a371897e2c492551a4c42600090e60cf8e7e43b94890c6c0f2109834e00080865eb944e3f887aa0c680ee115811a85d9856604854a0b78caa36ca0023d78f6a6078e7e34d431b03c96fe5eb96a211c861e00090e624e981e217a3e276840f3000808624187ba35e80f25bb8d525b991ee3ee973d03ccd7a1ee800243b90e625280f204689260d392360ea8eb634180861a497da59e979a47b865e0d18c368c796d643c8d1a01082de07e82a60c6818206e915e6258cb20f6469300090e61a48e7e5e8469335e87ba00090e61a48e7e5f8469300091ee3ee8e7e63240f30d392360008eb6021a0061a48eba03c8f7e5bb46935b098da61e8e7a388a3e21a440f30d3890680192360008eb63418eba19c9e4a218a3e276797723ac969e5f297d24b58dc65f58e823dd80f25f34eb300084723ac4fd7338897225d81ca5be820a2c290b20ff4fbb3ae84a13acd1ee4b596bd35ec7ba0008eb6109944a51093565848eb247b948643b894a52292e23ee8a6678c47bb00090ee439981639f981d0e4c00224193ee5f998221ee949623c88220e481ee8a998ce00691ee43997a663a9c822178d7a8f69de134dc85e34d4faf43b90e66364f7f5b992d647b973d3adc7c21ea97613acd0e65244e4b00090ee3928e7e5474e4b00090e65494e2b06e9a61374ccaa32c9891)) (q (ReplayFast.packedGroup 1 0xe443b7217811a5c187de1cb995e1f983021598a8d0e4d0ee597433f021800210390e6599408700090da021431b072820a3b19131033c302) (ReplayFast.packedGroup 0 0xc40e0cf80860008e7e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,17054232),(1,114357),(2,13288137905831),(3,17337741753885),(4,17338554447901),(5,268750578869790705724165124),(15,7444245411029359130),(17,16448426692230),(19,34157486272),(20,1108825956161721212425),(21,13218600484383),(24,29968112265),(31,16448426692233),(35,66975412),(38,2198555242800705986090),(40,261916201989457224854777549564937),(43,12528190827145),(46,6732192562617994),(48,32130567823),(51,12599999410835),(54,1921852881167551836689),(57,4582423495455047223),(58,196205547434194457912937476),(59,2273762495512464905),(60,34157752512),(61,17554119163055),(64,66711744),(69,6697958698940465),(78,13766483845257),(79,17556950048415),(80,8954181148801064),(84,16035036089990),(85,34157490368),(87,8811378329066123),(88,219929),(89,15828877659785),(92,32131618447),(94,53304491),(102,311990287556227868658692),(103,7259960828305030),(104,16378768200327),(106,1922161171180964876422),(107,1299467168106156550),(109,8777914768269506),(114,105667),(121,1178142605966474001853588),(122,5316995104567464966),(123,13357121610372),(124,17069458666129),(126,17557488520386),(133,27824827531),(134,14315832778760),(135,6838848415671428),(136,3735817206215810692),(139,13423693340815),(141,62490254),(142,14179607584911),(143,211743),(146,9293627406424585),(175,21223454745),(176,15238272583739411),(178,6836439740124292),(179,8178610587917481),(182,12252775786643),(188,785376304132463538710),(190,16172475043465),(198,17480965242513),(200,28501422229),(201,32125832847),(203,33483494071),(209,33349019732),(215,4600475285040749736),(216,8989158036588738),(218,10878116182552),(219,34291142295),(222,17556949271215),(225,4403268665779235474),(227,40183944),(230,17556010027183),(231,29031211655),(232,8455127412568605),(237,2337915476790514889361),(238,17209723291294),(248,10066995192540174),(252,21381065870),(253,16731107859630),(254,25543128206),(255,25543126158),(256,1206439841045081467445324),(260,25811300496),(262,12531148023336),(267,39209685029),(269,31320526473),(270,16036109831814),(272,15349721888809),(273,20079522631717),(274,17555867407042),(275,1025597568283200200196),(276,20409235473),(281,33485087426),(288,26757124263),(289,8742591882956968),(290,16036111405223),(292,17074703682728),(296,14663328543377),(311,31182112809),(317,4185964470067024423),(319,29976250409),(340,17554119155359),(341,26737658318351),(342,12530342776457),(343,8460701345586829),(344,13215379258935),(360,25809665565),(364,50412696),(367,4602484305800831682),(370,34273574542),(372,511693032010254997746555302934),(374,8989158978988738),(375,16791486146613),(390,8988393649815182),(395,8388202045202079),(397,4330223018245905449),(398,28635905689),(400,16515240059409),(401,4367733418490417319),(402,17479216169535),(410,37782047),(411,50412688),(412,17555867385489),(414,1021712954473341036601992),(415,8878991301169182),(416,2310247085608601717892),(425,16791486097968),(426,16792832002101),(427,16792828323893),(431,17344738947660),(432,2996110820121608),(433,8989016565060799),(437,23380213668425),(438,17487022115502),(439,8989434259296936),(441,14664815966901),(443,2272956331814239162006),(445,17555872908478),(446,5922471102452356),(449,2021204811648344079),(450,17350247147173),(451,7259959083209865),(455,32927468181),(457,1197013048622619718398084),(458,12462159096341),(461,17555458440846),(462,2038411621419466262),(465,16662522611887),(467,3068298541932764692),(468,34291150495),(469,10911423485731878),(470,4331880818492415166),(473,12529534827048),(478,6697630566011039),(479,2272956331818945424521),(483,4439682704594263702),(490,1117688337233120350749),(495,6415933965102105),(501,12527377613369),(502,12392094298681),(504,3698764780431397),(505,3230746234357879940),(506,4313266564174263434),(507,4367733624648847527),(508,32543462001),(510,17350644554798),(511,7048439326118534),(512,7859056560601129),(513,8918787945759932),(514,32935873173),(517,8775229331048584),(519,33476144821),(521,2291726135212464174645),(525,1959108487216916369980),(526,3429006858427067957),(527,4476028297184079921),(529,20493315102218),(530,17065817471534),(531,297684578222211583656144216207),(533,2254038814370378574365),(534,34291970773),(540,8951012513054239),(543,8457458489781791),(544,4494080773550343349),(545,17478133776942),(546,577218151754089788358166),(547,8494304110138001),(556,62740111),(557,34136996927),(558,8777914366150864),(559,33484826837),(560,33484810933),(567,13081950583868),(578,55675533),(579,16380782779533),(580,49903681),(581,25954172462),(582,4402422312391178288),(583,28368005286),(586,8953346571690030),(587,6978554304994439),(588,34276207279),(589,6732263703256712),(591,4582425770737609870),(595,25953394335),(597,25953398431),(610,12530342776463),(611,8212348083182732),(612,17556010557156),(613,15696548434117),(614,14595962014340),(615,15695473642116),(616,14250741408399),(617,34290903733),(618,17419647444658),(622,17555873963721),(625,17555460275854),(628,15833181032070),(631,8458639374359177),(635,16448428265639),(637,5911824375046506504),(640,1071787896534284404744),(641,17340691677742),(642,15833180768905),(643,4439755275993715350),(644,3843903184819522692),(645,2273154701721233337481),(646,10877012556313),(648,22860613667),(649,3391712454533980680),(650,157513921144741622433232223254),(654,17349570812974),(655,17349568164406),(656,8178677567555720),(657,8776879538801800),(658,13839371951271),(662,17143540560529),(664,8776189923376793),(665,25414952597),(666,16108059989642),(672,8777570231616681),(673,11688988263092748),(677,15965241806889),(683,8777501236892356),(687,22590070824),(688,8989365271382220),(689,98981),(691,1173570162493812407343),(692,6624438387745288),(693,11759150178277902),(694,16516866437684),(695,11759150042745870),(702,16383207118022),(703,14321487285390),(704,11426506759723),(705,16383207115918),(706,16383071587470),(718,31998188233),(719,8988604113454249),(733,41756302),(735,31333131947),(740,11971292707461705),(741,11969020535539732),(742,11970670340647444),(745,14321486209675),(746,16797136956052),(747,12389920554525),(748,34013014681),(749,16796599290004),(750,33461973640),(751,16378767154315),(752,28361698446),(757,558200063828146558086152),(765,14320815146638),(767,17551295594137),(771,17557486935697),(785,4006810749039628455),(786,4294053208595128367),(787,25682597543),(788,34273579167),(790,16661580728433),(791,34271477380),(792,8986473002528409),(798,17488096088104),(799,34290919577),(814,7154040715702963204),(818,17557489019545),(825,1154455548531271038495),(826,33484804777),(827,4439367835580972697),(828,1163827537165161588667027),(829,17488632959016),(830,219935),(831,201485),(832,8918790232984770),(835,17209454072986),(836,7331701546623630),(841,17557489020591),(848,1178133293932505732580506),(849,17555864247454),(852,17074692906030),(853,2216749712865625395217),(854,16035841395332),(858,11564229100081),(859,8989296415048869),(860,28507736741),(864,17336665145872),(867,2338007311237534287036),(871,8460704715463823),(879,8171104562339369),(885,213845),(887,16592452817583),(888,8989295878964393),(889,8989296952709826),(891,34290891956),(892,8531210907521730),(893,8495194906907300),(894,17556950045337),(901,581386830296207356271087766),(904,17074703667368),(905,29039080084),(906,32400286344),(907,34154074798),(913,32275021486),(915,34288804035),(917,13766481484425),(918,55673428),(919,17341779885096),(924,1921853866328222618151),(937,66945719),(942,34288797329),(944,4349895001157473414),(945,32397664910),(958,17487022103726),(959,32123737738),(960,4584082394396855982),(963,13286388871825),(966,3537448471198988335),(969,2182737021564630028),(978,129729),(982,17212950832818),(984,2051486117795280740390),(992,6415945644143128),(993,34291176167),(994,8458844703332933),(998,34020895420),(999,34020880053),(1000,79987126744439153383171782828965526),(1003,33885844033),(1008,8772542816397457),(1009,4548368742477023380),(1010,7612835750556305),(1011,17350658468020),(1012,1192346509959135426065551),(1013,8986884503841937),(1024,22590074920),(1030,51199120),(1031,34276210863),(1033,6777820216998013496),(1037,65399016),(1041,32931145907),(1046,14252498304657),(1050,17419776673986),(1055,17556538482335),(1066,1681504389567666732057),(1069,34291182830),(1070,34291182782),(1071,17557486160066),(1072,34290130110),(1085,7081983121665035268),(1086,32139219112),(1087,7172055114212445188),(1088,203625),(1089,6836715155430540),(1090,16449638321798),(1091,276136600307031751799606276),(1092,14816060118673427),(1094,203529),(1095,17063668103697),(1096,10703760611107368),(1097,4494045310533587097),(1098,150285),(1099,6146009968129091592),(1100,17487010552974),(1101,20438859293),(1102,28357499529),(1103,302808701339180123039216665),(1104,7588219999861902358),(1105,14539743944270877),(1106,204565),(1108,4475982331013661),(1109,491865409691184547768328),(1110,215893),(1113,219933),(1114,221981),(1115,13833189533829),(1119,33461973652),(1121,201509),(1122,170825),(1123,8953905197146152),(1124,2272955696431133692548),(1125,28635902614),(1126,960764735757178124825),(1128,62771935),(1129,16520778424461),(1132,217897),(1134,2843054472614098266644),(1135,213885),(1136,66945711),(1137,34290913433),(1142,32128194191),(1143,98997),(1144,4348764152375090314),(1145,213813),(1146,215861),(1147,4263158111562269),(1149,211767),(1151,215863),(1154,8177645703238280),(1156,4331669437093847689),(1158,17419512408729),(1162,17487425035950),(1163,2217922979063415008942),(1164,33484825289),(1165,21380014731),(1166,8670639898856598),(1167,4348802641728185489),(1168,23381421615641),(1169,33468265108),(1170,34156437696),(1174,785376304128700459016),(1175,17212682104501),(1176,219977),(1177,185125),(1179,174925),(1180,7083676930625537058),(1181,11725002245191740),(1182,211791),(1183,1163753641889510270259350),(1184,17136699139225),(1185,217935),(1186,31452649103),(1188,5588619562386745881),(1189,33460399252),(1190,610481413099077338155269775),(1191,16447353732758),(1193,24199113351),(1194,7732475925962986522),(1195,17478130631214),(1196,199535),(1197,4330823359679242889),(1198,64828040),(1199,2217381560155772361868),(1200,10915890115400217),(1201,3501489288103136388),(1202,50691253),(1203,8989227152670865),(1204,8989158429780633),(1205,7507623408116362),(1207,13751690736137),(1209,1984826306456751172),(1210,4439367835569164935),(1211,4439367835577029255),(1212,2033040465814479519377),(1213,217969),(1214,13237654558633497),(1215,2310156276534588028047),(1217,17143959761079),(1220,17139657445573),(1221,5931002543137140792),(1222,8777913276649094),(1223,12530343027333),(1224,7259960828305033),(1225,8988814572872879),(1228,8773300747840137),(1229,33476143769),(1230,2843487138755087724085),(1233,17488625576001),(1234,8531142187272387),(1235,31182098473),(1236,3284188394822056473),(1238,32252174448),(1239,8595173534886425),(1240,12390752086045),(1242,8774266174386734),(1248,8777776389260469),(1252,1126911603785847813132),(1254,1126334332071501910554),(1255,16513910192665),(1257,33348768424),(1258,19596479599124),(1262,8777708744574121),(1263,32122162831),(1265,17480430476334),(1266,4494080773813004969),(1269,8777427529556052),(1271,32408962705),(1272,16592704706696),(1277,1876493624525753364),(1282,2202018058281445919),(1288,2181857343817667615),(1289,5606776901844112410),(1290,8777430504675472),(1294,3947871805906959),(1295,20218434833935),(1300,13237654550507049),(1304,8458432946446417),(1305,32930621074),(1307,203557),(1308,14592735259268),(1311,14175569224269),(1319,50409616),(1321,7472301440264725),(1325,2290680455261653330456),(1326,6132946891992606),(1329,32244007452),(1333,14321475986060),(1334,4582073167068590649),(1335,17135624611481),(1340,4493230702328089732),(1341,34290919623),(1345,8671255282406038),(1355,33887979200),(1358,32543984834),(1368,7048439057683078),(1370,1163919967880626135184022),(1374,33876392477),(1375,34290913481),(1377,34290893502),(1382,17350658477780),(1384,2051487105161052909223),(1396,23376050819604),(1399,24607800974),(1400,14252096430734),(1402,17557488230047),(1403,2289908344344034845),(1404,6627193233942674),(1405,33484271257),(1406,2959572290268838425),(1409,17548074373785),(1413,14868013200017),(1414,7444350964144305695),(1415,17144231350473),(1418,4331843912636899470),(1422,17557084275375),(1429,12254117390896),(1430,2328784010740611795124),(1436,7048441743351945),(1438,123075),(1439,31320001161),(1445,17139789556372),(1452,17138171857049),(1453,17143948734118),(1460,8883605860083881),(1461,28628559496),(1463,33480855193),(1469,13351212358278),(1479,4402417356131045944),(1480,32245084700),(1481,8777707669270722),(1483,14319869312144),(1484,2996179539890708),(1485,3392699552106569252),(1486,17340695372334),(1492,17475181231645),(1497,34291969262),(1498,4476207521075644552),(1500,6415947788213799),(1501,34132786201),(1504,9638992945679),(1505,7048441742037636),(1514,34276210871),(1517,4186388964260782212),(1519,10915478337514015),(1520,34132799614),(1530,8458018987737105),(1533,3811454284453059009050),(1534,21246276637),(1535,16589230005905),(1539,12531150970023),(1549,13080230441617),(1551,33467740819),(1552,16383072345223),(1557,27022144150),(1559,19335493657),(1560,8493685769052814),(1561,16860475116164),(1562,2217291270726193809933),(1563,15898402441860),(1564,199467),(1571,28506688165),(1583,7259957204163209),(1595,11091683547592764),(1597,14321480180364),(1598,7612285994742417),(1599,6489096157701104168),(1601,1155123346674011094557),(1602,8388202044153489),(1603,1737062235410834150415),(1605,28506649177),(1606,12389939706392),(1607,33886691532),(1608,62771923),(1609,34288008375),(1610,34276208308),(1611,5921439236297348),(1612,29175148210),(1613,24203315844),(1614,12943599686284),(1615,34139094079),(1616,2217904083270107237513),(1617,34021934263),(1618,4440174804361358482),(1620,30780246152),(1621,6132957785692806),(1622,14321483865745),(1624,50157199),(1625,19661703626254),(1627,28507738309),(1628,295536007888346133676176406),(1629,17557085610705),(1630,16588411839116),(1631,17556950057647),(1632,11978432912009),(1634,6415941481293865),(1635,6415535634980488),(1636,32128194186),(1637,2051487103507484191878),(1638,3736100264967216262),(1640,13766353039497),(1641,17350658477748),(1643,16451776092296),(1644,34141666847),(1647,23380213643801),(1649,16383071298190),(1650,4602590134457166511),(1652,16516072374833),(1653,17074703682760),(1655,4476031122205385353),(1656,4186777297999651369),(1658,576997368096435623181838),(1659,34291178679),(1662,34288791215),(1663,3027305320353377849926),(1664,8918513877615797),(1665,17345809543797),(1668,8142873914863257),(1670,4602520040456679065),(1671,27971101320),(1672,39879199),(1673,14162528581647),(1675,302676207383063020954211357),(1676,16588946611340),(1677,34291150511),(1679,62496963),(1680,24337789573),(1681,34290911897),(1683,4602590409746652866),(1684,3500960628495944836),(1688,16588946610312),(1691,16794286620),(1696,16042563047592),(1697,1135576492449437673150094),(1698,5174429134292276250),(1700,14316374139532),(1701,10066998415078414),(1702,4602555225914585292),(1703,4602484650328288414),(1704,16036109568655),(1706,6415535501550220),(1708,17488083505192),(1709,10915477798539807),(1712,15829951401615),(1715,5121341349944113690),(1716,27025814161),(1718,28507736713),(1719,27567399560),(1720,1996002546301737705101),(1722,6835820727701638),(1723,6768476851088526),(1725,7469542597233176),(1726,6626366313537161),(1727,28507736708),(1729,20217631886863),(1730,4602273200239379634),(1731,55404723),(1733,3537448199273871401),(1736,3212414830327654950),(1738,24474904213),(1739,5005819829559822),(1741,27955371141),(1744,17416687291012),(1745,5851894029242888),(1747,14252096437905),(1748,34288009911),(1749,34157396508),(1753,15828877396617),(1754,8386960110411272),(1756,16930540704391),(1757,34289608370),(1758,27432946341),(1760,32946113747),(1762,8460704588861608),(1763,17557215627458),(1764,16449637535366),(1765,16383072373901),(1766,17556937457305),(1769,32122949799),(1774,7444102608460735510),(1776,17144362944706),(1777,14252499099281),(1778,34022468244),(1780,4584113442948152887),(1782,3392558815444488733),(1783,13766481745545),(1784,2273100658525699920039),(1799,4403688948722071564),(1805,7436843799831081),(1808,34021152444),(1811,2199384540940044624943),(1813,33318822458),(1815,16382399448718),(1824,1792763290872948532358),(1826,34290916532),(1829,30780247176),(1843,7330603511881781),(1844,7047339142615686),(1848,4584434717402152089),(1857,8989365674029260),(1858,17486879218855),(1859,8773508649530001),(1864,14315974336553),(1865,6270453623053863),(1874,295549879262406674904003606),(1877,17140733536921),(1887,11565311006345),(1892,14816888787592230),(1893,17338547059225),(1899,4494292637446152386),(1905,12006477221902396),(1908,3428585057472503337),(1921,33484288183),(1949,7297272013985928),(1951,4494115953346693256),(1971,50687647),(1974,17349581853388),(1975,6627054319638660),(1989,20079519484429),(1990,40026002959),(1993,34020641986),(1994,8742592823282888),(1996,25543124622),(1997,33460399240),(2000,16589229743775),(2001,27836912270),(2004,34291965118),(2005,13357121608836),(2006,23932512403),(2007,45700751),(2008,17209454042763),(2009,4476030912020434056),(2011,8811376985584781),(2013,1034821363151129550852),(2015,3681070253720017546),(2018,16178931147930),(2019,65392839),(2020,26488164517),(2021,199463),(2023,5660817893913029149),(2024,66421429),(2025,12530343563431),(2027,17419637979317),(2028,156453),(2029,34291969214),(2030,15828877659791),(2031,4439367835572841607),(2032,15696548432516),(2033,17138985554577),(2035,2356453985700156376233),(2036,4511425704497862283),(2037,8953355324447911),(2038,17556679805122),(2041,213819),(2042,2289908344344033814),(2044,295535712162958065967576086),(2045,302789267080645841015813142),(2047,6836301899043977),(2048,1118157804029904973844),(2049,27017948305),(2050,11971292707437081),(2051,8953355317894287),(2052,28628561044),(2053,28636426900),(2054,34291942071),(2055,8916930101082778),(2056,8777846451187913),(2057,8988394725660298),(2059,34291970750),(2060,65398935),(2062,11548799724179985),(2064,11634164964492),(2066,16588411839118),(2068,850138279326084241416),(2069,34290919640),(2070,4494256488447059094),(2076,34022478005),(2077,11056628142729757),(2078,33481125529),(2079,17419504545461),(2080,5844461451760145),(2083,2338006959670036639938),(2087,25250002992),(2089,28636441241),(2090,17350251357876),(2091,8989158435554485),(2092,8460291861991589),(2094,195413),(2095,17488607769104),(2096,27019522705),(2097,1163753641890543205946500),(2099,491976252532953694112836),(2100,8670227180917398),(2102,17557488526018),(2103,5588619561984085017),(2104,5921439235773062),(2106,17144231355081),(2107,28367202948),(2111,9434636551461380),(2112,33468265096),(2113,25543128217),(2114,17557489016479),(2115,14595962014361),(2116,4566243645827679420),(2117,14321487286926),(2118,33484826777),(2119,2198916658883004014218),(2122,3212407602299559465),(2124,7047339143139972),(2125,34288004767),(2126,7050432593597062),(2127,34273584287),(2128,3212414818382015017),(2129,33201667738),(2130,15695473642125),(2131,6795093470842489864),(2134,7613181492802198),(2135,8989434394805423),(2136,29032788616),(2138,17549555482265),(2139,34291184366),(2140,34291970798),(2141,22722979985),(2143,34290913496),(2144,33484300969),(2145,66945695),(2146,15965644468881),(2147,17143552896681),(2148,17144230531737),(2150,34154281593),(2154,29039080072),(2155,8178604277584548),(2157,17480698911902),(2158,6341509422790670),(2159,4087239075467788),(2161,27432946313),(2162,8988677133934274),(2163,33472999081),(2164,32132910735),(2167,17062864681496),(2168,8988951878158530),(2170,8989157364958398),(2171,1921998826287517700668),(2172,17488635047960),(2173,34290916542),(2175,25953398447),(2176,7047339142091398),(2177,6415535634976902),(2178,17556547402927),(2179,27025822361),(2180,4472477100292633),(2182,34139075191),(2183,65399013),(2184,29980716206),(2186,8989434381430425),(2187,1071499419523528271884),(2188,7332601490144943),(2189,8213862748890262),(2190,34157425210),(2192,4403895599917593),(2194,8989158441341634),(2195,520199608588817691063318),(2197,3958955616224134599190),(2198,7047339143142025),(2199,17557085586079),(2200,34282504863),(2201,13286388870289),(2203,13286388872337),(2205,8989226218652862),(2207,14038137640073),(2208,8460701361315983),(2209,1034911435143676960772),(2210,31326309001),(2211,4261370867760654),(2212,4406369501080095),(2213,34124132892),(2214,34157425180),(2215,4494115953346694308),(2217,49888915),(2218,14321487258247),(2219,4494115953349841574),(2221,66940575),(2222,7259957204163206),(2223,6837401410671753),(2224,6837813727534724),(2225,8988401584932030),(2227,24607800977),(2228,13659241554661392),(2229,27702433418),(2230,11056491107476509),(2231,2051487103508289498246),(2234,17549015738547),(2237,27417975433),(2238,50687663),(2239,17555470255294),(2240,32930621063),(2241,17556679805061),(2243,2183901133802596893),(2247,14657823253125),(2248,21244179485),(2249,24467546166),(2250,22588497960),(2252,17556679805063),(2256,6625946055496231),(2257,4185189390202458662),(2259,17136699139222),(2260,7048439730082438),(2261,17144220045977),(2263,33484819160),(2264,31328406153),(2265,16592452820682),(2266,34022468292),(2267,13766483585673),(2269,17349583161548),(2270,3392558803611570697),(2272,13219820810903),(2273,13449173369910831),(2274,8178469798251177),(2275,2021521471400058893),(2276,8775843361131652),(2277,33484820633),(2280,34022485698),(2282,8774264563774097),(2284,6885977045511994415),(2286,7191376240384649),(2289,17133872688273),(2290,16039071025805),(2296,8989425383592103),(2299,2292126543291641391),(2300,16449638322343),(2301,4602447396448325799),(2302,850138490570293909512),(2303,3392699689545523247),(2306,161934221715950982424295598477862),(2308,1736990112672211292710),(2309,11970670339854868),(2311,17557220594370),(2312,33484820693),(2318,50683551),(2319,4422058845461389506),(2320,33483509464),(2321,4150924769017024153),(2322,8672216411090069),(2325,5850783776262676),(2326,5300705638887996957),(2327,6415945239127088),(2328,8460289044455561),(2330,17138171854489),(2333,8918859485653692),(2334,17133874262673)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31544,get4 s31544 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31544 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x711555b55680025c65407501800251652e34b8a3fd5c0c07661956fb407925509bc26e6fe56db25688ce2368e5d050c1425b696c55bcd2565d99ab15bac96259b56db43296cd285c4ea1389ec5144d02a40b8511135c4d674d451328590f113bc4ee14444f713d84ea1399bb15afd6be72e56d377b8516773451376885126d756bf0f29bf942cdc026aea2360e283ca73544ef42c9b8613b9e4942cc4e642c56930a49455135c4d61349e49575d5d66f5825a6c9562f58b97414e3cc5a4e34e5301d8eb228b8b6a04c8e5261050a342897595a2c3ee16c56870fc85b143ad5a643a95c1594dbee6d7827677a53f333780764fc90f1550d6aa0009541589d84600095b9482c8ea19b50d759496c13ebd6263eb50a743590a53c0c00253f841e5154a4730e8a464828f015a0d71659dc002555566f54f80025a9565b0318e15281ca065c556535a990ea5b2564f5b796474108c3a04e563754990ce54a50d743598e643398e1435d0d643898e958bd7464389749589d44661290ea638544743b9445584ddea78885c27c144db136a41277344db58484da8de9d59584db4a1359b9d580c0be0675577143a1f64954b23417899b2668b2262c98b64399831266c99a60945cf55d9825171db6e1719bb5142c5ce1429ec61359d75266d87e4399881265c99a265801a34284c1576df0a7c69c71553d54e6ed44f37be9de613c9ebd434dbd670c9c7234f9c29143d6ca5a990d25b3450b8d085cd141c50675d9b4a1479d59141c50e141850a6ec450f7b1850e6e755d7093826e6cc534701d9b6602ca39291052674d1983935bcff285b90367e38dae35b4d7f75e9c2a1759d6934fcd7e34f8dca4999f15564ccaa85b558b91084c955dd882434988555cd99a1328c8e36990b5553db6e7c69b31221d7162219749171c5c26d745bb55385c677c85ba78a554f7869ef21709de1430cbee33799264308be6311554b3958b4662f45cf77b9d1a1429dcd171c5ce1719d8d551cd0625f93451afc6be626553717c80f5546de6e792895213c85fe76855073b5934a87253034c0a1ce47c428b0a29b85098c26271154fb6fe94eb0939c45539c2a215050db56995be43695c5530ceea07285f287a548352081bd52cc02a0078135526cf9222f421b09c8219520c06e14e547b56995be43995c14e0c9624924e4b049841135ecd8a3669041355cd5635e86361889459355d41e35596a9356c07635690364e09865356c0763568e4a28c9382815546b788859277a545f337853a881836e7ef459778485967ae487f248887e58d5447438984d50ec96201354375b490354fccff248c53ef7be9c6a50e9de54f4dc0e0949c6921cc87258b53cf515983a6098b2e87b537f338a0c54d5d3ee4fa90d24ed532b25294554c0c9e281e91f1167c59e1fe505f41794554badc1613a9bed4b8d2e270e859270c52e3166990d4a2db321669b6d09cc28e09c9c11097c25e6eb826a6cc51f314f8da286b49e32788549167d1f2187859d47cd45618896a51bec0761be4faf6118fae63550c747c982d251d0c67928946569525716796a5321d1160134bef2fb8c8642d507341c9b8e8b184a612788ed222c342222492b24a9755493c8e264952272f88be6485cdae878520f6d595a547cd8a2434989d16ac5aa77c85a671d51cb8a695bd46ac16e17b80b9460ddf67798b8e72851631b79249086db260a08219431c962431515f2f88b09449e0be52341172488115448cd026f090422f88dad445d03685b8ff241b965943cc13204e8c424ba50c725295a5146c51a1399ded42cc4e26e745131449dcd212d74e2129749429d8d686698d9167c59e5b1505f52490e6523500f7b29e127c69c593facfea6ec85127b14feb14685166e74a270a18a25167d0e65b2409b026859e1669c753eede6e1429e4916ac5aa16d9c313e0d0b63dfcda61324f7725c9c5d097c28e0979c6d3cedc6a7119c76719842e7ec912133bcc4238b99823fc8ced394c0aa3944eb328b8eb13adc5fe1d64eb33ce8e4939ecf3e91841eb155918210b41470519b0602981e9394c29e04c48470528845392cd8a14da0b1374cd628524d7b241861e18d4d6b5ee971611c96a51efcf821e987bd34dd9d25a998461899715346d82e341d83a25f9825190cd06190984618f96a5341d48a35a9455271c8ea3b389c521ec06e64b486f31c8c6e23a8d0521ac87a21b954e21a954921ed592554889255d486f21b887a55c4d0785190b932ace524a24c1360897e6224974d2a3d50e6bd950905ece4205e9fd215a4a633109d05286cff250a9a99249c96216c436b2498369278c06e5ed49271018a19208c40659a44ff13f86ed1f7d6de44947d30609a911f0c29614e47bb10294911dec40a599472f102948d1c9c40a512469306e9a3119dc8ca1de448f1f1879a5a744232328ce229840031088001117d00e541442705982a9103c4561504393115885e1c9433f1178df506aca5e2d0a2aa06a40876e19e6a2789e65) (ReplayFast.packedGroup 6 0x26ec0a613b807616e80ee4d589ba02a89ca0a78f423818e02376967e04d953a1198a173e5a119272c0aa4d580761b189c21199232864a131270c0768e4846641046c73818e0204c44ef02985ba1b18d6603b804e85b8e3a13b821a435845602344ef013906e13b8dea22ed34a2a044ef13b90d51b1c5ba03b80a61b1821a15188b926ed2e21848885259cf0248348bb143953e000938635b46c716e80ee0298d663818f3e3769a3e0d884ee14345bb03b80a635985ba39f90363e38e6a4488d224d244f701da07264d421b13d821a76845bb03ba1720298e7e6338e921b1853638388ba2598b5e083820a28185ba60488fd259c0a603b8e7e1b1853638388ba16082b522ece921608b6e068844e52246c739a80a639f98ce03b8d6622e86c601d98aa59f829e8e48faa68f972522ece6a3a48e7e63380ee0298d661b1807659f992e39e88ba48648477998a7a79a477f3e29c0d1b1c4ee59b461f000846343795c503bc96211880ee171cfae59e90bd170de723c29e6d146cf163c89f09086c4f6086446303b93810a3dc1a6fd9f1a6f5421b1469b5d07fca165b441a30869b866fe827679a40ef25880a635980b607f80ee4f784563989fda3bf40ef06881fe02d909e029858239f952e41780ee3d08d663a08e627f6828e42d8aea6e389c22d840ef1338f0614d8f3e08680ee59441a302d823606841ff02d80a63598e7e54b86f606886c63a08e627f690b6323906e51e800260b81fe1fe84620a78f42187961237c81bd118c0a602d8e7e07f87fa17092561b185c61df851907fc0a602d8e7e3598582495952e06886c63989fda42d947a000808e1189b8e0918cde3c1858e07fa2c2259829e3d08dde04d834a0c096be19490b247384e261c9df276388466fb49671b18e7e495934e1dfc5824f846c73598e7e54b86f649585824178e823989fda42d8c8e41b947a000982e0649bfa4ba8f3e37c9c121878b211a7c2866c9461f2be86c6272a1e10aed45600090d9029c61e16280a60ae877e258869d1dfce065398f410aec962029858a18782ba1a7c7c263342bb029858a18793de02d81a20a6829672582333d093de398892906fd8262c49831068d2e218498c21fe40b739f8155029c9620ae80a685b906e38ea17202d858a18798ce0688aa625941a33fc9d062988ac230ea25a72540a702d82ba16281be06880a62a68aa608c92e216e815a236a11d08cc58a2a99a3e58b97663998e867f640a70ae81be06880b616280a658b92e216e815a2369f7d029c2ba06f81a286180a608b90bd029c2ba06f81a202d861e4b8942e096853e4b884ce02941bf02d82ba2fb8cde16298ce3eb815a7d490625d98c0206f8e663a19f6e6e5a3320fa823106fc0b616298ce18781be8bd854106fcd4e0ae80b63eb976616298ce0568e6a8c181bd0a4d9d63008be66b8428f7f6921502dc96202d40ef7809e7203b9b85068c8d618340b70ae858a187828e381a16e37e8f421508aa601b81a202da13226e98bd02dcc8e3fc8bee337823636b80b630e877d02dc12e2d880b62c241a301b861204f81a2056a13226e82310a3ce820a4858a1878e7e1fe905e4b8a2f617085421718f3e0a396110a4c69e187428b0a4828924adfda2b4469f16286126248539029e28a39e80a624a97410aec9620ae444f24a869d0aec2ba1134d4b25296910aec2ba288ce92013496768fa29d24acf123ca9e711a7de6a3c59f05113c2ba187858a633815a52042bb258861e39f8156381853d053c92a5ce974d029ca2277a9d727889f0671b9ef67b08d8638c943e029814e259806a352919e113927243d86961a78f460ae868e7a8562b87d975938fce3e58a4daf3fc8bea301a35e36b9b8d643caa6286461f258861d637cd5e88758d754a841e57158d3525948a4339491363cd02363461f59b858a18798ce136829662958cf4b8861228158ab02a81a24b88a05629c642135c4d6768461f187966d5bcdab27f696f1187d8a6136850a3cf9a3e1878e7e62a9afa4b858c38369765187c50a3cf9a3e6298e7e62a85c2187862251545c37689e021709e7162ac88689287f9629d8a659b4e7379a8e7277a58a716284da18498933a0a2f542fce8a42f5877340a111281d7423548a0685c92af4ab9715032c0ca1224c4b3658491026c09a31258673658da65b78cea278518f5d0918e52286223124feb3699ac1147cfea79b9e4a1479b85610c55a1414fbb5d0918e52286223ee9d35596c5fe256528b13f9c3669d40536e19c467929e6679b902201442634a29b85097c25e0989b85032cd9605480ca5964e17365815212280ca0318d4e38550a381e9645175c5d6428581384085b15fcc07602c86fa68481315f5e39241057b3402a3e15e5c51257d575f492975b7d48fad5d5e07a5b784c95cfd4565cac0025004eff02390b52b4cde242d417732681763bf425b0968ad15c6d2e25565707000945509bc26e6e14a270558ece1fe45a71699c6d098c26279a425b289825a)) (q (ReplayFast.packedGroup 6 0x2b48c0240a9c4288c4ad304a80a6013807a38d8d8a38b88723bb820e182827635398763408c6a40e8be288c4a43160853921cc12a03080a601e8e362908e2e3bc8d9a21c85462a7c53e410a39601d8c3a84c487301e8a4238b80c2029853e21c807a2908e2e030812a14f80a638d8ef23668cea2a7856e3a492e22db81fe11a94312a7c07a2908e2e06780c1290c96204a80c2029807a38d804e26e8ad217d8b861628d6629080aa01d853640d908e3e3855636690428e594f1290ce360688aee8a08eee2da8a9e3628c3a2904b872b480a60138e928bd858214e80c12b4c0a626e804e04a807a38d8ad257581fe3a28e9239e942a2d98ee6272a08d2b4c0a6013812a030807a38d98de0678d8a3838e921608b6e14e82768ee8c422adcd025c94557013934a61d42834218d0d04ac0a64e040c325880c20a080a601e804e59b8ab61558582359804e38d8e2e3628eee08382262bb89ba09c967e01d812a4868fee4d29bc12add66e38d850a38b8d8a3bb820e62940c303096e925ccfa6242446b25c8f2a3c79e6d030c46a0a080a601e850a359810a15b92e22ada072030814d2ade0720134aaf4ab9559291d06a3d69f2525dc1ca2d79bc2587497379a8f227c0446b11a8282029807a38d8d4e38b8d8a43e8eee6f18b4a5788e9609d888731a987521cc56e4b8814d03bc0ee40c8f8e4e38d0111ac96211a4747096941911ac282029804e59b846a1428557359a072042446b02989ba01e846a16095d63ac81fd11ac07a38d80a63628eee43e9f4659b84da39e8e725898f2a135428301e93a60298c7a1428d66429810a7e8924909add7610b9ef9095dbe610b9c0d017c05e83f8a7a788855677a41ff09a8282095419f160853d05bcc826fe410b142821a01d8469030c1fe54640a7258807a3cd8f32029874639f8e763a081564d58886431887202a80c2160856e270846648c90428e285ce30c88465519de61649e1d030c0a601e874621c80aa39f81564048e8243181724d58e763cd8f323c18e36142850e624858a05b8466067810a048a2be030a1c61738b8618a954630c861a4df8ec234c462b7039de675b8d3e7be419f02a90c62219356055819e8d98d321869ada211932a18a8aae4f3487339f8e8243181563cd8f3238d821a291850e15085826de81a221182b64ca474702981c201e8f363cc86063b481ca39f8e763a08156431897203480aa25d807616089c21d18466186a192410923240d9fc24998bea173a1321c281461b08782081864a21c4977029897201e8e8217da2f6162497339f807a3cc821a151850d211c8466fe41477bb9c0a29e9ee9029c07a3cd8f3238d82760298d661608e7e15b8e8205592e24319bc222187461868d7248c85ce051954671a49473cc853d20ddf3216c414749985ce55188367999c0e7799efa4f48145186cc323e4903109dc97225d8bf5029c07a3cc853e029426b09a9bd5029c07a3cc894501ec962029856e09d80a62b4962a65882762b480a6390823601e85aa3eba16e41ba29d16ac23642f407b08d8ad209d8bee33780a63908dae4358fae1429eda1368ff285b8d4e3798c6e3239b8e15d8d922c2807a023861a28185aa135461b08d856618685b260f9ffd01ed0f201e8b6a2ad4daf2b4827685c8d8745889452b4c2760298ad239d85ed2b4cad20298276390823614f8d4e24a4ad339d827602985ee08d8e7e15d8e822b4a24a489a17d2b4d25614284da2b48f3e8a28e726c58a7a1af45ef39f8afa54b959217ba1f52bed9628bf4257711825679a480304685b109dc96209d469f4e7951d09dc276146869e0298e42492804e4f6880109adbfa09a9c11200d8de20049bb522945643794951a7c0a615b8af909bc26e26e869d00ac02a8804afb09d853e2be4c831429da274d8d3e79b4b2309e94e92bece7e09d850a258850d251c50a59b4803448903509dc0a615b8275170d0ce5e94277258827513bdd362119c46799805a10b912a83f42830a0825271b42771708d4e0298e4204082760138e922be88023838dea2ba8b5e0a784ed200cafa17082760138e928a280a615d8102353966e2009b162b48b2228b8b5e0a78e1a3fd8d922c28c6a3208c8e426902e816a36e6f6894535bc94a8274b231138e7229e98952bec5c209d804e3a48e7a2bac44e589427704085c20298f3e09d8e7239f85763a0a28a4319b1629e8ad36fe9bee1349be5170c96217049cb34b9349170c4da14e966d09dce0659b4273170827679a82726eb427709d82826e149bb09e826d170dbfa09c9b25146c51a17045bb6fe9bee1389c0113bc23641a8d026f0909a40e8c6a45740ef3fb938e6f040a725880ee0298d6616e84ee01d89ba633804e62a8ff285b8ac231b8c8e1608a9a14d967e272829e68f8ab6379a36275581352a6cff229884564454a6301d97d5272e16e01d853604c8e5268fa41d26ec0a613b80ee26e89ca4f7a24a35b49cb85b8c8e3fc8bee01d93f214d8dfa35b957e84c8f75) (ReplayFast.packedGroup 6 0x9d8d4e3eb8e0e6488d8a1fc8ff23378eea05294c2154858a64e845a5268412310838e33c83290a4c0fa0ab414b3538536530858903ec0fa01780c22588fae2868a922a88ff201e8e363a3814a28e92e205d81ea2da8ef630e8d7907acede54141772e0906e19390b9052c0fa01780c22588fae3fc807a3ba814a1828b6a23aa35610440fb25880c23eb805e01e8e360a9811a03e8e8e2a88b422a481ca05d8a3a3bd92e2347a2ae16c8dee1938bf24a74177046805e15485b103ec2a604889620308fae017807a38d8e966479d062d78d16359a2ae2f68c323ba8ae21628cde0238cc605d40c301e80c203e8d8a06741a30a598bd03ece9203e414b3ba81ca54d40fb030858203e81a215d814a11a85428bd89625c6414b01e8e360688ef6030814a258858203e81ea2bd829235488ba8bd85760a28a0d0a4c05e337807a383853a01ba13233b9a763529ae507ac0c20688576052807a38d8962017858203e82764b88d523fc8e0e14ea3ba340a119068c14a030858206885428bd80c215d8962017920a18241a301e805e3ba814a2589062030858203e8576068860680b829242e41a3133860a23a81a238388ba392825d068e3ca5189dea7bd9d7271b81ea788414b05280c215d896216096821f092e1052c07a0308582052807a01780fa258a10a80b860620082b103ec0c2017807a2a9858203e8d8a3b789de15040fb0308aa6258805e01e8e3603e8b668a08b6e3ba85764b88d524e58ff250a8e0e8d7a08d03ec0c216082a214e40c3258807a03e8706068858a0308d8a11a88b226840c3068858a01e88b201e8e360308ef6017870603e896209d81fe21f88b9068c706030896201e8e360688b7d268c1fe50141a31c180fa25881a222e827214d8ad1068c56e01e805e3b7870603e80c22688af62bc81a21c1877f11a896258941a301e8e3603080fa1c18d6615b89a2017a02e3fc845614d992221389ca06888063409486846942e0c8877d268c1fe20fd2e250b470703e80c201790622588cde01e87061628e922d9a2822db8ede2b889a222e95d639e883e4269b8205e483f22e908e2c89bfa707883d268e02e383812a4239b82193470703e80c2258805e01e8e363a4856e2d9a2822db8ede4b88d524e58e0e340812903ec07a1c180fa05247071c180c2258807a38d89a22dfcef63628ad311a9625290d87a6258b1262b4a0f51a9e69268c0c225880fa3548706246820a20082b5246c56e4b84707030807a38d87063bd8d8a246807a38d80c21c18ef6362896203e8d5215b92e20a785451c1c0c225880fa354805e01e8ede2bb8b4a4b899d615b853d18ac3fe16c42d359e9f2503ec24603084ce01e8e3640482d203e858a2688ef6362854211a81223a488b235da1c603a862a434870677b9bee61a9de9268c0fa16282d2017807a38d8ede22c827621fcd0271094f62bf40fb0b4805e030807a21f82ae3a48e363bd8d8a80b906233782b603ea17e40d8bda42392fe7d883ea090487f0b480c2258805e01e8e363b7887e080c1f608282023b78d6680b906238d845a2728d02693868223b487f09d82aa340853640d42d3030807a38d82d221f8ef6362891b15081223a48b5d21fc2d20308962017807a3b78ae22bb82a6046858a017807a14fa02e2df864e31c908e80c96850b4c05e030807a38d82d23bd8d8a3a485650b4cd660178ff2258807a38d8ede2d09fc62bb845615b9b7a4b8845a8da93963408a4659d970a5b8970e5c4955225f82f651c9ce5030c962017807a3ba8ee20b4887e22e8e922d980c207f860602948bb522945643b948d21fc07a0178eea0728ee2418887e22e81fa42e48bb18182ad21fc07a0178ee23ba8e3621f858a17c875a3a192b6725487f01e805e3ba8ee202986063a492bd21cd4fe1ed97b9169c00256f42d301e805e3ba81ca3b890622588cde38da10a3fca02e18185f2238858a359839a61d8d022e089aa33084561a182d216982ae19b45a72d78a0e25d44ef38d8d8a43e8ef62bd8815052c53e14e8d8a67740eb13b9bf9027cf2a1699de9012c05e3fc807a1fc88725269da27809b866fe9e6a623814a012809e02180e921ccf2a51a477f24691821649e1e72b8b8e78b464f33790ae05d456755f8b5d117d8de3a5412b3fc961d030c58a17d81fd029ce363598759017c0a6258804e159887204a80c201e8e36637854614f9036067811a048908e3e98f8e623856e1558e9236690422fa88ba11a9896211805e3be974226892e1017c246133858e193877e47391d233f805e1818206117814621f97d9017d3ee29e805e71b48bb02989620138566030854614f812a40d8e9201e8e3642398de3e3855621c856e048829e2d792e23b98aad159c96215948370b48685159ca42029807a38b887238d8d8a3bb820e030812a3538ad2046853616285f222e856634b88368af4ad329080a601e887238d8d8a66b8eed290c0a6013807a38b887238d8d8a3bb820e04a80c229082a215d860a))) (q (q (ReplayFast.packedGroup 6 0x50640eb01e804a3cc80ba142805e3b3809e15d92e25a3804a01e894602ec582027c082017807a0128eca3b3809e02e858a4c8807a0128f3202e850a3cd81fe14f810902ec09e020804a017807a3cd8e4e3b28ece38d8d662649fda1bd8b8202e823a23680ea4fc8e7e417859e6fe827e79a40eb01e804a0178eca0208ece3cd8e4e35986f602e809e35b8e367f68f322a7823a23688b239f8e8203a8a2660b8a0e04acb1a60c40bb01e804a3cd81fe01780823b380b9027c04a01e8f363cc8272086809e150810b0209419027c07a0128f360178082027827203acf363938d661bd8ece3b2823a0fa88da2648b8238d9fda3af9b8e3cc8cde39f8e82417861a3f4409f01e804a3cc821a3cd8272020805e3b3809e246941102ec56e20f409f01e80c20124083017807a0128ece3cc80ba03a808216085760a5850a042408301e808202789620128d6602e80ea3a08e7e017807a3cd8e4e3cc808202a89c215b8a2628392561af86f638d9fda3af8eca3378d6e16e81be29e811e13c8d72282968a48e40eb02e807a0128f32086966e017807a01280ba3cc821a3d296d902ec07a012805e3b380ba15d80c20a592e22588d6e5c540c33cc854502ec07a020809e020896202e812201e804a35b805e3b28f3639f8e8215b80c2289982e06f8a0d030c07a0128f323598e8239f805e2648b823cd8e4e1bd8ebe6e38e367f68cde85fa1821868bea1c287864a69a9d02ec04a01e8f360ad4083012807a3cd82ad012c0c202080ba012896243580ea16098a503ac07a01290fa38d80827b68d8a353896202e80fa3eb805e04a80ea3bd8aee5418a5e34b814a87a412b07f8a2e57540bb02e80c301789620208fae3fc804a435807a38d850a086856e298803202a92e228e8ee235640bb01e804a43e8e360209eda2d4896205d8d8a0178fae02e8ef626f905a353816e2d482b502ecd8a3538e363ba80ea53081ca0aa8d5a162408301289620308582361804a030858201e808202e850a04a8132157846a5b040bb020805e258804a030a02e3fc807a38d8d8a43e8c3a05c8ef6067815a02e9922834419f15d858204c92e218d84d505cc05e2588082842866d020c96201280c21608082142812a04c829a05c412b258804a0308582017850a418807a38d8eea3b881ca340909a04a8ab22d7817311a954104cc576042d2e25a34083017896201280c280b906201e8d4e04c81720a5860613b890a020810905cc07a258804a030813209d90fa3628d4e38d81723bd88865784173030807a3628d4e0128582258805e842966e136816f48485b104cc5820a884da59b410b6d0a47503bcc725a140c30179062012896201e8e3603080ee458966e142821a35980760429fae3a4856e35c816e03aa28202a992e04c8c3e3678a3505bc8ba07f92e22d98eea35440ef030804a258805e01ea02e3a480ee05ca28203a8ff2404814a11a8d5605b819e02a8a61067c272086941d052c0ea3fc8e3636290fa6488ef630e8af6834884e20591aa0fb858a5cb8d5903bc07a0178e9280b8ff203080ee3428d66357a35e1629c422f8942a17c9a8503bce92030896205280ee07f846a50140ef0178ff2012807a38d8b6650a8ede03b90323ea8109052c07a017804a3fc80c22588e3636290fa05282763409c4219b95ea8458ef5052c07a017804a3a480c22588b6639e8eea575942e4b8856e136953e0009415030c05e418804a258807a030819e458966e11a850a359810a7eb8e9235c814a03a8d362119895067c0c201e805e258804a05280ea067846a3fc90120a480aa298850a05b894a5aa429303082b5067e02e38d8d8a43e8ef630e820a0ad810e06788b27b7419f81f88ed052c2ae030c04a258805e01e80c2458966e142821a0a78e9215b92e23548eea18288ea2d7811e16c40c3017807a38d8e9203080ea2bb8ef60528b5d030c07a017804a030856601e805e01280c238d8e8a0678ede2d282a60a48e8a017a02e012807a38d856e14280ee31094b26644293017804a01e8e3616292e24e58d59067ceea0e68f8e25d40c326390f9012c04a067805e03089623eb804a0a4990e03e807a38d8d4e3628e0e15d845e14d8a3a28397ea00085f743a95b914dceea1818759117cd4e2588fae01782764b8a1ea4828a390a4c04a25880c201e8e3606e845e3eb417738d81ba7b6414b362957d03ed48a3609455027c8b2162404b03e877e01e805e02780ea25880c23eb8e363538d8a3bd950634ba1ea01291da162404b052807a0308e367b68a6e2588fae383805e02780ea28e80fa133856e14d82720129489052c05e258807a3628e3602780ea3bd820a052880214e414b14d99ad03aceea03a40fb027805e25880c23eb807a38d8aee07280ea3bd8d1e362a2ae50d40eb3b8860617d80a6162409f03e81fe01789620308fae3fc84ce01e8e360a4948a11a87f23629eda0528a3a3bd92e20278a5e15b80ea2aa8175052c07a03080fa25881fe0a4948a11a805e) (ReplayFast.packedGroup 6 0x988f422d38b5a2588e763989fda42d9b8e092858a7e9856a56884b600782825bc850604d8c360e28fc6023428305e801a012803a02582623d08b5a398816e08d8e767f6824a162856a00790b66e39fa612d8cde4308b4e2fb95a28e482a5092c04a05e801a08d816e025803a630896215b809a1fe93460a9409705e801a0128e7608d816e3989fda42d9b8e3658f422d684b232386f61788c9605f858a630858e2588f0600e824609296f214799a201d8d6e7ff9936025947a0c096bd05bc96205e801a08d803a0128e7e3a0815614390c6119923217382828e5851e41099a28718c32551816e799428305e8e7e25881560068236012846648c85ce3a090c600e850e3988e763658f3e54e82aa526a28a55188467af84fa75b99a259f8c4222042633658f3e109400b002858908ecd963868c3a2ad417b006803a012896208e8a06026817a09a82623eb426b5ec9765098c04a3378bee38590c2313856e08da17285b98de052957e7e990d63219a1a12d85068d4872105ec96200e966e013924a08e801a281809a390823601298de110821a6f09036410908e4218bda05e424b2a682a508ec04a006896208e962a178858a08d803a42f85c6435814a3fc84b23658a62147423b258803a59b804e492801a08d804a637821a40d851e3ea97021628e42178805e6f096de4108bea18a40a70298b06290421b637823606bcd963868c3a39a8ab505bdefa1409d6d029de6a75c85027c0409719491ce61c8096145900d006c03a0128da20068ec63cc8f360aa80b205984c63b385ea16289c239fa1fe055401b012803a6e98da238d858a359816e00680a6027924a01389ca3309875029cda23bd816679d401b6e9858a3598e368dd80a636889ee13086463e7801a7b740a73598da238d85fe02780a6492819e43e81ab40d805e3e39349067cb4a5788c3a09d8c6a363416f012803a38d895a042cda28fc85fe48b40830a09041016cf3e0ac40530429c0d00ec08200e8ec63c184ce091804a39f8e763988e82014852a14c81228718f420a8858a2588d6e016816e05c86f67f68c4e42d904a6e3907215a8d7648d808e2fa83321a5a0ae1fe947a60b9c4e55e9826016898206791d61959a7a69c9bfa79b9d367928a7627989da0ef87e21d09971067d46e440825609a9f16372902275641733a08e7e05590c6119a422341416f3a08e7639f849e178953a8bf815643184661868d05016dc0e75b9efa0169e65014c03a3988e7639f80823b1804a0148582152892a381896205540533a08f0613382460aa8f3e2d6854a6de856e014816e2509eca700a38e784416f3c184ce091858a0aa852e2d69b7a014865647591ce440911a61c828e55380960428d3a27a98fe0929c75042defe8e39e1d025d5da789408300e8f32025854a04680823b391f21728925020c03a3cd8f320128da238d8ec605c9d0a05b896205593ca86098de6f09f8e410a396020a43e3d38f926188ba62fa854a324810a8af405b016a28505cc03a3cd8f320128e363b1858e12685ea17f895205b8a266379bc2410a3962fa8082152858a01b92c616c416f39f8039025c03a0128f36020c52a0ac403b025803a08d8082012816e258962a3eb8a3a85b98de052809a38e8d965b7856e313856a40d91161c8801e00d8fb60c7416f127814a4078fad052d8de0d8409702085aa00ec082012803a02540ef5968049025cda238d80963eb98de8dd81ba0278ef62d08a5e0aa8afe14c9f8d027cda23ba8eb5025cda238d895217f88ce3bd910a00b803202c81aa3a59eda0b3407b00c910900ece360128da2020814a4188cde00e967a01e8e8a15b82d27f68b8242e80ee423817901ec0824188e363a2a2760208962052803a354804a36882460b48f9a01e85822428f1a03b809617285b2046a20e5da40975cd8da2133910a47c809602c99d6275809d03bce363688ef67109b76578876a67591f101ec07a162403b020814a0128da238da02e63780ee31380c200e856903bd8de38d804a36880820528ef67f1907603b8d2e25b82764e58c5a2d08f1a10093d625f93c103bd8de38d804a36880822588ff2418836e340987684680ed052c04a368813338d8eea17f8e8a1d6409f06b8261020d43a012808244c80ba027857603ac09a2588a05027c04a020913202e89622ab809a15b8e92390924a133813235f809e3478d9679f851a048a1c603a8f3904cce423a28c4e03084a623c410b0c882d903ac0ea79c85d679840eb16d85ae7bc40c36f08d0229140bb38d8da21b6922a34c4083012849e125808215d80ba08d8616258924a0138e6a3a28d0261da03231c893d02ec082012849e38d85fe256924a0138e8a27281b23a281a6012849e12696f6340906a7c99f3280c89aa1f98fc216c4083012849e020858a39085ea1788236254924a013809f01785320a94083012807b14a82a5017cd0240d404b017807a0128eca3b3809e03a81a23cd8f3202080c202e850a15d968e283828a)) (q (ReplayFast.packedGroup 6 0x7f904230e801d011c04a00e80b200285325d5852a006804661989e287384c9011c03a012800a14c801a009a17201e8236637852a16281fe39080466f08ce901ec01a25889b9009c0b214c975640d852a38d8da247c8d02873802604b40477e38b6e2da8e662a48b0a3688ef2017a02e2338079007ce922db400b007801a012800a0258962011858259b850605e813202c806e838978630f819e3eb815627199fa665836e02b834a57c808d011c04a006800a2588046025858e57580b2067952e3eb81562898cde67e8bee1318d0a36986f642d85e23238c96162817e1be807601097860d28c3e665419f00289620258e7e01fc04a492807e3598e6a02785c5011c2ba22e8046417416f0949c29051dc160949c7104cd9e269d4097002801e163804a025896254b8fae0558a263d089c6031ce76398907216f409739f804a127800a258924a025823607e9765025c13249240473b38236630400b007804a02580c605b800a02ca07a310a442131400b012801a0078096031800a0118146259417b6bc9a7e14099e505dd8de6f0923105bc146012801a00780960318046002804d011c04602ca1f63fc85e2298858a8e5a0e1051c04a006801e02580c602c8146838a07a5b784c5051c04a006801e02580c613d804608d858a390810b637805e6f0964d011c0b217a804681ea0e21be8589002c04a03180b2025801e006a1fe1318da68e58a628388009031c096006801e0318096007801a575851e50640eb4318d72211892205140c716085061d14097007801a012803a14a8096031823603a846603be19248c89e103ac04a006801e00e80960318236127814a2589036637852a126858a3908d326f0805e3e4a19248c85ce499a13a03a897e3a090c503ade664f49329031d03614a849a3cd85ea09d9dae162a19248c9cd1025c01e01290361278962025823605280bb01380b73e39f25025d8de38d809e06a804d00ec9620968039016d546173403b006973d007c01a012805a3cc8f3e08d8962007803a097843649380b5007c05a3cc82360078d4e0128d960068e0202580b204e84361b195f601d806e1628e421788d323d39281025c01a0168f3e09789625cf405b007804a3658492353805a02582360d8816e013409736584923538e3602789ca08e804d016c01e0128d961248d4e006a1fe10e843600c805a0d880ba097809663440bb0128d4e365801e124a1fe10e8032016836210d801a02e98d25758aa638f8e9502ee1fe025c05a365821a124405b10e803236584923538e1a30e8e3664891a26f09be1007c01a0128532258801e3cc8f3e3818236097803b41798c20ae401f258803a08d801e49290be3eb401f08d804a14c8d4e365801a383836226e801e575403b258804a14c8d4e365801a38d809e272924a01389ba2ad98760978cc250a401f469825d006c03a00685820078096016857602680ba3d082a2141968d02ec03a016804a0078f3e36580b9016c0960078ec600e801a160805a0318f420a8850602998c25be40c7007804a3cf80c667e80e9031c05a00780c602d405b025801e3b1803a006858201698c227199fa65fa24a3d082a2141876654f80025ab405b025801e00e801a160805a3d082a214180ee39f850d020c08240d40ef00e801a160801e0258f420a885063d2a1fe2538e5d016c0960078ec600e801a160804a3808e7e031850e03b84aa016857601b861604d877249195f6202810a1738e8206990c64b59545042debe79984fa75b40ef3cf80eb10d82b1031c04a87f8436016801d025c01e00e804a3688f3602580bb05982b1029dab23d28141025c01e012858e17f8096029895a28940a739f801d025c04a0078ece3cc803a006858202580ee143850602c80468b3a07a16c409701285fe0078f323688e363b18e6e3d2a08e61d8bea3108c726bb401f00e801a160804a025857602e801e026826a281968e58b9b520299841007c09600e801a160804a38d8da23bd8166007850659b810a257401f38d8d4e007817502ec01a0258576012913202e80e9029cd9635381521228e1a0318ffa30e9289025c03a0068582025807e029823605e8fae235890d05ec04a029858201f837a85b8ff2435817a14180b201b97d505ecd963538de638640a7160807e01285fe029895a3eb40a70128e36637809d01fccde01291c2418836e01f8bee493a1725d9966e4588be614180b2665407f41891c20128e3617f809e42e8d4e59b900a01f8505025d43a006857606e803a160804a0258236185816e146962623188d2120817a31e95ba14182a202981f21a7417b05b8e6a3a29bc206c85828bea39612096c214180b20a8a39204d903225c8a3505bce6a3a2823a312409739a8e8a00681b200e85820128da217f8eee00780962569249025c04a3688e6a3a28096272966e823850602ca391025cda239a8e8a8bea072011802e00c8686030401f36893a606790f9006c096006803a012816e4308bee08d817a6308cde) (ReplayFast.packedGroup 6 0x16299568ae8e7e0558eca84da205020c07a00a801a012800a02f808202b995501ec09600a801e006800a0128962026858a056829a02c815601e8f42353823101ec0be01e832502cce7e025409b39f8e7605588b217b4097007801a012800a02f8082025995602c8fae49290621d4809902cc082012800a02f801a025995600a80af255998d025c01e25880963eb409b0c98f81025c04a007896249290620db800a006802a152998e3658d4e384a2b680185b1020c02a006805a002407b8ad8eca090402b160801e020802a258826e417402b020802a012852e0078962055952e01e8f423598e621159fda0239975020ce7e00ac01e02b801e006804a00280be258924a418802a5d999ee3df402b258804a14b800a8748ad1009cf7e5d9401f006804a00280be0078e06009852a5d5802a30e80820a589e1020c04a0028026006852a016df5e162403b01690c5009c01e381854a160802500ae18e562402700a8962009402b0078e06152856e00a98de2588f06133824601e8f424f78b562d6a38a35b803a6378e06115911605c407b012800a87482b500ace7e007402709b8d6e5c193fd007c01a012800a02f801e14c852a5d5802a2588026013807a55fa16e2788caa1624027012801e14c802a0068026146800a02f97564d6402b012801e14c800a0a7877d007c01a012800a02f98de007896200a998e020804e7d7858a8ae995684d875241b81e9020c01a002802a663a1ce152801e25898de020a02e38b8aae26e9f5e1629b6a469844e68f88062428d6e0a1808660a4083006800a00a998e007804a1da808285c90622398e3626a822e79f4083006800a00a998e873854a007896238b89ba7d7858a469a10235b844e5fa982a036950100ac04a002801a007896202f852e40d802a01380fa0208ff2132904230c870a64c88e6655826d00ac04a14b801e2588582002804a09b8d6e26e945a85ca1d211a401f006800a258801e663802a840805f8ad85b100ac01a002801e663a1ce01284a615289626378e2e0138aae00a876a7d7858a6da829a1139a3e8408912540982a201890a021837e165402b637800a00a858a0a68ae900ac04e39089ca030401f258801a012852e007802a01780831159435017cff26378ac2012800a017851a4f68149017e1d2687402b012800a85c8e3636882023bd401f012800a02f801a14b975640d89620138aae0078faa146802a01784a65f680826f488dd020d85a540977e22b879a7ae405f4f6852e02e903500ac04a14b9036258804e4238582006800a00a8da6129904223f8c3a08283ea0ad80822a48b5d00ac04a14b801a007851a00a401f38d9fd5006c00a01285e618085fa127801e006853214a851a1628952017975e39f815654b8e7603d405f87d903600a80ee39f8fee4d5953900ac04e4f680b5006c00a012860217e801a00a975e017854a3538f3e68f80f6040405f5d78d66014815654b86f5014ce7e5d7402b012800a17e860287d801a00785e600a854a1628e0e38191a626e89125fa9bae0a19e6900ac582012800a17e801a007826e2449455006c04a0068009007c04a00285e600a820e07285fa00780f63599951007c04a00285e600a801e006810100ac29614a8589007c04a00285fa180a1f6006820e072824617984ce007802a146854a0138f422d58b5a0a69b7a244817200ec052799402b012800a006820e072849e0078e6a017401f12585fa18085e66a88e06162829a1138912611401b17e8959002c01e00e800a006804a00a81661568da236a809602c87fa055809a2fba02675f8c626f740b3012803a002802a0598da602c8152156801a4284097012803a002802a0598da2156801e0069b52011884a0509126026862215d94f9011c16636980b20549756591402b007803a002801a0128532025804608d8f4200a896241787fa055809a0428736031410b15d85323d08f0614a84ce02ca1ae55c8d763a08b622758a1e53e81464f48d3a37392da461825610b816d00ac04608d809600e804a002801a14a853202c802a16298664c680ed00ac0b214c9756390817600a4047025803a012852a14c801e002801a47c8f36011896241787fa05581fe3b285ca15d8412049899a79a9e221669c6d011c04a00e8532002852a38d801a0114097007809602bc9623eb4097012801a002803a007807a14c80b25d589620138a3a85b957e0268e3a00ac02a15a407b14a853238d8da247c8ef201197aa3eb404747ca07a873930200a856a162401f012803a02c800a006801e01181660548da209a8e7e146918e15b8fb9011ce7e007804608d896242f9249011c03a012852a14c801e02c800a0068e3636891f23918ef2402906242e85ca6e4804659e8e923a282d22918b82423815e89f404714c852a47c8e363688ef280688ba3a481fe3928b6d007c04a00e80b2002801a00781660be81523488109007ce7e012803a14c801a002802685c8236637807a0118a060268e4215d9bc2)))) (q (q (q (ReplayFast.packedGroup 6 0x52785b23eb867260c8cce53f95a65fb83aa613905232d8e8260b8a5201a913e60e406b40488525278fae3a0982e16c867260c944653f8c2a21c97ba3f8984e0198cde03980da19c983260989ae33397ba0ce95a65fb83aa4148cb62068a5206f9972020806a1c680ed020c98202040ef5c597ee5ee889220695a60ea833a7fc865a7d68456133841e4ed869603b80f265381a68af40db30a97ba3f897ee41495a632d8f5e3d9806b19c98323a080da60989ae3338f0611584ce5c597ee5ee889220695a60ea833a7fc865a10793b61a5982e294997203e831637d99da699899e7dd806a6b140fb133841e7d680ee03c80d28afa05248d897a2fa8bb503cc0f219591d651b8446667837664040f366a837664440ef0f2819666a9f7666740db30b80d9030d6325fb93b6115811a030854a60e8e0a37898264b3983201d80eb3a0982d018d0122148fae56997ee0ea984e4148cb618ea0c219c983a3a0982660c8b7260b80622e440e75c597ee5ee889221c8cce4048fae2de94fe56983aa613905232d86e630b982e0368a5235a8c4600a9a0e50940db048888e3828a4a10340c30c48c36115811a8058679019d01221480c201980d7031984d030c0c200095c243980c323a9012214984e030834e2ff983660c94568418c5e325830a690916e4659a3642e96a6609991660e97ba3f687b2371a03a3da9315030c85201988ea52782060fe83fe3258c0a42e40671638852427881a3eb90e6438952e67e96325fb97ba5698cd60e990523f888960d08cb619b82460368e8260b80e61d987b27fc86620309832294806619491d647392b2035996667a917245d917a2f19fe647f92861d88ade11d8eae38c8811035d3ae4ec81c207681d28128cba60981960358986308a051019ce8260b80c260c8a5267e97ba1ec95a632d97ee2258cd620680666999a2d039d9fa115811a86292ba3789a9d019d8325fb99fa5ee95a60e98fe2414881a0d088961ec9ff21988cb63358ece294806669999e9019d832294854e1ec837232d83423f883a633593ae4ec869620681c207681d2812861260981be11b8c221ea8dc626b876260e997247e92060c499aa46f9262039806627c40e743f914a0bf8f6a42040db56985a258c40c700095c1030d2ce32397fd02fd7fe60c40bb101a18659940b7101966102cc43e1ca40af715981501fc3722e2807d026ceea493407b25f8ca201e40974149905021c2de6f294a5020ccae49d8a7d01fc3223f3935d01ec9ae4b940772948b12339406f23880f500ec64a00e406300f928d016cffa3898356009405701597826cb40570a1826609e9b1d00ec03a03997c500ec05600e40536ea8286797404b8a9821d00ec562582401f23a820600781b27d5402b3f8a0dd009c6fe1e0401f08182a5006cca28fe400b82e86d5001c04a00280be00693be00780267ee898a0548d0a3488962001803a00a8f420a7954a162809a580a07a2d1813900ad3be3eb804e00a8afa162403b39f804a006800a4ef802609a801e2588006492802a01640077ee8da602f815226293be01d8a6264d800600e81563eb8bee3d0829e5fc403b09a80f1009c01e012800a00693be02f85e617e8962009858a018829644e887a3958c3e00a975e39f815667ea20a302999500ac29621e913a01b806200a83565e5a07900ac29621e96de6b04027012800a006801e25885fa4ef802600a803a67e8fea882403b3598e6201d993602f81564d5a392220402b58a804d009c01a007807664d804a002896202f8e7e01f84f68e4a07e6a8401f012801a002802602f81520074027002896201285fa009801a160802a4ef924e00e95760148156013850638085ce3cf8ffa4d584ae3a0953a4318dd20218156045949a4f3405301e815500ec04a002801a4ef85fa258805239f803901ec206604403b012802a12b801a0098582258800a4ef924e59b85063538e1a30e8ffa40e8f8e4238e6a155402b0068026160804a002896202f843a141966d009c04a00285fa179896200693be162802612b924e00a815655d804e3fe803a01e832e230851e1739a82623808609c8116515407b00e8026258804a002801a4ef924e179858a12b802a0558ffa4d5804e17e9f923988e8254e89624319356013801a012800a4ef9576055851e05d949a3cf80ea4f3403b0098962012800a00693be49385e616284ae00a81563fe804e17e820e01e832e230988e258935600e804d01ec00a0838026258804a00693be49385e616284ae00a81563fe935601385fa7e4803b3988e8254e89624319356013801a012800a4ef9576055851e05d949a3cf803a03a81be7bd402b359802a34b8d2a39f934900ace7e258801a012924a59b8d6606b851d009c00a012801a02f843a007c962006851e59b401b012800a006801e00a852a2588026026858a0688e7e055952e2cfa2f5009c52a25880be3eb924a4189f5e16299821d48326009402b007801a012800a02f802a025807a020809a) (ReplayFast.packedGroup 6 0x2f041230d3a2623f5a169045c2de8048e59043c3aa4e6905241598f24b5810b47b8e59041d1de03c8f0e0c68ce2310917e2ee839e910811e27484660264103119a19103ec3662328b7a3388c323fea34e863832e1e288be3e880c103ccb4e03c8c060d6923d03cc20a48d91e103bcfe622ba3b102cc8d289980b289b409f3b3809d03ac7d621c40e737a9435037cc1667f407b2c4807900ac7b600a40db31d87e9035cfee52640d30029fad033c00a21840c741989a902dc002531409b01c9191018c8ce0d7404b34b8681002c85e002403f302a38242e401b3888dbd002c0c6002801a026801a0028852614401b214800a0068155009c72e598401f02d9521006c852016800a2148062009803e006801e483800258c806a02f8c424cd983e60e866e0e796f665e9826305804a60c8b4e63d401f007803d018c01a00f885202f834e4a5871a119a119009c852018802619b4063214803e310801a00280be01888f20d3a159018d246840871a1bf80d1009c03e002885203388fa018802502fd37600093b5009c02601a9682310983e0e798fa12e876611c9dd276987a213e95a64ed9d1e5bd87126fc83ca729406b5ee800256040270d58ffa0098069019d5821c9960d018d9b221d963100fc852002803e483404b229904e329806100fc852527885216c800221497ee000885253f803e0ea804a32d904e002881a3d78fb64999dc666f404b00697ba22694fe0ce93b6002881a860850e1eb80660818692174982e494914e012846648c404b6098c26038804a0e08c320b78bb62ea897a31a89f602f40675ee8fe64ed968223c92c207b91fe06c9342035a38660c403f2148cb6413800a2079266527800253f85b20ba8b72000801a0cb98265fb8e820ea982e01995d24a380d600f9831018c3423f98b72334806228a40d72d394d5034cc420d39d0e3fe930683a87863819671033c31a8ea40c721480d5026c00257140630d08b720eb8c1626b914265c91762b29965017d60e10194e1016d59600097ed006c852006401f57d871a491401b013800b00280c6007400b0078002565805a017801e00093764b494aa0af801e000805a01793764b494aa4dc936e4148ff204f806255589a656095b60ce87a6307800a54f923256a842a038940219c8e8256c801a56b400b3298ff2206a18248c8f5e56a8e82420800a56b406b0d592821c081e5018e13e3148702860405f007800224185f5016c01e2418061007c852007805e016984a4ed92d1016c09a007805e6128c4201a835640280ce01692461c686fe55a903d033d5a658c8c421029616515405b31088e2016409b017984a3fc801e4ed806a19b983e8e5a11a3ec871a033838e23b809a10d81067ffa2c22ef40cf3eca1e9026cff2285839901ac01e026834e3fc92961c6a119007c85216c801e01a8c51030cb7a30c86ed007c5b25fb94fe01a809a3fc801e26992325a9982603897ba1eb833a012d82660e95a63a082ea496982d007c06a026949e0308c3a5ee94fe5a987ae0078d6a34da3f6767401f4ed88ea012810e00740c356998465ee94fe5a987ae0ce8ff260980ce030949d033d8465a98dc20388c265ee87ae0ce971635a8d36224852646b91b647d816249887620e08bca0b782ea27e983a25e9695030cdc203893b641f88ea08198322c791560ba83fa0ff983a02ccc722fa92f1006c6c2496801a07781d60bb82e2066409b017984901bc06e02681c9020cf96497406b21494fe020805e612806a3fc90422fa90361c587021c69f5a4ed949e48da2be152406b53f806a020d63210195a501ac05e6128dfe4ed8552381984637a8362527806a3e587f101acff28158be22b08e364168ef5019c81a06081ba0f693aa60b405f404885201780630009479017c066404885261395a65fb8cb6018805e0d5a0a660e806a314866e8018fae60980ea3da90522069dc62e4406b4ed984e404806a19b80c23eb406b40288e60339b72720405f01888520174063404885256997ee01a80825a98fae018866e515863a3a0984e60e8f6a4048fae32d93b660b80b260c844a60e98263468dc60378b2e28040b30648b720ea905232d8b1a4e440634048852019984e5fb806a0208fae5a98d6a5c597ba22495a60ea90524ed881a018963223b9ab61bd91fa4818d0a7f98cfa12f8812659859a769408301a806640488525c597ee5ee88923f895a64ed984e1158fae37d86f68e088ee4659856018983a60999165158b723da808260b8b3e60c899a07389ae02c902203680d20a1838e663871a71240db26b89fe2f592521cf914502ccf6a02c838e1c6805102ccf6a40480d202c959a86b8db2853902502cde5e718827a0689c05020cf6a51595a60648b2e86f406b019901221497165fb97ba2248fe256983aa6139052337881a53f85b2527887230a833a7fc865a3eb867260c806a35a96a600a91fa481920247d8dd605891b24c2a00a60e80e660980e237194520e080b2148406b4048852)) (q (ReplayFast.packedGroup 6 0x108d4205a8056025409b00981125ac80fa310895e240a222537808e3fc8c7e691a16e3d7a0aa5178096102962257f960e579965e58f865e18c8b365959e3e0498099025d44a503944e0259441044d1de03e81120459ece05f912506ac40607e417f1028161045d92a044c0fa009817e077905207581fe449895e2199f9e4879fe647a915a4cf81aa24581e6414834e61581164f998e661f80ee62c82160718e5a30da1620e580fe0448a11071ccb60bd8f7a90541173db879e47b811646e41ab086815d05fc0fa071817e06a895d05fe18605f808e58ea18600b821b10281eb066966258895fe5838f6e1e78fe247b83aa4149f9e1979ff2396921e0cc8c3647a933a0e541c703e895e236817e02b8226438911d03ed1de0718026088821a381a18207a8366232832e10880fa8d394661c280225ed41eb00981c6086a1823d78e06039822207a90464dd95c6559959606c9582040865e2268fe652a92921e691fa7a291e623486ea10fa1ad088c1c6009821a4dd8102057421b47281eb477a1860718ea600981a237e815d071c1b6071821a23481e9086c1b6057802607188d656196064b281a1071c1b607188ce07a41c706d81c623681eb5618155071c1b654c81560098ff233a94025559596071958256e95aa65986322cd917a4bd84524dd91c66918db237a83623a68f2d076c8be396413f40d934e5c084dd00cc932023963900bc21a588821a5bf88aa5eb402700b8026076895d00bc0268ca80268c98032009802e4778052107806707a944d014d52653b94d20ea8796095a43a08b404758d951d00bc03200b802652a959650095c257187ae25891de206895e559a2420808e5a54c8b7a30c8ce290e8916311a08100cc02e00981aa561402f009a326009802e472a1f2077912647781e663aa2125e8402f861815e009c02600c802e1088abd00bc0320098962206800a397834e45f8bba6e682de6ca807254f969e5a8938a5b2941a5b3969a10683aa414936a32d889a7e7915233d92223aa91665ae83da04f827a093802e0889c3d00cc02631080320d592468408ffa781a2fa011a44900cc0260148032258881a00297e24fa97a260787960ea806616381464da817363a820259940675f8800a5e8981e2068c425d284724e6905663a94de90240330148026258881a0028032051821e537895e21988d2019817210295fe588966a1e5a0761979e32751921e1349d9105cd40e5139496096944102ad8d2102814259a4033258800a0098c420a1821e53780325bb944a5d88276188a4421a9895e59584be24084de0d38bba380902a02a4033009896200282860878c4205ca44225784be24084de0d3917e2ee8e0201c86c602a8032119417300281720538472257a2223d887960a2c5c25e6428701489620028026310a0566e6a3f6411a3220a1827309c960d0a1c726102942e84a94410a0d816433982109dd7da43397e5050d0ce59740530148142258881a002a43a559826756095c65659532096c796080421f310813240d903a59f92b9050c0520098c42258800a500956653781b6910895e12f89024f1a2220d3917e2ee862201ca0ee4cc84de14486a5014c0263109586235a3f6258800a5379596555958284a9565009c052050895e2328025050c0527b3821e050825a098c7ba599425b449840a096421f47281433a98053098805219f938a85a8141014c26201493a258397de85a8159014c266098805259898e2606883241483aa001800a5e7a43a08740530998262014895e23488d60589665014c7b2257a22209b82722368916449862211c91de3d89d9e30d855a3f39a0601442730ea9666579883241480064e6800a57f426f88e88da588426709891ca8619531098c3de09891de099426b1f29989099c40a05f42630f791de068425f39a9f266f0a021096d0ca59a425741494ce538991a4e694d105fc17e523423b08e94ed092cada5e7424388498e5074c3aa886815a197a2120ce81d27fd98e908ed4b65494203415820108dc0e208ccb1230988a23aa8ace5fd8bd2453838108bd4d252f95ee54a421b086960e22796ed089c8265e6421f4e69745086c89652e42033f9888907fd79e43297a507ee1de54a41ef60798ea5f897a2884952507ad3fa52594428849449079d8d6107a1dd077e23a60641db232815d075c15a5f741d322b8c1106dd5c256e90ce57141b3570959620b956506bca3e5f741ab236815d069c19e00141a354c95c25609596559a29256f419f066981e20a97a1066c84220c976d05fd44e5249442503a292512417b607974a22497e105cc17250b863e5d041773078b9905cc622189948905bcea263641675d49669058d66a4329661009c02656f415f057913661794a9057c36a54c415b5f990ca5f8415756f9722570402f00b9561052e3a284641472358ded04fcb4604f412f089812d04fd23238081b504edc8a3cc91c504cc71e5c0838d04bc9ce24b41272b98b6902ac07233887fe43c80aa) (ReplayFast.packedGroup 6 0x4480a601f904601140a7555953e559959684a958101fc7c61e594a1018c01600680260188106738406304e8019009cf4a01f8062009a43a004a43a47080ad009c07e01891c20058f4a3c3895e231819e397802602581d607781723d2819e07781d6025895e21981ea8a48202639406301f8f4a01880a60409526045840619d9665045cf4a01c4103029806201f810219d80ad040c0a6018807e3d280ae0f7895e245809607e81d6040824207741033d2819e1f681d209b40af06a8161029c06201f80160068f4a07c895e21980a663893ea5e8974a63a96ca62087ca3f78dc68c398ca128a1b60d5981e4b5905602b8e8262d8ace62740a7005806201f895e21981f20068f4a32d81027b3835606781de05880962128e820ea905202993e661f989a639810e62c8b4e02b92d63f38e5a8438b723de81c60bd897e4a392a27c3961a45a8a720f6410f2c48ace3aa8bd289340af00d8b4e07d8d11029c016006806225781023d28e82029809607c90ca3db87ca628988602b87760438fce39689965c7410f0d580162de8c368c7a44661b84fd040c016018807e2578f4a040831a245834e06792360778096029810e075410386d806301f8f4a861806239781024d8823a0449d95040c0620058f4a861807e3978026067896202c810263897a25d297e26079666508a28e0708b01040c0160068f4a861807e0188e5e00981f225880b202b802e067808e07a83a641e81025e79746606939a5f741034058f6e5b997727768f8639d8e1d02cc5866aa40af01199a604c8486137407f3d295c256f807e3a9a29501fcf4a068805f3d2a18647240477779e5e13484e613a9d666ea967e7b9401b3d2801a02c804659995c2636805e1019635011c0b2006805e01f804602b840605040af006807e01780b2059405f00690a601780166b4835602b40b37b3805d02bd2468f18ffa0d587de91295f5017c01a258800a01780ae63a95c25e898da5f8981e454895e3a8891502bc016017801a258800a206807e25790a60a282760a08866245865e0ea90528b6939a4878cf647a91fe91e80461e682e64a491ba3f6812101fc01a06d405f0068962002881a005805e63a966657080724fa97a263697e260791520808ea23a78796429814e62d8cf6083812e046a3c60d29ae9017c01a258800a0a28962002801a06d993e20690a609d828219783aa414895e2038902487922247a91fe459805e011a212208405f32d8016007a17604682de4ae83da04881821bca04210f8935007d4de397821e1e59d4678c84d21d5401b258800a64a801e258800a005801a236a2a637b868601793ea5e897e260798e247b883a39680b205e405f005a2a61a1937a563959e55b95ca20e88925578f0e02c94ae01f8e59006c01e258800a023966657097a25f8981e1019526470895e5d2801a017a16d006c962607800a5e897e25709666101952619798da206801663881f21e7a28e508801a166a45e85d405f01794de397a3f284a405f00281460408015007c962002992a02b8962002808e0078ff237ba25e21981160499362048805e2068cb65fe905263b9f9d049cff233a808e897a16e051959654c80fa555958256e937656a8342396873a30c80d656c9fce41041233d78f7a0764117258800a007808e3fca25e05180ae2068e5e04581135fe83aa0448271045d59654c9556560956641483ae4e6401f02ba18605583a20074113101825502bc962002808e00580ae051a16e3109a464718d7a48481026e29ade74141033108fc902bc016258800a206815625791c23a98cb6048886658b81ae02b824a07a865e0ea90528b6a2924e692225b1916685d9ace00581f2002808e046a0424ae90b60c99f663e1854503fcb2a370919903ed56656594aa570a24256040ab0e99a95026d51207894cd006c01a39740173d28015025c1fe5e8402709a979e1e597dd005d1de009801652495c27b38779009c016009809601cc1ee57040270058026025807203e97a25f894924fa981e63a91521029666040816e4da4073025801647297a25f898e260781a663a807247b879e197a07622691520d3895e396921e2458c3647f83961d58a667494097005a18601cc26257040671a290463d49039010c6aa6ca86ad005c0167b3815e00981120058c423fe95f681e835686a8e2614ca449005d1de005a43a03e8112005814600980aa057a1924068465005c02604480160398e062b1a1ad005c01601080fa25788da019841e01140170108ce203e819a044802645f8bba91a8c426e6834e00182de6ca807203f895e83ba2de21989160398016381805715fa1ad005c19a32d98d209d82820a283aa414865e7e7921e48891660f6827a093818e09f81860649a5e6959e327669c3e78f92aa10c874a11e8b6a803896a4448aba0059e41010c11200980420578dfa86d404305780fa06681120098006257809a240a222116857a039808e31f91c685b8f5e59f838e7cd83520d2832a2e883ba))) (q (q (ReplayFast.packedGroup 6 0x559801e4d8400f005801a3d28026570800e599a18603ca43a25798ea62d981e5d288ca3aa91525f8400f3d28026570801200b8052003402f00c8026005801a3d2802e63a95c20e98012638981e0679056229840654981f25858e82257988230d989e2318e5a5d28f26043818201198b500cc0263d2802e57080125f8803201c80530068a5a00540330d08f4a63a98e21e79fea607402f3d28026570801e0034027004801a3d2802600b8e0603989627b3a43a015402f0099ece00b8372009a1863d2805e014884290e9822639884a53681d100bc026006801603ca186004802e91e895e7b3a43a52a94e254a951253b80324f1402f009802e7b38053009801a00580f28618f4a017a43a07790ca21281d662c80333aa915100bc01a005802603c81ca8618f4a571982254a98e67b384a20428159009c0120068f4a009805200c8e068609f8e3d7802e41380628638c323968b7232992424a3915a4cb80662109081019c23e006801654c95960cd88a60eb961a0f88a4e070a2fa6189a26555406301893525fe406354c959606c95821e6820100bc02e00997c100cc02e01480265dd80ae43295bd00bc0520098012005801a3d280323ae8ea600b806286085da39680fa10190aa5fe4063068884210197fa598960e41483aa1f3833a75240530098012005801a3d289064d994be53b9052014952a07ea18203980620359539018cf5e53b905252a8cb621084ce3c1824654583220bd8062873950a77181c5018d4ee5389046197a45a72c9f968b4405352a94ee52f801a3d280323a9808e00b94e208ea16e7e78eca488809a33e80a9009c012005801a85d811a00782de4ae8e2a86481f2009881a01490ca626987e59895be4f9981a25780626318c365b5830e585839e6948901018c3a632c95d201d92a262c916a2d387d20f64053009881a005801a004811a4aea19207c8e2a00795c6639982259a98a262183aa8a497e65858c363968f2601d818262e80472d39a91009c01a004801604692ba864801e3d281a6472401f0068012005811a4aea19238aa1763d28cde86191c23518ea6023896242d833e4c78a6683b9b0a3f38ba22e783060e79aea0b292fd004c01290e801e011801e004a43a40080128be8026004814690e801e258881a01f81665fe935200980120518f4a0078052538401f0068026004a43a0058f4a2588c420878e828bea4420e78e5e131813e38080ba00797925e280b25e3401f005801a009801225880ba90e8f4a8be8e5e310839e91084c604f8e8208780a60098012005801a0878e82310a4420e7a2fa131a43a3d28e5e04f896202e81460198062030881a099895e219a076197921e47f801d029c01a380a43a3d28e5e5f297ce02997d1030c01a380a43a3d2a2fa397980260180b260240bb2d3995902cc01a38080a72c49a827484063608a1425f9401301880a67b38012011d5fe2eb9565004c0a67b3806240080623d2804600495c1011c062005801a00980a63a980ba0598cb65fe90520ea8ffa048832e25781020b987c6101963e03880b23368b4e03b964201187720308322396996e25f9cd9011c7c6005801a00980a63d281a63fe832e018891e04f804640b81061f182e659f92ee8d4a45657e40b358f95e60068016592823202c9641040c01600680260298ea602e895e01888b605988425fe90520ea8f4a0698ffa048832e52f811233680ee04081161da877203095160c8996e2a382f666e9cc273f927e145902e73e411700680ee0058b4e3368f4a0698116009801a04f80a60cb80628a2812630c902e54583222a38855049c026006813e59f80a62478ffa0cb806278192ee8d48136008946659584fa1389d121a89c79040ccda5338ffa040877203095160c8996e2a382f673641032d38cda3fe813e011902e040811716182b5040c91e4bb810204d83320089949044d50a52f94ce0068016544810e02c950d02ec0260298ffa04895964148016006802601894aa029832e56a80e254c833656583ae1f18ea65718f4a06c955622d8ffa25780ba3368b4e03b95ae044877203082f23964113005802600689620298ffa0cb806204f804640b8102041db4615e82b5040c91e0eb967e4bba35204d80226cd94660709b2259583e21649a8903bce8200640bb56a9532555801a00595b204395ae02cc1ba698869252c870d029c062005801a3d280a65e8956653496e65a6976202c97a641392c247f934210180ee57f80f25e440b30298062559a1864d840a701880a6532953e5a78406573a1865b3a2125a840a70188f4a02995c254980723d280b9029c062005801a00980a686180f2257891625880b204f8e023a0810232d81065eb94e25f397e65f297d20ea905212382e608d4107006802604f8e023d284721e580520b99c9e4a99b2a8d4a12a4b79b59040d59656095c656c95aa56b90528fb40a70188f4a0298962206811201fd596560807e54c820257140a701880263d29c8a37b8ff28fc8122) (ReplayFast.packedGroup 6 0x6f28056022899e002810a426401b3c1804e010801a30e8e6a3a280c240e401b00094fe0ba804a006803a6094057358a369004c0023ea977a002801200140530f48005012cf0628840472a1918a03740433c1924900fd45604a801900ed5d249b8a8500de1728158d7a3b5808d00cceda027402f3d38041002c12600240232ca9825002c02215f8586002800e0148066424908a4258e9239a802e048924a030805640d88be80ca11a40e805e38b8be230e931202580a600c80360fc949e32482a665082ad00dcbda425908a7d883ea807949e082a2d500cc0c240ea03240d80565ad80460269b7214c80920129f6201d402f0198e6a3a490964229092014802215c857e002802e0038cde035807e018803e017a05684685de2f6868600e980e00da01e4bf80da00c81060028f2a01a87be040967501ac02e5c580861d3403f019802e424857e003806200f800a0148e6a01f80d6422802201a91f26488f8638480f23bda0d26038a3214e406b8f893a6137966d018c066422805239a807e42e80d6424802215f800e1d480a6018966e4e984de1da8da203c406339a807e42e80d601880723e18da214f40633478b823d683f61da876e14f853a3848a3283440470328b821fb402730e8025008c116008403300b800a733904600c403b00282d61a14023049802100cc0327249d8a1b49d5d00cc03274086ce73740331b286e27b840230198022424803a011800e49280a600c403b3a29326035403339a8e8a424857215f800a00b800e00e88f649280c60308072018803201a903230c8c420c8406b3628d9618340630189d861ae9d4d018c6e21ac9ead00cdcca72386b673d4023011803215f8586002800e6c3806e41186866ca868a00d80220b5991e3d5909601a812200e88f60189bca6bf80ae72f99b673b8f1680780da73c40af00b80ae1b89bea7608b8e0f295b502bde7a708894a0f295a501bc04600380ce4248e8a01b924a029d5f616c406b33780d63ba80f9018c00a8ba9249011cce200c857215f8586002802e00380664248e7e3a28e6a0398062081822a0848b6629a80460fa83b20f9806a029868e3478eee18384961909d3a7a086ce79440a70298e8a1e380f101ac05a00b800a01a86861979e3e6ff827a26e40630198e8a00280e639f8106003805a39a8032161802e5778b7601a868619780960d380e20fc80623228b6e2d98c3e83480c2492409701a805a00b809600094fe8849851025c46256940637149bfe78f825226e4047425908a424802e002a01e6c38c9a0119aae1ad9b1100cc00e044801a02e806202580b600c8b0e0038e820418b362c9811a02b8b3a58f411b000862e56c4113018800202d9402044806202580022cc8b1a04195b27d09531044c06200080ba2cb95a902ec0b65ca8063003803202d811204680ba018411b5158b3204140bb041982e2ce80b902dc11a00c800e29b812e000809604981062c58b2a02d820656c99c656a40b72c380b6642963d04bcb0e161800e04b98f606f412f00c8b0e00381260418b166429831049c00e044403300c811b00380ce0038e9200640330468ed200c8b0e161800e0418b3263d89b9046c032045811a019812339f8105046c00e0068b161879831045ce9201940bb60c8b2651540af0458b2602b40b702d8b1604540330468ece3ba80ba18180662c385863a482ae00c40530038e8a014411b3a28065045d64a025983102dd642025982d02bd40e515809702d80960f78002241800a01a8ffa04580ae57188fa68883564a0878a04690de041411b3fe95f681ea1928c0815102bc0b624180ce025806a000841602b94a9045c906033809601a80b6349861e045810502dc5a602d8117241811339f80cd025c09600b8792000881a571820256540970f780022419a2204495be0338c421cc890680b809623b411319a9a220d08cd6000802e002881a4398fe202d95c2565a1ba30397be50281c256c9206315a04a56a8c228954097025a05500bc00a003802d043c00604395c269b95a5043c0025fb8832613410b419908600941070039625009ce8a00941032c09dfd03ecc9a7e28a69009c02609740f7009814903cc02629140ef00983b5039c02615440e30099105035c02642f40c30099bc102fc0264ee40bb00980f502cc02668040af009a22902ac02667240a70099945026c0262a04097009a15d023c026340407f0099fd901dc0264b140730099f25010c02634c403f39f80423028bea1a58072422909640e924a5d988361778f5a0b18e8a0e6803e0e1407301980431a58041019c00e03340635fa9455017c8be8468321015cbde2fe9039014d8de3eb404767c99f6326403300c98ae0118b1a6254047522803351f80322c9947500cd47e622402f5de8002559402700380bd007c93a001401b60b800256b40175de801320a97ed003d1de004801a3d2800e5598016861a43a25781a6232809638180e6015401700395663d2801200580960149361005c00e)) (q (ReplayFast.packedGroup 4 0xf802e60c403b00397ba3f894fe52780ea0ce9b4e60c8b1629493922a287f66ee926900bc00e2948012418804232795a640488ba0648a8a49a927a0358e8a3a680e62b581ce5c540238348ffe4018071005c0520158016008804a0358ede01c4023003801a346983a014996e005982e01795a632c8106612982636e802201580060118bce2f289b626c803a0f583c6065818a5cc8a56035800e61298263088b964a8810636e93b24eb80063b58ede0188f5e7ca80b2800977a1a68e8a00b9eb1018d9d601c9f123d19b763dc910e19682c100ec00e609982e0f38039011d3f60f58045005c00e006982e01795a632c8106612982636e8c22008983229489ae0058d1a8334017003801a5698052015906200180d2005405f003801a6098052015982e0418006569801600395a6216983a85c8e9a4188cca3ea8e3653f807a0ba80fe60c803a59b8eea06480be0e49456020931d015c00e004403700d8053003801d013d12e05d400b0029c41012c00a3e640430029099000c86a00097ba5a0889201640070028005007c00a043401b002801d004c10618795a63c1804e01080123c1804e01080f601280023c1804e010805660e801a0028051015cc328da8cbe) (ReplayFast.packedGroup 3 0x1d7847e36d8f1e19980a288b402f003805241887520419012005834e615966e1b7a3e235a8d368d14023003801256985b20058c3e19b811e86a97ba58c80060f3982e32c800a3d79012014805a20a977a2ec83463068b9a4a391f600880aa0354023003971663e9ab659b400b003801600285b219b8c3e047a1aa003800a16c801619b811e014800e5699012004800601680d63a28e6a20a807e5de9fb623b80ee00c860659b86de0a985822a5400b00395a6041982e00183d20f090120148012418804232f83462dc8c9e319800a005875221b805a000803a30f834e8308022))))) (q (ReplayFast.packedGroup 2 0x2a10a01683f620a977a3ea8025002c00e58c800e5698006016882a101977a33294fd000c00e569982e32c93ae041800a3d790120148012418801627580060f383d200887525ee8fe2016882a5de80d23ef83460398c1a5c580022e6928e37591f64c3802e53f80ea0ce802a4be804e) (ReplayFast.packedGroup 1 0x148e7e003801e3a4801a003801600480026128c3a00d800e00580026128052004a1725698006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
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
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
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
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z673:=zu 13 0 [12,15,5] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1013:=zl 19 0 [18,17,27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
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
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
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
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1363:=zu 26 0 [27,24,10] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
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
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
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
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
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
  have Z1947:=zu 37 0 [36,39,5] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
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
  have Z2382:=m.sepC 46 (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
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
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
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
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  intro h16 h48 h64 h78 h81 h86 h88 h92 h93 h112 h118
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s31544 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk107.2.2.1.2.2.2,bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z776,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z776,Z776⟩,⟨Z1481,(R (R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1481,Z1481⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z176,(m.conC 2 (by decide)),Z176,Z176⟩,⟨Z1002,(zp true [11,31,55] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R Z1624 u93 93),(zp false [3,17] [40] 0 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk49.1.1.2.2.2.2,(zp false [9,39,57] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z333,(zb 26 3 (by decide)),Z333,Z333⟩,⟨Z1193,(zp true [14,25,59] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z1863,(zp false [17,57] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨Z2671,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z2671,Z2671⟩⟩,⟨⟨Z488,(zb 57 3 (by decide)),Z488,Z488⟩,⟨Z1340,(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),Z1340,Z1340⟩,⟨Z2046,(zp false [30,51] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2839,(zp false [29,39,51] [] 0 0 (by decide)),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) u128 128),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z904 u22 22),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1538,(zp true [31,41,61] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk107.2.2.1.1.1,(R (R (zp false [6,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z194,(zb 8 2 (by decide)),Z194,Z194⟩,⟨(R Z1038 u88 88),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u64 Z1643 64),(zp false [5,18] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z352,(m.conC 11 (by decide)),Z352,Z352⟩,⟨Z1221,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1221,Z1221⟩,⟨Z1887,(zp false [20,33] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R u118 bk113.2.2.1.1.1 118),(R (zp false [23,24,54] [] 0 0 (by decide)) u88 88),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 62 2 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1364,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1364,Z1364⟩,⟨Z2079,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Z2079,Z2079⟩,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u128 128)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zl 61 0 [60,57,53,45,29] (by decide)) u54 54),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z956,(zp true [7,38,55] [] 0 0 (by decide)),Z956,Z956⟩,⟨Z1579,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1579,Z1579⟩,⟨bk109.1.2.1.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z247,(zb 17 0 (by decide)),Z247,Z247⟩,⟨(R u118 (R u86 Z1140 86) 118),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u118 (R u86 Z1140 86) 118),(R u118 (R u86 Z1140 86) 118)⟩,⟨Z1743,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z1743,Z1743⟩,⟨bk49.2.1.1.1.2.2,(zp false [17,30,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z369,(zb 38 2 (by decide)),Z369,Z369⟩,⟨Z1296,(zp true [19,22,31] [] 0 0 (by decide)),Z1296,Z1296⟩,⟨Z1965,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),Z1965,Z1965⟩,⟨(R u118 (R u86 Z2776 86) 118),(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),(R u118 (R u86 Z2776 86) 118),(R u118 (R u86 Z2776 86) 118)⟩⟩,⟨⟨Z589,(zp true [19,22] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R Z1409 u92 92),(zp true [25,31,59] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (R (zp false [3,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zl 57 0 [56,59,61,49,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z985 u81 81),(zp true [11,14,59] [] 0 0 (by decide)),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1597,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1597,Z1597⟩,⟨bk109.2.1.2.1.2,(R (zp false [9,23,33] [] 0 0 (by decide)) u88 88),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩⟩,⟨⟨Z300,(zb 20 2 (by decide)),Z300,Z300⟩,⟨Z1161,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1161,Z1161⟩,⟨bk107.1.1.2.2.1.2,(zp false [9,51] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2647,(zp false [18,24,30] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z429,(zb 44 2 (by decide)),Z429,Z429⟩,⟨Z1319,(R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1319,Z1319⟩,⟨Z2006,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2006,Z2006⟩,⟨Z2819,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z674 16),(zp true [35,55] [32] 0 1 (by decide)),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1426,(zp true [26,31,61] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(zu 57 1 [61,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.sepC 59 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u16 Z782 16),(zp true [7,19,22] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1490,(R (R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1490,Z1490⟩,⟨Z2242,(zp false [5,29,39] [] 0 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨Z181,(zb 0 5 (by decide)),Z181,Z181⟩,⟨Z1006,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1006,Z1006⟩,⟨(R u16 Z1628 16),(R (zp false [3,23] [40] 0 0 (by decide)) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,18,24] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z340,(zb 27 2 (by decide)),Z340,Z340⟩,⟨(R Z1197 u88 88),(zp true [14,26,59] [] 0 0 (by decide)),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1870,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1870,Z1870⟩,⟨Z2675,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z2675,Z2675⟩⟩,⟨⟨Z501,(m.conC 8 (by decide)),Z501,Z501⟩,⟨Z1350,(zp true [22,31,41] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨Z2050,(zp false [39,57] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R u64 Z2848 64),(zp false [33,51,57] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,bk45.2.2.2.1.1,bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z908 u22 22),(zp true [7,31,35] [] 0 0 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u86 Z1556 86),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨bk45.1.2.2.1.1,(zp false [6,24,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 11 1 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1056,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1056,Z1056⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨bk113.1.2.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z356,(zb 35 0 (by decide)),Z356,Z356⟩,⟨(R Z1225 u22 22),(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1225 u22 22),(R Z1225 u22 22)⟩,⟨bk45.1.1.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1371,(zp true [22,55,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2088,(zp false [3,17,51] [] 0 0 (by decide)),Z2088,Z2088⟩,bk113.2.2.2.2.1.2⟩⟩,⟨⟨⟨Z87,(R u118 (zu 61 1 [57,53,29] (by decide)) 118),Z87,Z87⟩,⟨Z962,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z962,Z962⟩,⟨Z1583,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1583,Z1583⟩,⟨bk109.1.2.1.1.2,(zp false [9,17,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z262,(zb 17 4 (by decide)),Z262,Z262⟩,⟨Z1149,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1149,Z1149⟩,⟨Z1768,(zp false [6,39] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk113.2.1.2.1.2.1,(zp false [18,20,33] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z373 16),(zb 41 1 (by decide)),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1306 u81 81) u93 93),(zp true [19,22,55] [] 0 0 (by decide)),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u118 Z1972 118),(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 (R u86 Z2780 86) 118),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R u118 (R u86 Z2780 86) 118),(R u118 (R u86 Z2780 86) 118)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1414,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1414,Z1414⟩,⟨Z2176,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Z2176,Z2176⟩,(zu 57 1 [56,59,41] (by decide))⟩⟩,⟨⟨⟨Z141,(R u64 (zu 63 0 [62,61,31] (by decide)) 64),Z141,Z141⟩,⟨Z990,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z990,Z990⟩,⟨Z1606,(zp true [41,61,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [9,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z315,(zb 23 1 (by decide)),Z315,Z315⟩,⟨Z1167,(zp true [14,19,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1833,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z1833,Z1833⟩,⟨Z2653,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2653,Z2653⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 48 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1323,(zp true [19,55,59] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2018,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2018,Z2018⟩,⟨Z2823,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z2823,Z2823⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1431,(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1431,Z1431⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (zu 59 0 [63,51,27] (by decide)) 64),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u16 Z789 16),(zp true [7,19,59] [] 0 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1522,(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1522,Z1522⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,30,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z186,(zb 5 0 (by decide)),Z186,Z186⟩,⟨Z1013,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1013,Z1013⟩,⟨(R u64 Z1634 64),(zp false [3,30] [46] 0 1 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z344,(zb 28 4 (by decide)),Z344,Z344⟩,⟨Z1207,(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1207,Z1207⟩,⟨Z1877,(zp false [18,39] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨Z2679,(zp false [20,29,39] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨(R Z508 u78 78),(zb 61 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1354 u92 92),(zp true [22,31,61] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2056,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),Z2056,Z2056⟩,(R u64 (zu 55 0 [51,63,23] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,bk109.2.2.2.1.2.2,bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u86 Z926 86),(zp true [7,35,37] [] 0 0 (by decide)),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R (R Z1568 u78 78) u93 93),(zp true [35,37,38] [] 0 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 13 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1065 u22 22),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(zp false [5,33] [46] 0 1 (by decide)),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u118 bk113.1.2.2.2.1 118),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z360,(zb 35 4 (by decide)),Z360,Z360⟩,⟨Z1266,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1266,Z1266⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u118 (R u86 Z2764 86) 118),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),(R u118 (R u86 Z2764 86) 118),(R u118 (R u86 Z2764 86) 118)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,26] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1385,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1385,Z1385⟩,⟨(R Z2097 u112 112),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(zu 57 0 [56,41,25] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z970,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z970,Z970⟩,⟨Z1587,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1587,Z1587⟩,⟨bk45.2.1.2.2.1,(zp false [9,18,29] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R Z272 u22 22),(zb 18 2 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1153,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z1781,(zp false [9,17] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z392,(zb 41 5 (by decide)),Z392,Z392⟩,⟨Z1310,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1310,Z1310⟩,⟨(R u118 Z1983 118),(zp false [24,29] [40] 0 0 (by decide)),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2796,(zp false [24,29,39] [] 0 0 (by decide)),Z2796,Z2796⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1418,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1418,Z1418⟩,⟨Z2200,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2200,Z2200⟩,(zu 57 1 [59,61,49] (by decide))⟩⟩,⟨⟨⟨Z161,(R u64 (zu 63 0 [61,59,55] (by decide)) 64),Z161,Z161⟩,⟨Z994,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z994,Z994⟩,⟨Z1616,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112),Z1616,Z1616⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z320,(zb 25 0 (by decide)),Z320,Z320⟩,⟨Z1185,(zp true [14,22,31] [] 0 0 (by decide)),Z1185,Z1185⟩,⟨Z1850,(zp false [17,29] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2661,(zp false [18,29,30] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z463,(zb 51 4 (by decide)),Z463,Z463⟩,⟨Z1327,(zp true [22,25,31] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2025,(zp false [29,33] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2831,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z2831,Z2831⟩⟩,⟨⟨Z750,(R (R (zp true [47,59] [32] 0 0 (by decide)) u48 48) u112 112),Z750,Z750⟩,⟨Z1435,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1435,Z1435⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,22,55] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1529,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1529,Z1529⟩,⟨bk107.2.1.2.2.1.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z190,(zb 5 4 (by decide)),Z190,Z190⟩,⟨Z1025,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1025,Z1025⟩,⟨(R u16 Z1639 16),(zp false [3,57] [46] 0 1 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R (zp false [17,23,27] [] 0 0 (by decide)) u88 88) u92 92),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z348,(zb 29 3 (by decide)),Z348,Z348⟩,⟨Z1211,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1211,Z1211⟩,⟨Z1883,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z1883,Z1883⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u88 88) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z512,(zb 61 4 (by decide)),Z512,Z512⟩,⟨Z1360,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1360,Z1360⟩,⟨Z2065,(zp false [3,6,29] [] 0 0 (by decide)),Z2065,Z2065⟩,(R u118 (zu 55 1 [54,53,51] (by decide)) 118)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,bk109.2.2.2.2.2.1,bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z941,(zp true [7,37,38] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1575,(zp true [35,38,55] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.2.1.2,(zp false [6,29,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 14 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u118 (R u86 Z1130 86) 118),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R u118 (R u86 Z1130 86) 118),(R u118 (R u86 Z1130 86) 118)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,57] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.1,(zp false [17,29,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z365,(zb 37 3 (by decide)),Z365,Z365⟩,⟨Z1279,(zp true [14,59,61] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z1947,(R (zp false [23,29] [40] 0 0 (by decide)) u88 88),Z1947,Z1947⟩,⟨(R u118 Z2772 118),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z565,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u48 48) u78 78) u112 112),Z565,Z565⟩,⟨Z1403,(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),Z1403,Z1403⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,20,30] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 0 [59,49,41] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zu 62 1 [58,54,30] (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z981,(zp true [11,14,25] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1591,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1591,Z1591⟩,⟨bk45.2.1.2.1.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨(R u86 Z285 86),(zb 19 3 (by decide)),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1157,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1157,Z1157⟩,⟨bk43.1.1.2.2.1.2,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨Z2628,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Z2628,Z2628⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 42 4 (by decide)),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1315,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1315,Z1315⟩,⟨(R u118 Z1989 118),(zp false [24,39] [46] 0 0 (by decide)),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2811,(zp false [24,33,51] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1422,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1422,Z1422⟩,⟨Z2204,(zp false [3,29,51] [] 0 0 (by decide)),Z2204,Z2204⟩,(zu 57 1 [59,49,25] (by decide))⟩⟩,⟨⟨⟨Z167,(m.conC 0 (by decide)),Z167,Z167⟩,⟨Z998,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z998,Z998⟩,⟨(R Z1620 u93 93),(zp true [59,61,62] [] 0 0 (by decide)),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk49.1.1.1.1.1,(zp false [9,30,54] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z329,(zb 25 5 (by decide)),Z329,Z329⟩,⟨Z1189,(zp true [14,22,62] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1858,(zp false [17,39] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨Z2666,(zp false [18,29,54] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z475,(zb 54 5 (by decide)),Z475,Z475⟩,⟨Z1332,(zp true [22,26,59] [] 0 0 (by decide)),Z1332,Z1332⟩,⟨Z2038,(zp false [29,51] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2835,(zp false [29,30,54] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R Z772 u80 80),(zp true [55,61] [32] 0 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1471,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),Z1471,Z1471⟩,⟨bk107.1.2.2.1.1,(zp false [5,18,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk107.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk107.2.2.2.2.2.2,bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u16 Z778 16),(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1487,(R (R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1487,Z1487⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z178,(zb 0 3 (by decide)),Z178,Z178⟩,⟨Z1003,(zp true [11,31,59] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨Z1625,(zp false [3,17] [46] 0 1 (by decide)),Z1625,Z1625⟩,⟨(R u49 Z2505 49),(zp false [9,51,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z334,(zb 26 4 (by decide)),Z334,Z334⟩,⟨Z1194,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1194,Z1194⟩,⟨Z1866,(zp false [18,20] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨Z2672,(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z2672,Z2672⟩⟩,⟨⟨Z489,(m.conC 2 (by decide)),Z489,Z489⟩,⟨Z1341,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1341,Z1341⟩,⟨Z2047,(zp false [30,54] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2840,(zp false [29,39,54] [] 0 0 (by decide)),Z2840,Z2840⟩⟩⟩,⟨⟨⟨Z35,(R (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) u128 128),Z35,Z35⟩,⟨(R Z905 u22 22),(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R Z1540 u22 22),(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨bk45.1.2.2.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 8 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1040 u88 88) u92 92),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u64 (R u16 Z1644 16) 64),(zp false [5,20] [46] 0 1 (by decide)),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z353,(zb 33 0 (by decide)),Z353,Z353⟩,⟨(R Z1222 u22 22),(zp true [14,37,59] [] 0 0 (by decide)),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1888,(zp false [20,39] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.2.1.1,(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 62 3 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1365,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1365,Z1365⟩,⟨Z2081,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2081,Z2081⟩,(m.sepC 56 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u118 (zu 61 1 [60,57,53] (by decide)) 118),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z957,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z957,Z957⟩,⟨Z1580,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1580,Z1580⟩,⟨bk109.1.2.2.1.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z249,(zb 17 1 (by decide)),Z249,Z249⟩,⟨(R u118 (R u86 Z1141 86) 118),(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),(R u118 (R u86 Z1141 86) 118),(R u118 (R u86 Z1141 86) 118)⟩,⟨Z1744,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1744,Z1744⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,30,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zb 38 3 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R Z1301 u81 81) u93 93),(zp true [19,22,35] [] 0 0 (by decide)),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R Z1966 u54 54),(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u118 Z2777 118),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z593,(zp true [19,31] [32] 0 1 (by decide)),Z593,Z593⟩,⟨(R Z1410 u92 92),(zp true [25,31,61] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zl 62 1 [60,58,54,46,30] (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R Z986 u81 81),(zp true [11,19,26] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1603,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1603,Z1603⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨Z308,(zb 20 4 (by decide)),Z308,Z308⟩,⟨Z1163,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1163,Z1163⟩,⟨bk107.1.1.2.2.1.1,(zp false [17,18] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2648,(zp false [18,24,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 44 4 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1320,(R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1320,Z1320⟩,⟨Z2009,(R (zp false [27,33] [40] 0 0 (by decide)) u92 92),Z2009,Z2009⟩,⟨Z2820,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z2820,Z2820⟩⟩,⟨⟨Z679,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),Z679,Z679⟩,⟨Z1427,(zp true [26,31,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (zu 59 0 [57,63,51] (by decide)) 64),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z783 16),(zp true [7,19,31] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1491,(R (R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1491,Z1491⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z182,(zb 3 1 (by decide)),Z182,Z182⟩,⟨Z1007,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1007,Z1007⟩,⟨Z1630,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1630,Z1630⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z341,(zb 28 0 (by decide)),Z341,Z341⟩,⟨(R Z1198 u88 88),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1873,(zp false [18,29] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨Z2676,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z2676,Z2676⟩⟩,⟨⟨Z505,(zb 59 3 (by decide)),Z505,Z505⟩,⟨Z1351,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1351,Z1351⟩,⟨Z2052,(zp false [51,54] [46] 0 1 (by decide)),Z2052,Z2052⟩,(R u64 (zu 55 0 [54,63,23] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,bk45.2.2.2.2.1.2,bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u86 Z920 86),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1558,(zp true [31,55,59] [] 0 0 (by decide)),Z1558,Z1558⟩,⟨bk45.1.2.2.1.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 11 3 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1062,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1062,Z1062⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),(zp false [5,29] [46] 0 1 (by decide)),(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨bk113.1.2.1.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z357,(zb 35 1 (by decide)),Z357,Z357⟩,⟨(R Z1227 u22 22),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨bk45.1.1.2.2.2.2,(R (zp false [23,24] [40] 0 0 (by decide)) u88 88),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.1,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1381,(zp true [22,55,61] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2091,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),Z2091,Z2091⟩,bk113.2.2.2.2.2.2⟩⟩,⟨⟨⟨Z88,(R u118 (zu 61 1 [53,45,29] (by decide)) 118),Z88,Z88⟩,⟨Z967,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z967,Z967⟩,⟨Z1584,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1584,Z1584⟩,⟨bk109.2.1.2.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z265,(zb 17 5 (by decide)),Z265,Z265⟩,⟨Z1150,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u93 93) u112 112),Z1150,Z1150⟩,⟨Z1778,(zp false [6,51] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk113.2.1.2.1.1,(zp false [18,20,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z380,(zb 41 2 (by decide)),Z380,Z380⟩,⟨Z1307,(zp true [19,22,62] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨(R u118 Z1975 118),(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 Z2781 118),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1415,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1415,Z1415⟩,⟨Z2177,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),Z2177,Z2177⟩,(zu 57 1 [56,59,25] (by decide))⟩⟩,⟨⟨⟨Z157,(R u64 (zu 63 0 [62,59,55] (by decide)) 64),Z157,Z157⟩,⟨Z991,(zp true [11,25,59] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1607,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112),Z1607,Z1607⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z316,(zb 23 2 (by decide)),Z316,Z316⟩,⟨Z1168,(zp true [14,19,61] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z1837,(zp false [17,24] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨Z2654,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),Z2654,Z2654⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 48 4 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1324,(zp true [19,61,62] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2020,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2020,Z2020⟩,⟨Z2827,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨Z688,(zp true [41,55] [32] 0 1 (by decide)),Z688,Z688⟩,⟨Z1432,(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1432,Z1432⟩,⟨(R u43 Z2225 43),(zp false [5,6,29] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zl 59 0 [58,57,51,43,27] (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u16 Z791 16),(zp true [7,22,25] [] 0 0 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1523,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1523,Z1523⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z187,(zb 5 1 (by decide)),Z187,Z187⟩,⟨Z1014,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1014,Z1014⟩,⟨(R u64 (R u16 Z1635 16) 64),(zp false [3,39] [46] 0 1 (by decide)),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨bk113.1.2.1.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z345,(zb 28 5 (by decide)),Z345,Z345⟩,⟨Z1208,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1208,Z1208⟩,⟨Z1879,(zp false [18,51] [46] 0 1 (by decide)),Z1879,Z1879⟩,⟨Z2680,(zp false [20,29,51] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨Z509,(zb 61 1 (by decide)),Z509,Z509⟩,⟨(R Z1355 u92 92),(zp true [22,31,62] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2059,(zp false [3,5,29] [] 0 0 (by decide)),Z2059,Z2059⟩,(zu 55 0 [51,39,23] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,bk109.2.2.2.1.2.1,bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u86 Z927 86),(zp true [7,35,38] [] 0 0 (by decide)),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1572,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1572,Z1572⟩,⟨bk109.1.2.2.2.2.1,(zp false [6,29,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 13 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u86 Z1071 86),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,39] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨(R u16 Z361 16),(zb 36 5 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1267,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1267,Z1267⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [23,27] [40] 0 0 (by decide)) u88 88) u92 92),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u118 Z2768 118),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1386,(zp true [25,26,59] [] 0 0 (by decide)),Z1386,Z1386⟩,⟨(R Z2099 u112 112),(zp false [3,18,51] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(zu 57 0 [59,61,49] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zl 62 0 [60,58,54,46,30] (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z971,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z971,Z971⟩,⟨Z1588,(zp true [37,59,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.2.1.2.2.2.1,(zp false [9,18,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨(R u86 Z276 86),(zb 18 4 (by decide)),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1154,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1154,Z1154⟩,⟨Z1782,(zp false [9,20] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 42 0 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1311,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1311,Z1311⟩,⟨(R u118 Z1985 118),(zp false [24,29] [46] 0 0 (by decide)),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2797,(zp false [24,29,54] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1419,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1419,Z1419⟩,⟨Z2201,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),Z2201,Z2201⟩,(zu 57 1 [59,61,41] (by decide))⟩⟩,⟨⟨⟨Z162,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),Z162,Z162⟩,⟨Z995,(zp true [11,26,59] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1617,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),Z1617,Z1617⟩,⟨bk49.1.1.1.1.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z321,(zb 25 1 (by decide)),Z321,Z321⟩,⟨Z1186,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z1186,Z1186⟩,⟨Z1851,(zp false [17,29] [46] 0 1 (by decide)),Z1851,Z1851⟩,⟨Z2662,(zp false [18,29,33] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z471,(zb 51 5 (by decide)),Z471,Z471⟩,⟨Z1328,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1328,Z1328⟩,⟨Z2028,(zp false [29,39] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨Z2832,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z2832,Z2832⟩⟩,⟨⟨Z761,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),Z761,Z761⟩,⟨Z1439,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1439,Z1439⟩,⟨bk107.2.1.1.1.1,(zp false [5,17,29] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) u128 128),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,22,59] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1531,(zp true [31,38,62] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk107.2.1.2.1.1,(zp false [6,18,54] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z191,(zb 6 0 (by decide)),Z191,Z191⟩,⟨Z1031,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1031,Z1031⟩,⟨(R u64 Z1640 64),(zp false [5,6] [46] 0 1 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2522,(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z349,(zb 30 0 (by decide)),Z349,Z349⟩,⟨Z1218,(zp true [14,31,55] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1884,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z1884,Z1884⟩,⟨(R u118 bk113.2.2.1.2.1 118),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 62 0 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1361,(zp true [22,38,55] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨Z2068,(zp false [3,6,39] [] 0 0 (by decide)),Z2068,Z2068⟩,(R u118 (zu 55 1 [54,53,39] (by decide)) 118)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.sepC 61 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z945,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z945,Z945⟩,⟨Z1576,(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1576,Z1576⟩,⟨bk109.2.1.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 14 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u118 (R u86 Z1131 86) 118),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u118 (R u86 Z1131 86) 118),(R u118 (R u86 Z1131 86) 118)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [6,17] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2575,(zp false [17,29,51] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z366,(zb 37 4 (by decide)),Z366,Z366⟩,⟨Z1283,(zp true [19,22,25] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z1950,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),Z1950,Z1950⟩,⟨(R u118 (R u86 Z2773 86) 118),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),(R u118 (R u86 Z2773 86) 118),(R u118 (R u86 Z2773 86) 118)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1404,(zp true [25,31,41] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,20,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zu 57 0 [59,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z982,(zp true [11,14,26] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1592,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1592,Z1592⟩,⟨bk45.2.2.1.2.1,(R (R (zp false [9,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨Z286,(zb 19 4 (by decide)),Z286,Z286⟩,⟨Z1158,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1158,Z1158⟩,⟨bk43.1.1.2.2.1.1,(zp false [9,30] [46] 0 1 (by decide)),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨Z2639,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),Z2639,Z2639⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 42 5 (by decide)),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1316,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1316,Z1316⟩,⟨Z1991,(zp false [24,54] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨Z2815,(zp false [24,51,57] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1423,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1423,Z1423⟩,⟨Z2205,(zp false [3,29,54] [] 0 0 (by decide)),Z2205,Z2205⟩,(zu 57 1 [59,41,25] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 0 1 (by decide)),Z172,Z172⟩,⟨Z999,(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),Z999,Z999⟩,⟨(R Z1621 u93 93),(zp false [3,5] [46] 0 1 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk49.1.1.2.1.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z330,(zb 26 0 (by decide)),Z330,Z330⟩,⟨Z1190,(zp true [14,25,26] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z1859,(zp false [17,39] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨Z2667,(zp false [18,29,57] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨Z478,(zb 55 3 (by decide)),Z478,Z478⟩,⟨Z1333,(zp true [22,26,62] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨Z2041,(zp false [29,54] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2836,(zp false [29,33,39] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R Z773 u80 80),(zp true [7,11,31] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1473,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z1473,Z1473⟩,⟨bk107.2.1.1.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk107.2.2.2.1.2.2⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,bk107.2.2.2.2.2.1,bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u16 Z779 16),(zp true [7,14,31] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1488,(R (R (R (zp true [28,38,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1488,Z1488⟩,⟨bk107.2.1.1.2.1.2,(zp false [5,29,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z179,(m.conC 3 (by decide)),Z179,Z179⟩,⟨Z1004,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1004,Z1004⟩,⟨Z1626,(zp false [3,18] [46] 0 1 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.1.2.1,(zp false [17,18,20] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z335,(zb 27 0 (by decide)),Z335,Z335⟩,⟨(R Z1195 u88 88),(zp true [14,26,31] [] 0 0 (by decide)),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1867,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z1867,Z1867⟩,⟨Z2673,(zp false [20,24,29] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨Z499,(zb 59 0 (by decide)),Z499,Z499⟩,⟨Z1342,(zp true [22,31,35] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨Z2048,(zp false [33,57] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u64 Z2845 64),(zp false [29,51,54] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.sepC 60 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R Z906 u22 22),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1541 u22 22),(R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨bk45.2.1.1.1.1,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 9 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R (R Z1041 u88 88) u92 92),(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u64 (R u16 Z1645 16) 64),(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨bk49.1.2.1.1.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z354,(zb 33 4 (by decide)),Z354,Z354⟩,⟨(R Z1223 u22 22),(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z1889,(zp false [20,51] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.2,(R (R (zp false [23,27,29] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 62 4 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1368,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1368,Z1368⟩,⟨Z2082,(zp false [3,17,29] [] 0 0 (by decide)),Z2082,Z2082⟩,bk49.2.2.2.1.1⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R u118 (zu 61 1 [60,53,29] (by decide)) 118),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z958,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z958,Z958⟩,⟨Z1581,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1581,Z1581⟩,⟨bk109.1.2.1.2.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z256,(zb 17 2 (by decide)),Z256,Z256⟩,⟨(R (R u86 Z1142 86) u88 88),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨Z1754,(zp false [6,29] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,39,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u16 Z371 16),(zb 38 5 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R (R Z1302 u81 81) u93 93),(zp true [19,22,38] [] 0 0 (by decide)),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R Z1967 u54 54),(R (zp false [23,33] [46] 0 1 (by decide)) u88 88),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u118 (R u86 Z2778 86) 118),(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),(R u118 (R u86 Z2778 86) 118),(R u118 (R u86 Z2778 86) 118)⟩⟩,⟨⟨Z606,(R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u112 112),Z606,Z606⟩,⟨(R Z1411 u92 92),(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2155,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),Z2155,Z2155⟩,(zl 57 0 [59,61,49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R u64 (zu 63 0 [62,61,59] (by decide)) 64),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z988 u81 81),(R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1604,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1604,Z1604⟩,⟨Z2382,(zp false [9,24,30] [] 0 0 (by decide)),Z2382,Z2382⟩⟩,⟨⟨Z309,(zb 22 3 (by decide)),Z309,Z309⟩,⟨Z1164,(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨bk107.1.1.2.2.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2650,(zp false [18,24,54] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(m.conC 4 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1321,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1321,Z1321⟩,⟨Z2012,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z2012,Z2012⟩,⟨Z2821,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z682 16),(zp true [37,55] [32] 0 1 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1428,(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1428,Z1428⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u64 (zu 59 0 [57,63,27] (by decide)) 64),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u16 Z785 16),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1519,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1519,Z1519⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z184,(zb 3 2 (by decide)),Z184,Z184⟩,⟨Z1008,(zp true [11,41,59] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R u16 Z1631 16),(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,18,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z342,(zb 28 1 (by decide)),Z342,Z342⟩,⟨(R Z1199 u88 88),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1875,(zp false [18,30] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨Z2677,(zp false [20,29,30] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R Z506 u78 78),(m.conC 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1352,(zp true [22,31,55] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨Z2053,(zp false [51,57] [46] 0 1 (by decide)),Z2053,Z2053⟩,(zu 55 0 [54,39,23] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,bk45.2.2.1.2.2.2,bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u86 Z921 86),(zp true [7,31,55] [] 0 0 (by decide)),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u86 Z1560 86),(zp true [31,55,62] [] 0 0 (by decide)),(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 11 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R Z1063 u22 22),(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(zp false [5,30] [40] 1 0 (by decide)),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z358 16),(zb 35 2 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1254,(zp true [14,41,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1913,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),Z1913,Z1913⟩,⟨(R u118 Z2762 118),(R (R (zp false [23,27,54] [] 0 0 (by decide)) u88 88) u92 92),(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,14] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1382,(zp true [22,55,62] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2094,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2094,Z2094⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zl 61 1 [60,63,57,45,29] (by decide)) u128 128),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z968,(zp true [7,55,59] [] 0 0 (by decide)),Z968,Z968⟩,⟨Z1585,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2328 109),(R (zp false [9,18,23] [] 0 0 (by decide)) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z268 u22 22),(zb 18 0 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1151,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1151,Z1151⟩,⟨Z1779,(zp false [6,54] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z383,(zb 41 3 (by decide)),Z383,Z383⟩,⟨Z1308,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1308,Z1308⟩,⟨(R u118 Z1979 118),(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨Z2787,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z615 u92 92),(zp true [22,62] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1416,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1416,Z1416⟩,⟨Z2178,(zp false [3,24,39] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 57 1 [56,61,41] (by decide))⟩⟩,⟨⟨⟨Z159,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),Z159,Z159⟩,⟨Z992,(zp true [11,25,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1608,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112),Z1608,Z1608⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z318,(zb 24 0 (by decide)),Z318,Z318⟩,⟨Z1173,(zp true [14,22,26] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1840,(R (zp false [17,27] [40] 0 0 (by decide)) u92 92),Z1840,Z1840⟩,⟨Z2659,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z2659,Z2659⟩⟩,⟨⟨Z455,(zb 51 1 (by decide)),Z455,Z455⟩,⟨Z1325,(zp true [22,25,26] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2021,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z2021,Z2021⟩,⟨Z2828,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨Z696,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),Z696,Z696⟩,⟨Z1433,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1433,Z1433⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 59 1 [58,57,51] (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u16 Z794 16),(zp true [7,22,31] [] 0 0 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1525,(zp true [31,35,55] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk43.2.2.1.1.1,(zp false [6,17,29] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z188,(zb 5 2 (by decide)),Z188,Z188⟩,⟨Z1018,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1018,Z1018⟩,⟨Z1636,(zp false [3,51] [46] 0 1 (by decide)),Z1636,Z1636⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z346,(zb 29 0 (by decide)),Z346,Z346⟩,⟨Z1209,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1209,Z1209⟩,⟨Z1880,(zp false [18,54] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨Z2681,(zp false [20,29,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z510 u78 78),(m.conC 7 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1357 u92 92),(R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2061,(zp false [3,5,39] [] 0 0 (by decide)),Z2061,Z2061⟩,(R u64 (zu 55 0 [63,39,23] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,bk109.2.2.2.1.1,bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z933 u81 81),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1573,(zp true [35,37,55] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.1.2.2.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 13 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R (R Z1094 u81 81) u93 93),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [5,51] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.2.1.1.1.1,(zp false [17,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z363,(zb 37 0 (by decide)),Z363,Z363⟩,⟨Z1276,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1276,Z1276⟩,⟨Z1939,(R (R (zp false [23,27] [40] 1 0 (by decide)) u88 88) u92 92),Z1939,Z1939⟩,⟨(R u118 (R u86 Z2769 86) 118),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),(R u118 (R u86 Z2769 86) 118),(R u118 (R u86 Z2769 86) 118)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1397,(zp true [25,26,62] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨(R Z2100 u112 112),(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zu 57 0 [59,61,41] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zu 62 1 [60,58,30] (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z979,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z979,Z979⟩,⟨Z1589,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1589,Z1589⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z277,(zb 18 5 (by decide)),Z277,Z277⟩,⟨Z1155,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1155,Z1155⟩,⟨Z1784,(R (zp false [9,23] [40] 0 0 (by decide)) u88 88),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [18,23,33] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z402 u88 88),(zb 42 2 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1312,(zp true [19,31,55] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u118 Z1986 118),(zp false [24,33] [46] 0 1 (by decide)),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2807,(zp false [24,29,57] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1420,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1420,Z1420⟩,⟨Z2202,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),Z2202,Z2202⟩,(zu 57 1 [59,61,25] (by decide))⟩⟩,⟨⟨⟨Z164,(R u64 (zu 63 0 [61,55,31] (by decide)) 64),Z164,Z164⟩,⟨Z996,(zp true [11,26,62] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1618,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),Z1618,Z1618⟩,⟨bk49.1.1.1.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z323,(zb 25 2 (by decide)),Z323,Z323⟩,⟨Z1187,(zp true [14,22,55] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z1853,(zp false [17,30] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨Z2663,(zp false [18,29,39] [] 0 0 (by decide)),Z2663,Z2663⟩⟩,⟨⟨Z472,(zb 54 0 (by decide)),Z472,Z472⟩,⟨Z1329,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1329,Z1329⟩,⟨Z2029,(zp false [29,39] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨Z2833,(zp false [29,30,33] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨Z764,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),Z764,Z764⟩,⟨Z1467,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z1467,Z1467⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,17,30] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) u128 128),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,22,62] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1532,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1532,Z1532⟩,⟨bk107.2.1.1.2.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z192,(zb 6 4 (by decide)),Z192,Z192⟩,⟨(R (R Z1036 u88 88) u92 92),(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u64 (R u16 Z1641 16) 64),(zp false [5,9] [46] 0 1 (by decide)),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z350,(zb 30 1 (by decide)),Z350,Z350⟩,⟨Z1219,(zp true [14,31,62] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨Z1885,(zp false [20,29] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R u118 bk113.2.2.1.1.2.2 118),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),(R u118 bk113.2.2.1.1.2.2 118),(R u118 bk113.2.2.1.1.2.2 118)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 6 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1362,(zp true [22,38,62] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2076,(zp false [3,9,39] [] 0 0 (by decide)),Z2076,Z2076⟩,(zu 55 1 [54,51,39] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R u64 (zu 61 0 [60,63,57] (by decide)) 64),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z953,(zp true [7,37,55] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1577,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1577,Z1577⟩,⟨bk109.2.1.1.2.2.2,(zp false [9,17,18] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 14 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u86 Z1138 86),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1731,(zp false [6,18] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk49.2.1.2.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 38 0 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1284,(zp true [19,22,26] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z1956,(R (zp false [23,29] [46] 0 0 (by decide)) u88 88),Z1956,Z1956⟩,⟨(R u118 Z2774 118),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1407 u92 92),(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,20,54] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 0 [61,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z983 u81 81),(zp true [11,14,41] [] 0 0 (by decide)),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1593,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1593,Z1593⟩,⟨bk109.2.1.2.2.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R u86 Z289 86),(zb 20 0 (by decide)),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1159,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1159,Z1159⟩,⟨Z1807,(zp false [9,33] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨Z2645,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2645,Z2645⟩⟩,⟨⟨Z406,(zb 44 0 (by decide)),Z406,Z406⟩,⟨Z1317,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1317,Z1317⟩,⟨Z1996,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1996,Z1996⟩,⟨Z2817,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z2817,Z2817⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(zp true [31,55] [32] 0 1 (by decide)),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1424,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1424,Z1424⟩,⟨Z2206,(zp false [3,30,39] [] 0 0 (by decide)),Z2206,Z2206⟩,(zu 57 1 [61,49,41] (by decide))⟩⟩,⟨⟨⟨Z173,(m.conC 1 (by decide)),Z173,Z173⟩,⟨Z1000,(zp true [11,31,41] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨(R Z1622 u93 93),(zp false [3,6] [46] 0 1 (by decide)),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk49.1.1.2.1.2.2,(zp false [9,33,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z331,(zb 26 1 (by decide)),Z331,Z331⟩,⟨Z1191,(zp true [14,25,41] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1861,(zp false [17,51] [46] 0 1 (by decide)),Z1861,Z1861⟩,⟨Z2668,(zp false [18,39,51] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z480,(m.conC 9 (by decide)),Z480,Z480⟩,⟨Z1338,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1338,Z1338⟩,⟨Z2043,(zp false [30,33] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2837,(zp false [29,33,51] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1475,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1475,Z1475⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk107.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk107.2.2.1.2.2.1,bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u16 Z780 16),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1489,(R (zp true [28,38,62] [] 0 0 (by decide)) u93 93),Z1489,Z1489⟩,⟨(R u107 Z2241 107),(zp false [5,29,33] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z180,(zb 0 4 (by decide)),Z180,Z180⟩,⟨Z1005,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1005,Z1005⟩,⟨Z1627,(zp false [3,20] [46] 0 1 (by decide)),Z1627,Z1627⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z336,(zb 27 1 (by decide)),Z336,Z336⟩,⟨(R Z1196 u88 88),(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1869,(R (zp false [18,27] [40] 0 0 (by decide)) u92 92),Z1869,Z1869⟩,⟨Z2674,(zp false [20,24,54] [] 0 0 (by decide)),Z2674,Z2674⟩⟩,⟨⟨Z500,(zb 59 1 (by decide)),Z500,Z500⟩,⟨Z1343,(zp true [22,31,37] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨Z2049,(zp false [39,54] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2847,(zp false [33,39,57] [] 0 0 (by decide)),Z2847,Z2847⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,bk45.2.2.2.2.1.1,bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z907,(R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z907,Z907⟩,⟨(R Z1545 u22 22),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨bk45.2.1.1.1.2.2,(zp false [6,24,29] [] 0 0 (by decide)),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 11 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1042,(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u93 93),Z1042,Z1042⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R (zp false [5,27] [40] 0 0 (by decide)) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u118 bk113.1.2.2.1.1 118),(zp false [17,24,30] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨(R u16 Z355 16),(zb 34 4 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R Z1224 u22 22),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1224 u22 22),(R Z1224 u22 22)⟩,⟨Z1890,(zp false [20,54] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [7,11] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1369,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1369,Z1369⟩,⟨Z2085,(zp false [3,17,39] [] 0 0 (by decide)),Z2085,Z2085⟩,bk113.2.2.2.1.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u118 (zu 61 1 [57,53,45] (by decide)) 118),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z959,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z959,Z959⟩,⟨Z1582,(zp true [37,38,55] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z258,(zb 17 3 (by decide)),Z258,Z258⟩,⟨Z1148,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1755,(zp false [6,33] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.2.1.2.2.1,(zp false [18,20,29] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z372,(zb 41 0 (by decide)),Z372,Z372⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R Z1969 u54 54),(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R u118 (R u86 Z2779 86) 118),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R u118 (R u86 Z2779 86) 118),(R u118 (R u86 Z2779 86) 118)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [19,55] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1412,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1412,Z1412⟩,⟨Z2175,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2175,Z2175⟩,(zu 57 1 [56,59,61] (by decide))⟩⟩,⟨⟨⟨Z139,(R u64 (zu 63 0 [62,61,55] (by decide)) 64),Z139,Z139⟩,⟨Z989,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z989,Z989⟩,⟨Z1605,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1605,Z1605⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z310,(zb 23 0 (by decide)),Z310,Z310⟩,⟨Z1166,(R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u112 112),Z1166,Z1166⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2651,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2651,Z2651⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 10 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1322,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1322,Z1322⟩,⟨Z2017,(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),Z2017,Z2017⟩,⟨Z2822,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z2822,Z2822⟩⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1429,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1429,Z1429⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 59 0 [57,51,27] (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u16 Z788 16),(zp true [7,19,55] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1520,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1520,Z1520⟩,⟨bk43.2.1.2.1.1,(zp false [5,29,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z185,(zb 3 4 (by decide)),Z185,Z185⟩,⟨Z1009,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1009,Z1009⟩,⟨(R u16 Z1633 16),(zp false [3,29] [46] 0 1 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.2.1,(zp false [17,18,30] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z343,(zb 28 2 (by decide)),Z343,Z343⟩,⟨Z1206,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1206,Z1206⟩,⟨Z1876,(zp false [18,33] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨Z2678,(zp false [20,29,33] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨(R Z507 u78 78),(m.conC 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(zp true [22,31,59] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2055,(zp false [3,5,6] [] 0 0 (by decide)),Z2055,Z2055⟩,(R u64 (zu 55 0 [51,63,39] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,bk45.2.2.1.2.2.1,bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u86 Z922 86),(zp true [7,31,59] [] 0 0 (by decide)),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u86 Z1563 86),(zp true [31,59,61] [] 0 0 (by decide)),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u45 Z2312 45),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 13 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1064 u22 22),(R (zp true [13,22,61] [] 0 0 (by decide)) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(zp false [5,30] [46] 0 1 (by decide)),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z359,(zb 35 3 (by decide)),Z359,Z359⟩,⟨Z1255,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1255,Z1255⟩,⟨bk109.1.1.2.1.1,(R (zp false [23,24] [46] 0 0 (by decide)) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u118 Z2763 118),(R (R (zp false [23,27,57] [] 0 0 (by decide)) u88 88) u92 92),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,25] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1383,(zp true [22,59,61] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R Z2096 u112 112),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(m.sepC 57 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.sepC 62 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z969,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z969,Z969⟩,⟨Z1586,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1586,Z1586⟩,⟨Z2329,(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),Z2329,Z2329⟩⟩,⟨⟨(R Z270 u22 22),(zb 18 1 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1152,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),Z1152,Z1152⟩,⟨Z1780,(zp false [9,17] [40] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u88 88) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z386,(zb 41 4 (by decide)),Z386,Z386⟩,⟨Z1309,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1309,Z1309⟩,⟨(R u118 Z1981 118),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨Z2795,(zp false [24,29,30] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1417,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1417,Z1417⟩,⟨Z2197,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),Z2197,Z2197⟩,(zu 57 1 [56,61,25] (by decide))⟩⟩,⟨⟨⟨Z160,(R u64 (zu 63 0 [62,55,31] (by decide)) 64),Z160,Z160⟩,⟨Z993,(zp true [11,26,41] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1615,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),Z1615,Z1615⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z319,(zb 24 2 (by decide)),Z319,Z319⟩,⟨Z1174,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1174,Z1174⟩,⟨Z1849,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1849,Z1849⟩,⟨Z2660,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z2660,Z2660⟩⟩,⟨⟨Z459,(zb 51 2 (by decide)),Z459,Z459⟩,⟨Z1326,(R (zp true [22,25,28] [] 0 0 (by decide)) u93 93),Z1326,Z1326⟩,⟨Z2022,(zp false [29,30] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2830,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨Z724,(R (R (zp true [47,59] [16] 0 0 (by decide)) u48 48) u112 112),Z724,Z724⟩,⟨Z1434,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1434,Z1434⟩,⟨bk107.1.2.2.2.2.2,(zp false [5,9,18] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 59 1 [57,51,43] (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1526,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1526,Z1526⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z189,(zb 5 3 (by decide)),Z189,Z189⟩,⟨Z1019,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1019,Z1019⟩,⟨(R u16 Z1637 16),(zp false [3,54] [46] 0 1 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z347,(zb 29 2 (by decide)),Z347,Z347⟩,⟨Z1210,(zp true [14,31,38] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z1882,(zp false [18,57] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨bk49.2.2.1.2.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R Z511 u78 78),(zb 61 2 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1359 u92 92),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2062,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Z2062,Z2062⟩,(R (zl 55 0 [54,53,51,39,23] (by decide)) u54 54)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,bk109.2.2.2.2.2.2,bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z936,(zp true [7,35,55] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1574,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1574,Z1574⟩,⟨bk109.2.1.1.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 14 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u118 (R u86 Z1128 86) 118),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R u118 (R u86 Z1128 86) 118),(R u118 (R u86 Z1128 86) 118)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.2.2,(zp false [17,29,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z364 16),(zb 37 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1278,(zp true [14,55,59] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z1943,(R (R (zp false [23,27] [46] 0 1 (by decide)) u88 88) u92 92),Z1943,Z1943⟩,⟨(R u118 Z2771 118),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z559,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u48 48) u78 78) u112 112),Z559,Z559⟩,⟨Z1398,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1398,Z1398⟩,⟨(R Z2101 u112 112),(zp false [3,20,29] [] 0 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(zu 57 0 [59,61,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zu 62 1 [60,54,30] (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z980,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z980,Z980⟩,⟨Z1590,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1590,Z1590⟩,⟨bk45.2.1.2.1.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨(R u86 Z283 86),(zb 19 0 (by decide)),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1156,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1156,Z1156⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2626,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 42 3 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1314,(zp true [19,31,61] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u118 Z1988 118),(zp false [24,39] [40] 1 0 (by decide)),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2809,(zp false [24,30,57] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1421,(R (R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1421,Z1421⟩,⟨Z2203,(zp false [3,29,39] [] 0 0 (by decide)),Z2203,Z2203⟩,(zu 57 1 [59,49,41] (by decide))⟩⟩,⟨⟨⟨Z166,(R u64 (zu 63 0 [59,55,31] (by decide)) 64),Z166,Z166⟩,⟨Z997,(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z997,Z997⟩,⟨(R Z1619 u93 93),(zp true [55,59,61] [] 0 0 (by decide)),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,30,39] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z328,(zb 25 4 (by decide)),Z328,Z328⟩,⟨Z1188,(zp true [14,22,59] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1856,(zp false [17,33] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨Z2665,(zp false [18,29,51] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z474,(m.conC 3 (by decide)),Z474,Z474⟩,⟨Z1330,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1330,Z1330⟩,⟨Z2032,(zp false [29,51] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2834,(zp false [29,30,39] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨Z767,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z767,Z767⟩,⟨Z1468,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1468,Z1468⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z883,(zp true [7,25,31] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1535,(zp true [31,41,59] [] 0 0 (by decide)),Z1535,Z1535⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [6,23,24] [] 0 0 (by decide)) u88 88),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z193,(zb 8 1 (by decide)),Z193,Z193⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u16 Z1642 16),(zp false [5,17] [46] 0 1 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk49.1.2.1.2.1,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z351,(m.conC 5 (by decide)),Z351,Z351⟩,⟨Z1220,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1220,Z1220⟩,⟨Z1886,(zp false [20,30] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zb 62 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1363,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1363,Z1363⟩,⟨Z2078,(zp false [3,17,18] [] 0 0 (by decide)),Z2078,Z2078⟩,(R u118 (zu 55 1 [53,51,39] (by decide)) 118)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R u64 (zu 61 0 [63,57,29] (by decide)) 64),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z954,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z954,Z954⟩,⟨Z1578,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1578,Z1578⟩,⟨bk109.2.1.1.1.2,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z244,(zb 14 4 (by decide)),Z244,Z244⟩,⟨(R u118 (R u86 Z1139 86) 118),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u118 (R u86 Z1139 86) 118),(R u118 (R u86 Z1139 86) 118)⟩,⟨Z1742,(zp false [6,20] [46] 0 1 (by decide)),Z1742,Z1742⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z368 16),(zb 38 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1290,(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),Z1290,Z1290⟩,⟨(R Z1964 u54 54),(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 (R u86 Z2775 86) 118),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),(R u118 (R u86 Z2775 86) 118),(R u118 (R u86 Z2775 86) 118)⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1408 u92 92),(zp true [25,31,55] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,23,24] [] 0 0 (by decide)) u88 88),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 0 [49,41,25] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z984 u81 81),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1594,(zp true [38,59,61] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 20 1 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1160,Z1160⟩,⟨bk107.1.1.2.1.2.2,(zp false [9,33] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2646,(zp false [18,24,29] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 44 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1318,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1318,Z1318⟩,⟨Z1999,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1999,Z1999⟩,⟨Z2818,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z673 16),(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1425,(zp true [26,31,59] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk43.2.1.1.1.1,(zp false [3,30,54] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zu 57 1 [61,49,25] (by decide))⟩⟩,⟨⟨⟨Z175,(zb 0 2 (by decide)),Z175,Z175⟩,⟨Z1001,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1001,Z1001⟩,⟨Z1623,(zp false [3,9] [46] 0 1 (by decide)),Z1623,Z1623⟩,⟨bk49.1.1.2.1.1,(zp false [9,33,57] [] 0 0 (by decide)),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z332,(zb 26 2 (by decide)),Z332,Z332⟩,⟨Z1192,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1192,Z1192⟩,⟨Z1862,(zp false [17,54] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2669,(R (R (zp false [20,23,27] [] 0 0 (by decide)) u88 88) u92 92),Z2669,Z2669⟩⟩,⟨⟨Z483,(zb 57 2 (by decide)),Z483,Z483⟩,⟨Z1339,(R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1339,Z1339⟩,⟨Z2044,(zp false [30,39] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2838,(zp false [29,33,54] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1477,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1477,Z1477⟩,⟨bk107.2.1.1.1.2.1,(zp false [5,24,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk107.2.2.2.1.1⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
