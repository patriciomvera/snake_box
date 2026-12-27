import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s35835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17248887001) (lf 8707655917696434176020) (lf 57349)) (node (lf 22542605918217) (lf 1144021520621748288) (lf 8781713122063677227050) (lf 22542605918217)) (node (lf 69823216672799) (lf 105565330604086) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101272217) (lf 101164197019656) (lf 15101272217) (lf 15101272217))) (node (node (lf 84122371432583) (lf 3375377) (lf 103365904662576) (lf 84122371432583)) (node (lf 59927477723179) (lf 864770297587679248) (lf 1153035865762168882) (lf 59927477723179)) (node (lf 13893181639) (lf 123159530176596) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 1153035862943596552) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398543) (lf 3457357) (lf 8560036937906308562980) (lf 44533509398543)) (node (lf 35737416572945) (lf 9371846792941266337816) (lf 35737416572945) (lf 35737416572945)) (node (lf 1062970472298815690) (lf 950367283447365652) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 7449976939) (lf 828755793682972684) (lf 7449976939) (lf 7449976939))) (node (node (lf 119307280490633) (lf 10939924496) (lf 1153051257985663012) (lf 119307280490633)) (node (lf 105015777091751) (lf 7600923341861002149928) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353681) (lf 950360688390766642) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312604388730732592) (lf 101164599672846) (lf 13577312604388730732592) (lf 13577312604388730732592)))) (node (node (node (lf 1597579) (lf 2056427) (lf 1153025968144105492) (lf 1597579)) (node (lf 57727649128457) (lf 13825761358) (lf 9002839867066505691184) (lf 57727649128457)) (node (lf 35738356260913) (lf 109964048269376) (lf 35738356260913) (lf 35738356260913)) (node (lf 2056413) (lf 8560027915313891016712) (lf 2056413) (lf 2056413))) (node (node (lf 7379454313395251101828) (lf 3227941) (lf 134152364916786) (lf 7379454313395251101828)) (node (lf 130303739125925) (lf 9371846788543219826704) (lf 8781505964177399201848) (lf 130303739125925)) (node (lf 128106595147973) (lf 950356287525617672) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 792714901499052044) (lf 7852564549) (lf 7852564549))) (node (node (lf 936845489248256136) (lf 3375457) (lf 6567833613938326896676) (lf 936845489248256136)) (node (lf 132504104607889) (lf 94568603549726) (lf 132504104607889) (lf 132504104607889)) (node (lf 113813078204559) (lf 14161576004) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016382146554406048989228) (lf 1044931877552914444) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1302559) (lf 107212987285534) (lf 7674674288259443916838) (lf 1302559)) (node (lf 1515577) (lf 113260972589096) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 1099000916973879352) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419314385) (lf 7010555459613533536270) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 11074084997) (lf 17249067249) (lf 104464611000356) (lf 11074084997)) (node (lf 128105521160357) (lf 16107724912) (lf 8560226095687728234544) (lf 128105521160357)) (node (lf 141300197728433) (lf 8855446067257749012544) (lf 141300197728433) (lf 141300197728433)) (node (lf 1810645) (lf 7231889363602151653384) (lf 1810645) (lf 1810645))) (node (node (lf 9887797105876965343236) (lf 3457327) (lf 17181409340) (lf 9887797105876965343236)) (node (lf 61026184060967) (lf 7379409281792660979736) (lf 1153035866433257532) (lf 61026184060967)) (node (lf 8560262142083443769480) (lf 116009617113100) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 12616957964) (lf 16040927463) (lf 16040927463))) (node (node (lf 14295408787) (lf 3178861) (lf 1153019372147982372) (lf 14295408787)) (node (lf 4094107699) (lf 105563719991326) (lf 4094107699) (lf 4094107699)) (node (lf 62128917192783) (lf 1004400584444756004) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856700463) (lf 1044936275599491084) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1368227) (lf 1144021519011135528) (lf 1153052357631524902) (lf 1368227)) (node (lf 12953526441) (lf 8855364991469339918380) (lf 12953526441) (lf 12953526441)) (node (lf 974919) (lf 1099008065611399276) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 93468420816916) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355835527) (lf 3293443) (lf 130853024677926) (lf 13355835527)) (node (lf 10994736874783114616866) (lf 756683905322778640) (lf 9002839868166017318962) (lf 10994736874783114616866)) (node (lf 97926681079912863791333380) (lf 131954818023496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345474257) (lf 8560090965708674318344) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 113809185431687) (lf 3408193) (lf 17181573200) (lf 113809185431687)) (node (lf 26941189365801) (lf 1143997876691910680) (lf 1153052359644790852) (lf 26941189365801)) (node (lf 59928551661581) (lf 129756532932620) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960214593576) (lf 882795691481792524) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10671546503) (lf 3359103) (lf 8707718976887310499876) (lf 10671546503)) (node (lf 4093943829) (lf 9371954882630858309662) (lf 4093943829) (lf 4093943829)) (node (lf 114912858316945) (lf 1062965521677123622) (lf 114912858316945) (lf 114912858316945)) (node (lf 1144046262788374734) (lf 1044949469739221004) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 30239724216359) (lf 139651063988270) (lf 7231952432688632627242) (lf 30239724216359)) (node (lf 137451705614506) (lf 12885426222) (lf 137451705614506) (lf 137451705614506)) (node (lf 1630359) (lf 1062924286097981448) (lf 1630359) (lf 1630359)) (node (lf 16577880247) (lf 8707601874500905631764) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153056760913527000) (lf 6936777493816350752788) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 954873085252239432) (lf 6789203556619568693296) (lf 57727649128487)) (node (lf 12953575583) (lf 112162400469046) (lf 12953575583) (lf 12953575583)) (node (lf 761931) (lf 114358336749576) (lf 761931) (lf 761931))) (node (node (lf 110512261111943) (lf 3358995) (lf 127555160834096) (lf 110512261111943)) (node (lf 59926672416805) (lf 100065222246416) (lf 9003074055346641010738) (lf 59926672416805)) (node (lf 13893165191) (lf 139653010145376) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 8781713103371979554824) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398537) (lf 3440975) (lf 1153012775078117412) (lf 44533509398537)) (node (lf 91882494649641645491191848) (lf 9371864807339775852568) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 61028331806735) (lf 1062965520469164052) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 936842186350477324) (lf 16846266603) (lf 16846266603))) (node (node (lf 972878684850667668) (lf 107212584632344) (lf 6789167522324991524902) (lf 972878684850667668)) (node (lf 135802102669479) (lf 105564391079976) (lf 135802102669479) (lf 135802102669479)) (node (lf 8855446076609906966672) (lf 1004417078058942514) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192107185) (lf 114358739402766) (lf 132507192107185) (lf 132507192107185)))) (node (node (node (lf 1089541) (lf 14093884496544365527102) (lf 8707908119275567382548) (lf 1089541)) (node (lf 101716168335525) (lf 14228414548) (lf 8560136023695180660784) (lf 101716168335525)) (node (lf 11806208975238779568176) (lf 8855355995265201438784) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1728715) (lf 6272640657369000624136) (lf 1728715) (lf 1728715))) (node (node (lf 1138699) (lf 3211559) (lf 107764488110136) (lf 1138699)) (node (lf 130304812884133) (lf 112159850332176) (lf 1153029269094957112) (lf 130304812884133)) (node (lf 128106595147913) (lf 950360685572194312) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 882786895388639244) (lf 15638241477) (lf 15638241477))) (node (node (lf 10134659219) (lf 3490145) (lf 7674638258362913259556) (lf 10134659219)) (node (lf 1080969475564863632) (lf 900806791724908574) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 8191291231262545068174) (lf 15839420524) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 140749299908620) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10551960982613777367054) (lf 900827138461597726) (lf 1153022670817132582) (lf 10551960982613777367054)) (node (lf 35737953558569) (lf 123156577386536) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704738771141) (lf 140751649882174) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445818464107210014928) (lf 8707664921597154050062) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 13221798021) (lf 141304358772929) (lf 129753378816036) (lf 13221798021)) (node (lf 128104984289417) (lf 684626311284719632) (lf 1153035865627951152) (lf 128104984289417)) (node (lf 1153027620231151800) (lf 7600977402648716738632) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1040479) (lf 1153014972222357512) (lf 1040479) (lf 1040479))) (node (node (lf 9887797121270329483268) (lf 3277107) (lf 130854635290686) (lf 9887797121270329483268)) (node (lf 34637770743847) (lf 6715371531134182948888) (lf 9003074060844199149628) (lf 34637770743847)) (node (lf 13893214411) (lf 116010422517772) (lf 13893214411) (lf 13893214411)) (node (lf 16577847527) (lf 15570108428) (lf 16577847527) (lf 16577847527))) (node (node (lf 14295408773) (lf 3342701) (lf 8560118002699601379364) (lf 14295408773)) (node (lf 4094058533) (lf 7822320294045380313118) (lf 4094058533) (lf 4094058533)) (node (lf 62127843418185) (lf 1004406082002976804) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291503) (lf 882808885621522444) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3020234789) (lf 11544059948) (lf 7231916403891613597738) (lf 3020234789)) (node (lf 12819341491) (lf 131952938975276) (lf 12819341491) (lf 12819341491)) (node (lf 1777875) (lf 140753864745076) (lf 1777875) (lf 1777875)) (node (lf 16443662549) (lf 103364025614356) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 1122313) (lf 3178761) (lf 97867943788586) (lf 1122313)) (node (lf 11611234443) (lf 7527028265980833103888) (lf 8781496953679609561138) (lf 11611234443)) (node (lf 125907840344261) (lf 113263388508236) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942032) (lf 6936804508817045258248) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 711647915559436422) (lf 3522881) (lf 17181769832) (lf 711647915559436422)) (node (lf 35737416622121) (lf 8264961083723387158552) (lf 8781713142954398154832) (lf 35737416622121)) (node (lf 100344827939109294114947084) (lf 14966439950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 1071946878649925644) (lf 15638257865) (lf 15638257865))) (node (node (lf 1253401) (lf 3473791) (lf 1153029267752779812) (lf 1253401)) (node (lf 11363716799950966112292) (lf 94569274638376) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 132506252353743) (lf 950360688256548912) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 140753058463756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88859811120682653817520134) (lf 1008913531129298998) (lf 9002839863767970807850) (lf 88859811120682653817520134)) (node (lf 1581245) (lf 1144024264971190318) (lf 1581245) (lf 1581245)) (node (lf 6510288981) (lf 6493893499862860808200) (lf 6510288981) (lf 6510288981)) (node (lf 17249001717) (lf 6494019607249497178132) (lf 17249001717) (lf 17249001717))))) (node (node (node (node (lf 1335429) (lf 1153056760108089528) (lf 6936804515414115024916) (lf 1335429)) (node (lf 31339370061861) (lf 13423370312) (lf 8707664940288851722288) (lf 31339370061861)) (node (lf 140200686117023) (lf 123157516910646) (lf 140200686117023) (lf 140200686117023)) (node (lf 1007699) (lf 134149546344456) (lf 1007699) (lf 1007699))) (node (node (lf 110511187370117) (lf 3490073) (lf 17181311024) (lf 110511187370117)) (node (lf 33538124849165) (lf 8855301925681393827856) (lf 7231970454783723536440) (lf 33538124849165)) (node (lf 44535120437257) (lf 1004380791356112904) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 1153055654153191432) (lf 1876069) (lf 1876069))) (node (node (lf 97316511015049) (lf 3375445) (lf 6936741473815424745508) (lf 97316511015049)) (node (lf 97318390276241) (lf 131951596797976) (lf 97318390276241) (lf 97318390276241)) (node (lf 100948774286038799349235726) (lf 14161330214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1098971775351734284) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080595987) (lf 918841536568459288) (lf 8560081975002093977638) (lf 2080595987)) (node (lf 105015642742935) (lf 8265042157312772997160) (lf 105015642742935) (lf 105015642742935)) (node (lf 942163) (lf 1099000916571226162) (lf 942163) (lf 942163)) (node (lf 141303419363505) (lf 134149948997646) (lf 141303419363505) (lf 141303419363505)))) (node (node (node (lf 4630585349) (lf 141304358953151) (lf 1153051256911921172) (lf 4630585349)) (node (lf 97318121824393) (lf 15033172003) (lf 8707718983484380266544) (lf 97318121824393)) (node (lf 1441187618913452080) (lf 8265069192104676802624) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1810525) (lf 6936723444023752441864) (lf 1810525) (lf 1810525))) (node (node (lf 11476787339) (lf 3424553) (lf 134152767569976) (lf 11476787339)) (node (lf 1062952877965025450) (lf 116557896908816) (lf 8707908139066776682552) (lf 1062952877965025450)) (node (lf 128107668906181) (lf 1098994316682887176) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1098959680723648524) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3195235) (lf 1153018272636338212) (lf 1220629)) (node (lf 3691405331) (lf 1144001175226794014) (lf 3691405331) (lf 3691405331)) (node (lf 1712209) (lf 16376389748) (lf 1712209) (lf 1712209)) (node (lf 1080994218402152620) (lf 1044932977064558604) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 122058542669974) (lf 13087522846) (lf 8560226090190170095654) (lf 122058542669974)) (node (lf 4362543129) (lf 139649252048936) (lf 4362543129) (lf 4362543129)) (node (lf 9003002018649834406084) (lf 140751649931332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9445818464106941382832) (lf 8707745986390446866446) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 2617319431) (lf 141303419248833) (lf 93469628776486) (lf 2617319431)) (node (lf 8560081976655523119240) (lf 9371630615761105649680) (lf 8781713125362212110384) (lf 8560081976655523119240)) (node (lf 565315) (lf 112163608428616) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 7231916385199915925512) (lf 2089183) (lf 2089183))) (node (node (lf 43433863553039) (lf 3424567) (lf 127556503011396) (lf 43433863553039)) (node (lf 61027123585067) (lf 7822176175558769311768) (lf 1153052359242137662) (lf 61027123585067)) (node (lf 13893197963) (lf 122608163454988) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266164902) (lf 2097164) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3691192343) (lf 3457393) (lf 1153022670682914852) (lf 3691192343)) (node (lf 7852154917) (lf 9371846796239801221150) (lf 7852154917) (lf 7852154917)) (node (lf 62127843418129) (lf 1044957720103157796) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 1098981670956531724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95119098552453) (lf 107214597963822) (lf 9002803834970951778346) (lf 95119098552453)) (node (lf 16845873331) (lf 900819985864507438) (lf 16845873331) (lf 16845873331)) (node (lf 1777815) (lf 747672307484426248) (lf 1777815) (lf 1777815)) (node (lf 8523800691) (lf 134150351650836) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 22541666230281) (lf 3326217) (lf 114360618450986) (lf 22541666230281)) (node (lf 26941055131685) (lf 8855193839290336739344) (lf 1153025970157371442) (lf 26941055131685)) (node (lf 8412670172896167502018) (lf 131955086458956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 1153022668803866632) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927828394321764486) (lf 3227973) (lf 134156391448686) (lf 927828394321764486)) (node (lf 62126769446959) (lf 7600923333064909127704) (lf 8781713156148537688168) (lf 62126769446959)) (node (lf 130305886871749) (lf 140751649488910) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 792724797103849484) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10330573028832560988180) (lf 13086605347) (lf 9002947946860493013028) (lf 10330573028832560988180)) (node (lf 93694038668630720082395158) (lf 11274666024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 1004407182319927344) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 140753461166092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819747502366670982) (lf 900827140743299136) (lf 8707718980185845383210) (lf 819747502366670982)) (node (lf 35738356211759) (lf 14227767342) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288921) (lf 6493920521460625080328) (lf 6510288921) (lf 6510288921)) (node (lf 17249001657) (lf 8560054943508725055508) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1335431) (lf 17114816755) (lf 1153022669609173012) (lf 1335431)) (node (lf 57728185999397) (lf 1080976073842098252) (lf 7010591507102250238000) (lf 57728185999397)) (node (lf 140200551833759) (lf 7527172407557188288576) (lf 140200551833759) (lf 140200551833759)) (node (lf 1007643) (lf 6567779555349635563528) (lf 1007643) (lf 1007643))) (node (node (lf 110512261177481) (lf 3490079) (lf 107764085456946) (lf 110512261177481)) (node (lf 90673421238059478307651620) (lf 7822320286348798918672) (lf 9002857885863061717048) (lf 90673421238059478307651620)) (node (lf 99135164195684672269221896) (lf 14966390792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258149) (lf 9932275724) (lf 7047258149) (lf 7047258149))) (node (node (lf 96766755192968) (lf 3424599) (lf 8707628904894762926116) (lf 96766755192968)) (node (lf 132503030833297) (lf 7600815249972386922526) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405666967755) (lf 14161428530) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 846773490995822604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1802388) (lf 13087473688) (lf 6789203551122010554406) (lf 1802388)) (node (lf 9076653869361651925142) (lf 7822338313941447966760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990867) (lf 1004417078461595704) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 7010510423617259749390) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 2483200005) (lf 9445881521099733975230) (lf 96768029491236) (lf 2483200005)) (node (lf 101716705222821) (lf 1144037463741677664) (lf 8560172052492199690288) (lf 101716705222821)) (node (lf 141300197744825) (lf 8265096213702441074752) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305045) (lf 1153012773199069192) (lf 15101305045) (lf 15101305045))) (node (node (lf 42332338626571) (lf 3260715) (lf 114361826410556) (lf 42332338626571)) (node (lf 34637904994347) (lf 131951059927056) (lf 1153055657374416952) (lf 34637904994347)) (node (lf 8560262142083443769540) (lf 1728524) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 11408850956) (lf 1892455) (lf 1892455))) (node (node (lf 1677893637) (lf 3178857) (lf 8560090981101837107236) (lf 1677893637)) (node (lf 12282388627) (lf 7379562407478526738462) (lf 12282388627) (lf 12282388627)) (node (lf 44535523155985) (lf 1004393987374891044) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080994217999302828) (lf 846777889042399244) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 319523) (lf 918841537642201128) (lf 8781695105466144456742) (lf 319523)) (node (lf 12953526455) (lf 105564659515436) (lf 12953526455) (lf 12953526455)) (node (lf 729159) (lf 1062977069569114216) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 9003074035555431710734) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 11208302727) (lf 3227907) (lf 107763280150566) (lf 11208302727)) (node (lf 1400875) (lf 7379409277394614468624) (lf 6936804531906789441586) (lf 1400875)) (node (lf 1663171) (lf 113263120072776) (lf 1663171) (lf 1663171)) (node (lf 12986944728738600517712) (lf 9002803816279254106120) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81605370723237347941498886) (lf 3244351) (lf 127557308317776) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169894) (lf 864774695634190360) (lf 1153049061109858372) (lf 91277957943850287122169894)) (node (lf 59928551710789) (lf 122608700391436) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040680) (lf 801730896981164044) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10268893319) (lf 3449251) (lf 8707709969688055742500) (lf 10268893319)) (node (lf 7852236857) (lf 8855364983772758523934) (lf 7852236857) (lf 7852236857)) (node (lf 62128917192721) (lf 1099000915631702052) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 936856480001851404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 8412490009117514285188) (lf 123158389325870) (lf 8560090984400371990570) (lf 8412490009117514285188)) (node (lf 104466222563498) (lf 918839882200645678) (lf 104466222563498) (lf 104466222563498)) (node (lf 1827015) (lf 828737101985054728) (lf 1827015) (lf 1827015)) (node (lf 2023667) (lf 6567779561946705330196) (lf 2023667) (lf 2023667)))) (node (node (node (lf 79791760605864921497911300) (lf 3293453) (lf 134151828045866) (lf 79791760605864921497911300)) (node (lf 33538124898341) (lf 8855211853688846254096) (lf 9002893911361545863218) (lf 33538124898341)) (node (lf 8412670172895966150788) (lf 123159127523406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 7674728314962298044424) (lf 1876163) (lf 1876163))) (node (node (lf 26939175854093) (lf 3375433) (lf 6567788577942053109796) (lf 26939175854093)) (node (lf 62125695672361) (lf 9371810764144247308312) (lf 9003083094431732973676) (lf 62125695672361)) (node (lf 130306960629957) (lf 950349691261059092) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175145129) (lf 1062940778772611084) (lf 16175145129) (lf 16175145129))) (node (node (lf 84122774184073) (lf 918841536031588368) (lf 9003056033251550101540) (lf 84122774184073)) (node (lf 105015777091763) (lf 100066832859176) (lf 105015777091763) (lf 105015777091763)) (node (lf 132505178579089) (lf 1071972721602969648) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722499121) (lf 90169483231246) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1035927981061849222) (lf 1008913531800387648) (lf 1153029268155433002) (lf 1035927981061849222)) (node (lf 69823350956079) (lf 1144046255204073518) (lf 69823350956079) (lf 69823350956079)) (node (lf 1777877) (lf 91268592222216) (lf 1777877) (lf 1777877)) (node (lf 17248985273) (lf 6567833605142233874452) (lf 17248985273) (lf 17248985273)))))) (node (node (node (node (node (lf 90117) (lf 17248886969) (lf 9002803822876323872788) (lf 90117)) (node (lf 57727112241189) (lf 918844286085726280) (lf 9003074050948594499626) (lf 57727112241189)) (node (lf 69823216607263) (lf 9371810780636921724982) (lf 69823216607263) (lf 69823216607263)) (node (lf 1777865) (lf 103363220307976) (lf 1777865) (lf 1777865))) (node (node (lf 92918464454791) (lf 3457297) (lf 104465416306736) (lf 92918464454791)) (node (lf 59926403964941) (lf 1080943082922688528) (lf 8707908135768241799218) (lf 59926403964941)) (node (lf 15503794375) (lf 131955623329876) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 8707908112678497615880) (lf 1892515) (lf 1892515))) (node (node (lf 26939175837705) (lf 3490125) (lf 8707610890496253411364) (lf 26939175837705)) (node (lf 62126769446953) (lf 7600977376260437671960) (lf 62126769446953) (lf 62126769446953)) (node (lf 1062970472097464516) (lf 1004410478975811604) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7315742763) (lf 846770192460890124) (lf 7315742763) (lf 7315742763))) (node (node (lf 119309428007061) (lf 13087408144) (lf 1153052357497307172) (lf 119309428007061)) (node (lf 105015777091735) (lf 7822284270745919422504) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609906966728) (lf 1004403883919212594) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192107241) (lf 103363622961166) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1335443) (lf 2089087) (lf 8707745989688981749780) (lf 1335443)) (node (lf 57728185999369) (lf 13826023502) (lf 1153022671488221232) (lf 57728185999369)) (node (lf 35738356228145) (lf 9371846814931498893376) (lf 35738356228145) (lf 35738356228145)) (node (lf 1827027) (lf 8707601867903835865096) (lf 1827027) (lf 1827027))) (node (node (lf 7379454317793297612932) (lf 3309861) (lf 17181327410) (lf 7379454317793297612932)) (node (lf 103915728511141) (lf 7600977371862391160848) (lf 1153025970560024632) (lf 103915728511141)) (node (lf 110514274869385) (lf 1004399483054063624) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 801722100888010764) (lf 6778560549) (lf 6778560549))) (node (node (lf 114361021636744) (lf 3408225) (lf 6789194542823244169252) (lf 114361021636744)) (node (lf 864788446778294416) (lf 9371720695450234617886) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 131405532717199) (lf 14161674320) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429720636300764741676) (lf 1062946276330831884) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10551960965571011592206) (lf 819744752982736926) (lf 8560118003799113007142) (lf 10551960965571011592206)) (node (lf 4362543159) (lf 8855392010868080934952) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632900) (lf 1099000917242314812) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314353) (lf 8707655914397899292686) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 13221568645) (lf 17249067233) (lf 107763145932836) (lf 13221568645)) (node (lf 128104447385737) (lf 1144046259834699888) (lf 8707800048277673082928) (lf 128104447385737)) (node (lf 141300197695665) (lf 123158187999296) (lf 141300197695665) (lf 141300197695665)) (node (lf 1810637) (lf 7674611221371986198536) (lf 1810637) (lf 1810637))) (node (node (lf 81000834017446539126980612) (lf 3522863) (lf 107764890763326) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 7526983234382605828120) (lf 8707908141265799938108) (lf 34637904994319)) (node (lf 8560262142083443753096) (lf 122606686879756) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 12751192076) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268876933) (lf 3195245) (lf 6936804524210208047140) (lf 10268876933)) (node (lf 3825623077) (lf 9371810767442782191646) (lf 3825623077) (lf 3825623077)) (node (lf 53331750412305) (lf 950360687451242532) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 1062950674377408524) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1400995) (lf 927848737165393964) (lf 6567833617236861780010) (lf 1400995)) (node (lf 12953526425) (lf 113261241024556) (lf 12953526425) (lf 12953526425)) (node (lf 581655) (lf 140753327775852) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 96766955749396) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11208417415) (lf 3326211) (lf 134151559610406) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 6715371526736136437776) (lf 1153022671622438962) (lf 90068884478223274941366282)) (node (lf 97926681115941660810297348) (lf 139651399532616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397716005191888) (lf 8707664918298619166728) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 113810124972175) (lf 3440961) (lf 129757942218856) (lf 113810124972175)) (node (lf 35737416622125) (lf 7084369463003828371480) (lf 8707908152260916215888) (lf 35737416622125)) (node (lf 100344827939109294114947140) (lf 134154579509260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175145191) (lf 936838887815544844) (lf 16175145191) (lf 16175145191))) (node (node (lf 12282224791) (lf 3383707) (lf 1153025969217847332) (lf 12282224791)) (node (lf 7852236837) (lf 131951999451166) (lf 7852236837) (lf 7852236837)) (node (lf 123709085573321) (lf 140751649685542) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788341966) (lf 1062963868517138444) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88858040197222780681601030) (lf 878307492667850806) (lf 7674674290458467172394) (lf 88858040197222780681601030)) (node (lf 1548349) (lf 1144019866924613678) (lf 1548349) (lf 1548349)) (node (lf 2023575) (lf 1071931485486940168) (lf 2023575) (lf 2023575)) (node (lf 17114783975) (lf 9002749779680795328532) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1106053) (lf 1153056760913526968) (lf 8707664924895688933396) (lf 1106053)) (node (lf 31338833174537) (lf 1008916280780783688) (lf 6936777509209513541680) (lf 31338833174537)) (node (lf 17114341567) (lf 113261912113206) (lf 17114341567) (lf 17114341567)) (node (lf 1007709) (lf 127552476479496) (lf 1007709) (lf 1007709))) (node (node (lf 84122371432581) (lf 3375385) (lf 129754184122416) (lf 84122371432581)) (node (lf 33538393350157) (lf 9371765723749927010320) (lf 1153051258925187122) (lf 33538393350157)) (node (lf 8486430125394151096454) (lf 139654083887216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 9003074032256896827400) (lf 1990851) (lf 1990851))) (node (node (lf 10035389090457605750796) (lf 3457359) (lf 6494019616045590200356) (lf 10035389090457605750796)) (node (lf 91882494582086001678942224) (lf 113259898847256) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 61028197556239) (lf 140752454844436) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726091) (lf 1044928579017981964) (lf 15906726091) (lf 15906726091))) (node (node (lf 7969822186296669536392) (lf 878301993096364056) (lf 7674611237864660615206) (lf 7969822186296669536392)) (node (lf 105015642841255) (lf 9371810772940340330536) (lf 105015642841255) (lf 105015642841255)) (node (lf 8855446076609906933904) (lf 1044951123972915250) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192074449) (lf 127552879132686) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 872488965) (lf 14093884494345342271550) (lf 1153049057888632852) (lf 872488965)) (node (lf 92919941079177) (lf 14228676692) (lf 8707709976285125509168) (lf 92919941079177)) (node (lf 1441187619047702584) (lf 112163071557696) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2056403) (lf 6494001586253917896712) (lf 2056403) (lf 2056403))) (node (node (lf 1006739467) (lf 3227943) (lf 114361557975096) (lf 1006739467)) (node (lf 846773498580123812) (lf 8265069165716397735952) (lf 8560226100085774745656) (lf 846773498580123812)) (node (lf 119311039013061) (lf 1044951121154342920) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638241445) (lf 1044916484389896204) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013707411) (lf 3514795) (lf 8560081973902582349860) (lf 12013707411)) (node (lf 1080969475564830864) (lf 918821190502826014) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8781650092566125297806) (lf 15839518828) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 828760191729549324) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 86441664369572064459407374) (lf 918841536971112478) (lf 8560136018197622521894) (lf 86441664369572064459407374)) (node (lf 35737953558553) (lf 9371954888128416448552) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311307415701) (lf 140752455188542) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445818464107210014896) (lf 8707691943194918322190) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 882795696851320965) (lf 17248952545) (lf 130852890460196) (lf 882795696851320965)) (node (lf 128105521160329) (lf 7084234350616960499728) (lf 8707908134668730171440) (lf 128105521160329)) (node (lf 1153027620231151792) (lf 7822338331533634011208) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 778271) (lf 6567833598545164107784) (lf 778271) (lf 778271))) (node (node (lf 1171471) (lf 3391797) (lf 134153170223166) (lf 1171471)) (node (lf 25841409253391) (lf 7084306412609045069848) (lf 1153051259596275772) (lf 25841409253391)) (node (lf 15772262603) (lf 116010825220108) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 15838576652) (lf 16040911047) (lf 16040911047))) (node (node (lf 954846693886673028) (lf 3285391) (lf 8707691955289546227748) (lf 954846693886673028)) (node (lf 4094058517) (lf 8265042151815214858270) (lf 4094058517) (lf 4094058517)) (node (lf 44535388905489) (lf 950373881590972452) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438094895) (lf 936852081955274764) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3020201989) (lf 11543273516) (lf 7674638261661448142890) (lf 3020201989)) (node (lf 12819341483) (lf 9372026947921477763116) (lf 12819341483) (lf 12819341483)) (node (lf 1827033) (lf 666607512983797768) (lf 1827033) (lf 1827033)) (node (lf 16443547861) (lf 114359142055956) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13745036271623) (lf 3211529) (lf 101166478721066) (lf 13745036271623)) (node (lf 15772000427) (lf 7600815242275805528080) (lf 9002857882564526833714) (lf 15772000427)) (node (lf 117111478853765) (lf 116561923440716) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564909264) (lf 7674674271766769500168) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7600770206283894702214) (lf 3547567) (lf 130857722298476) (lf 7600770206283894702214)) (node (lf 26941189333009) (lf 100065759117336) (lf 1153051260938453072) (lf 26941189333009)) (node (lf 100344827939109294114897932) (lf 950349690858405902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257833) (lf 1098968476816801804) (lf 15638257833) (lf 15638257833))) (node (node (lf 31337759285257) (lf 3506559) (lf 8560226089090658467876) (lf 31337759285257)) (node (lf 1499191) (lf 819747494782418984) (lf 1499191) (lf 1499191)) (node (lf 123709085573265) (lf 950362887279837232) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946257) (lf 1071986461069115404) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 100616656707719) (lf 12215148598) (lf 1153022671085568042) (lf 100616656707719)) (node (lf 1548461) (lf 13690830894) (lf 1548461) (lf 1548461)) (node (lf 5973385289) (lf 6936615357632695353352) (lf 5973385289) (lf 5973385289)) (node (lf 16577896681) (lf 6567806583544469602324) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 1597573) (lf 1153055660596461752) (lf 7010591491709087449108) (lf 1597573)) (node (lf 26940786647049) (lf 1144024269602144328) (lf 9002812845468741419056) (lf 26940786647049)) (node (lf 12819292319) (lf 9371954895824997842998) (lf 12819292319) (lf 12819292319)) (node (lf 679963) (lf 17180983304) (lf 679963) (lf 679963))) (node (node (lf 110512261111941) (lf 3359007) (lf 101167015591986) (lf 110512261111941)) (node (lf 59927477723173) (lf 105562780467216) (lf 8560136028093227171896) (lf 59927477723173)) (node (lf 57729259970569) (lf 950340894362599432) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 9529573388) (lf 7315726437) (lf 7315726437))) (node (node (lf 114908697059465) (lf 3391829) (lf 7010528450110397169700) (lf 114908697059465)) (node (lf 132503030833321) (lf 139648178307096) (lf 132503030833321) (lf 132503030833321)) (node (lf 100949364644900102929465358) (lf 14161362986) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 140748897206284) (lf 16040943787) (lf 16040943787))) (node (node (lf 2080595979) (lf 1008913529116033048) (lf 8707655927592038826022) (lf 2080595979)) (node (lf 135802505322663) (lf 109962437656616) (lf 135802505322663) (lf 135802505322663)) (node (lf 679955) (lf 140751649783858) (lf 679955) (lf 679955)) (node (lf 132507191877809) (lf 17181032462) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1409392645) (lf 141304358887615) (lf 1153055654958497812) (lf 1409392645)) (node (lf 128104984289447) (lf 15033720928) (lf 8781505959779352690736) (lf 128104984289447)) (node (lf 106115691421873) (lf 8855365002464456196160) (lf 106115691421873) (lf 106115691421873)) (node (lf 6510321749) (lf 8560036922513145774088) (lf 6510321749) (lf 6510321749))) (node (node (lf 13624270987) (lf 3162411) (lf 17181376568) (lf 13624270987)) (node (lf 1062952877763674276) (lf 8855446040869469945872) (lf 1153049060304551992) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 140751649439752) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 140747420631052) (lf 16443547845) (lf 16443547845))) (node (node (lf 1677893651) (lf 3228003) (lf 6789203550022498926628) (lf 1677893651)) (node (lf 7717969971) (lf 7084369466302363254814) (lf 7717969971) (lf 7717969971)) (node (lf 44535523156041) (lf 2097363) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855504637150434525356) (lf 1062947375842476044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 122058542669966) (lf 1144021518340046878) (lf 8707800042780114944038) (lf 122058542669966)) (node (lf 3825541145) (lf 11543101484) (lf 3825541145) (lf 3825541145)) (node (lf 8117540287063797563540) (lf 140752455237700) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9445818463007429755056) (lf 8781587005880947834894) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 2617368583) (lf 1157564758318907584) (lf 96768163708966) (lf 2617368583)) (node (lf 8560118005452542083208) (lf 6198817656675055681552) (lf 9003074054247129382960) (lf 8560118005452542083208)) (node (lf 581699) (lf 9371864833728054919240) (lf 581699) (lf 581699)) (node (lf 1826975) (lf 7674638242969750470664) (lf 1826975) (lf 1826975))) (node (node (lf 43432789794827) (lf 3473719) (lf 129755526299716) (lf 43432789794827)) (node (lf 61026049810447) (lf 92369177608216) (lf 8707800059272789360708) (lf 61026049810447)) (node (lf 15772246155) (lf 116011227922444) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 747687700647411724) (lf 1908841) (lf 1908841))) (node (node (lf 3691241495) (lf 3482023) (lf 7231970443788607258660) (lf 3691241495)) (node (lf 7852154901) (lf 8265060166213724373022) (lf 7852154901) (lf 7852154901)) (node (lf 62128917192777) (lf 1062965521542905892) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 140750105313292) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 125905692598437) (lf 107215269134382) (lf 1153018273038991402) (lf 125905692598437)) (node (lf 16845873323) (lf 1008906378532012078) (lf 16845873323) (lf 16845873323)) (node (lf 1728711) (lf 765686706262343688) (lf 1728711) (lf 1728711)) (node (lf 7986896951) (lf 17181081620) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 40133852274697) (lf 3178765) (lf 127554758180906) (lf 40133852274697)) (node (lf 33538393350187) (lf 92368640737296) (lf 7674728338052042227762) (lf 33538393350187)) (node (lf 7822338331541218279556) (lf 139651667968076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 7231970428395444469768) (lf 1892581) (lf 1892581))) (node (node (lf 927828394254614662) (lf 3293509) (lf 17181818990) (lf 927828394254614662)) (node (lf 62125695688721) (lf 7822284261949826400280) (lf 9003074085033454960744) (lf 62125695688721)) (node (lf 121510062301381) (lf 140752454795278) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 828753594659684364) (lf 15638241481) (lf 15638241481))) (node (node (lf 84628054252196339615170568) (lf 107212047761424) (lf 1153035864822644772) (lf 84628054252196339615170568)) (node (lf 93696104730989123407855654) (lf 1144006672784932904) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912724066449) (lf 1044951123838697520) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856716849) (lf 140753863868428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1035927981128999074) (lf 918839888039215168) (lf 1153025969620500522) (lf 1035927981128999074)) (node (lf 35738356211743) (lf 15033172014) (lf 35738356211743) (lf 35738356211743)) (node (lf 5973286937) (lf 8707529810309797806088) (lf 5973286937) (lf 5973286937)) (node (lf 16577798329) (lf 8707628896098669903892) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1597575) (lf 17114816747) (lf 9002857866071852417044) (lf 1597575)) (node (lf 57727112224777) (lf 13691543628) (lf 7231952435987167510576) (lf 57727112224777)) (node (lf 1144019871287656606) (lf 7600959383852160712768) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1827037) (lf 6789140484234552836104) (lf 1827037) (lf 1827037))) (node (node (lf 110512261243017) (lf 3522847) (lf 114361155321906) (lf 110512261243017)) (node (lf 97318390292645) (lf 8265042144118633463824) (lf 1153024871048380472) (lf 97318390292645)) (node (lf 99135754527527676485877768) (lf 950349690455752712) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852630117) (lf 738671705165299724) (lf 7852630117) (lf 7852630117))) (node (node (lf 114358941237384) (lf 3473751) (lf 8781415881189735350308) (lf 114358941237384)) (node (lf 106114751733905) (lf 92369580261406) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858300559) (lf 14966734898) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 855780690384781324) (lf 1941613) (lf 1941613))) (node (node (lf 14765490324) (lf 1144021517937393688) (lf 8560090982201348735014) (lf 14765490324)) (node (lf 9076626847213796245654) (lf 8265060171711282511912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728659) (lf 1044951124375568440) (lf 1728659) (lf 1728659)) (node (lf 141303419347153) (lf 6789167509130851991566) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4630683653) (lf 9445881521099197104318) (lf 97867541135396) (lf 4630683653)) (node (lf 97318121808009) (lf 16107044899) (lf 8707746005082144538672) (lf 97318121808009)) (node (lf 141300197744817) (lf 8855392024062220468288) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305037) (lf 6494019600652427411464) (lf 15101305037) (lf 15101305037))) (node (node (lf 42332338626565) (lf 3309867) (lf 127555966140476) (lf 42332338626565)) (node (lf 61026184060971) (lf 9372026932528314974224) (lf 9002893916859104002108) (lf 61026184060971)) (node (lf 7969930299079227113608) (lf 1826828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 11811553292) (lf 7449944167) (lf 7449944167))) (node (node (lf 5704458261) (lf 3211625) (lf 8707664933691781955620) (lf 5704458261)) (node (lf 16308953267) (lf 7527136360068471586846) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 950356289404665892) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 855785088431357964) (lf 1957999) (lf 1957999))) (node (node (lf 352291) (lf 1008913530189774888) (lf 1153049059096592422) (lf 352291)) (node (lf 101717107875993) (lf 7527172396562072010796) (lf 101717107875993) (lf 101717107875993)) (node (lf 974937) (lf 140753059340392) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 1153051256509267982) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 114360350015526) (lf 13355786375)) (node (lf 25841543503883) (lf 8264852992934283558928) (lf 7674674294856513683506) (lf 25841543503883)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348696) (lf 1153018270757289992) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 87420906365067) (lf 3277119) (lf 129756331606096) (lf 87420906365067)) (node (lf 91277957943850287122169870) (lf 900803493190025240) (lf 8781713136357328388164) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 116012436029452) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807456308923179341512744) (lf 828752495148040204) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 12282175639) (lf 3187075) (lf 8781496945983028166692) (lf 12282175639)) (node (lf 3825508373) (lf 113260301500446) (lf 3825508373) (lf 3825508373)) (node (lf 114912858317001) (lf 140751649669156) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762366017742) (lf 1044942872669356044) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1026913085091496068) (lf 131954482479150) (lf 8707664936990316838954) (lf 1026913085091496068)) (node (lf 137451705696434) (lf 927847081589604398) (lf 137451705696434) (lf 137451705696434)) (node (lf 2023647) (lf 846751500762972168) (lf 2023647) (lf 2023647)) (node (lf 2089207) (lf 6789140490831622602772) (lf 2089207) (lf 2089207)))) (node (node (node (lf 79791760605869319544422404) (lf 3326221) (lf 17181261866) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 94567664025616) (lf 1153029268692303922) (lf 24741897609229)) (node (lf 1630279) (lf 131955220676686) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 8707745983091911983112) (lf 1876131) (lf 1876131))) (node (node (lf 44531361898509) (lf 3424585) (lf 6789149506826970382372) (lf 44531361898509)) (node (lf 35737416605713) (lf 7527172385566955733016) (lf 1153052362329145452) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 950350790772703252) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789159081) (lf 140748628738060) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 101715094462613) (lf 1008913528579162128) (lf 1153049058962374692) (lf 101715094462613)) (node (lf 101717107957927) (lf 9371765736944066543656) (lf 101717107957927) (lf 101717107957927)) (node (lf 132506252353737) (lf 1071979318672736304) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 91268994875406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1384489) (lf 1080971125838446656) (lf 8560226092389193351210) (lf 1384489)) (node (lf 69823350956063) (lf 17046683694) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564368537) (lf 93467615510536) (lf 14564368537) (lf 14564368537)) (node (lf 16443580633) (lf 6789194534027151147028) (lf 16443580633) (lf 16443580633)))))) (node (node (node (node (node (lf 90119) (lf 17248755897) (lf 1153018271562596372) (lf 90119)) (node (lf 31339370061863) (lf 918844288233209928) (lf 1153051258388316202) (lf 31339370061863)) (node (lf 11732696719620923899950) (lf 7527172402059630149686) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 14564270233) (lf 104462731952136) (lf 14564270233) (lf 14564270233))) (node (node (lf 110510650499207) (lf 3490065) (lf 107763951239216) (lf 110510650499207)) (node (lf 33538393350181) (lf 9664053264) (lf 1153049059901898802) (lf 33538393350181)) (node (lf 13490512007) (lf 139652204838996) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 8781695088973470040072) (lf 1990891) (lf 1990891))) (node (node (lf 44531361882121) (lf 3539277) (lf 8781397866791225835556) (lf 44531361882121)) (node (lf 62125695639569) (lf 7822338305145354944536) (lf 62125695639569) (lf 62125695639569)) (node (lf 1062970472298815684) (lf 1044951121959649300) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7449960491) (lf 855777391849848844) (lf 7449960491) (lf 7449960491))) (node (node (lf 828746454143238280) (lf 1144021517400522768) (lf 1153055656032239652) (lf 828746454143238280)) (node (lf 135802505339063) (lf 8265006128515753967656) (lf 135802505339063) (lf 135802505339063)) (node (lf 8265082710607389065360) (lf 1004406082942500914) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419363565) (lf 104463134605326) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 1597587) (lf 14093884496544902529118) (lf 1153029266679037972) (lf 1597587)) (node (lf 89462576903014139050622984) (lf 1008922877850550356) (lf 7231970450385677025328) (lf 89462576903014139050622984)) (node (lf 35738222010417) (lf 7600977398250670227520) (lf 35738222010417) (lf 35738222010417)) (node (lf 1827019) (lf 8781388844198808289288) (lf 1827019) (lf 1827019))) (node (node (lf 7379454317793767399558) (lf 3326245) (lf 103366441533496) (lf 7379454317793767399558)) (node (lf 130304007577765) (lf 8265060158517142978576) (lf 8707746009480191049784) (lf 130304007577765)) (node (lf 128107132035271) (lf 950357387037261832) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906709733) (lf 828743699054886924) (lf 15906709733) (lf 15906709733))) (node (node (lf 3422724115) (lf 3440993) (lf 6936768495413189017636) (lf 3422724115)) (node (lf 1080969475564863656) (lf 819741997224280094) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 131405532684431) (lf 14966980688) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148748914294828) (lf 1071953475719790604) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 10551960982613777399830) (lf 878301993499017246) (lf 8707691956389057855526) (lf 10551960982613777399830)) (node (lf 3825655849) (lf 116559507521576) (lf 3825655849) (lf 3825655849)) (node (lf 102762089264516544363790356) (lf 140752455172156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506789224625) (lf 1153018271159943182) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 11074183301) (lf 17249067201) (lf 114360215797796) (lf 11074183301)) (node (lf 101716705222793) (lf 17046986878) (lf 8781587024572645507120) (lf 101716705222793)) (node (lf 869299194305118384) (lf 131954281152576) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 794719) (lf 8560054936911655288840) (lf 794719) (lf 794719))) (node (node (lf 9887797121270329483274) (lf 3178801) (lf 114361960628286) (lf 9887797121270329483274)) (node (lf 61027123601455) (lf 86871619387416) (lf 1153049060572987452) (lf 61027123601455)) (node (lf 1663051) (lf 116010288283660) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 13153894412) (lf 15638257863) (lf 15638257863))) (node (node (lf 14295441557) (lf 3244397) (lf 7010591500505180471332) (lf 14295441557)) (node (lf 3825623061) (lf 7527172388865490616350) (lf 3825623061) (lf 3825623061)) (node (lf 62127843434513) (lf 1004403882979688484) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438324271) (lf 1098979471933243404) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1466531) (lf 1080971124496269356) (lf 6789194546121779052586) (lf 1466531)) (node (lf 12416524441) (lf 116559775957036) (lf 12416524441) (lf 12416524441)) (node (lf 974871) (lf 140753327874156) (lf 974871) (lf 974871)) (node (lf 7852679253) (lf 97866467393556) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 17181229094) (lf 13356032135)) (node (lf 10994736873683535806474) (lf 7084306408210998558736) (lf 7674692309255023198258) (lf 10994736873683535806474)) (node (lf 97926681115943859833552900) (lf 8265069198701746569292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764496) (lf 8781451894593591590920) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 113810124955787) (lf 3473729) (lf 130857453863016) (lf 113810124955787)) (node (lf 26941189365777) (lf 7379517368183718068248) (lf 8781695128555888640080) (lf 26941189365777)) (node (lf 100344237589254090412032012) (lf 17181597708) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132506789404873) (lf 1044925280483049484) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12282159239) (lf 3408255) (lf 7674728330355460833316) (lf 12282159239)) (node (lf 7852236821) (lf 9372026940224896368670) (lf 7852236821) (lf 7852236821)) (node (lf 132505178595529) (lf 140752455024682) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 140751447654412) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 88859811120685952419553314) (lf 900827140072210486) (lf 8560118005998136262698) (lf 88859811120685952419553314)) (node (lf 4362575917) (lf 918844280247222318) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002143725928598) (lf 140746615259144) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783927) (lf 1153011674492731412) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1138821) (lf 1153056760913395896) (lf 9002812830075578630164) (lf 1138821)) (node (lf 57728185999399) (lf 1080973874818842696) (lf 7231925414389403238448) (lf 57728185999399)) (node (lf 106115691372703) (lf 8265096208204882935862) (lf 106115691372703) (lf 106115691372703)) (node (lf 761883) (lf 129751499767816) (lf 761883) (lf 761883))) (node (node (lf 92918464454789) (lf 3408153) (lf 130853695766576) (lf 92918464454789)) (node (lf 59927477755949) (lf 7379562399781945344016) (lf 1153052358436831282) (lf 59927477755949)) (node (lf 1646665) (lf 116007603634184) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 1153051256106614792) (lf 1990819) (lf 1990819))) (node (node (lf 10035389090457605750792) (lf 3490127) (lf 6567806592340562624548) (lf 10035389090457605750792)) (node (lf 91882494649641645356941328) (lf 116558433779736) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 61028197523471) (lf 14161313828) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726059) (lf 1062942977795899404) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878684850667656) (lf 878307490654584856) (lf 6789194543922755797030) (lf 972878684850667656)) (node (lf 100617327796375) (lf 7527172394363048755240) (lf 100617327796375) (lf 100617327796375)) (node (lf 8855446076609772716176) (lf 1062965522482430002) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507192074417) (lf 129751902421006) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1409359877) (lf 115457101795695841518534718) (lf 8781713109969049321492) (lf 1409359877)) (node (lf 128104447402149) (lf 1144030866671910996) (lf 1153024870511509552) (lf 128104447402149)) (node (lf 1441187619047702576) (lf 9371864829330008408128) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056395) (lf 6567788562548890320904) (lf 2056395) (lf 2056395))) (node (node (lf 2885787659) (lf 3309863) (lf 127555697705016) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 8855364976076177129488) (lf 9002947957855609290808) (lf 8707709976289488486564)) (node (lf 128107132035269) (lf 1044957718224109576) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1062930883167813644) (lf 16443613413) (lf 16443613413))) (node (node (lf 12013723795) (lf 3539297) (lf 8707655926492527198244) (lf 12013723795)) (node (lf 8855301943827363070096) (lf 1008893184392413214) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8781650092566125265038) (lf 15973638254) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 882803388063301644) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 105014031999119) (lf 1080971123556745246) (lf 8781505954281794551846) (lf 105014031999119)) (node (lf 31339772715033) (lf 131952670539816) (lf 31339772715033) (lf 31339772715033)) (node (lf 121510330671253) (lf 950373883738456132) (lf 121510330671253) (lf 121510330671253)) (node (lf 8892402629997261095088) (lf 1153022669206519822) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1105927) (lf 17248952513) (lf 134151425392676) (lf 1105927)) (node (lf 6789194545579406164104) (lf 7822104113566684741648) (lf 8781695110963702595632) (lf 6789194545579406164104)) (node (lf 1153027620096901296) (lf 8265060189303468556360) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1843423) (lf 6789194527430081380360) (lf 1843423) (lf 1843423))) (node (node (lf 25840603766799) (lf 3359031) (lf 17181425726) (lf 25840603766799)) (node (lf 61026049810471) (lf 7527028270378879615000) (lf 7674728344649111994430) (lf 61026049810471)) (node (lf 13758980235) (lf 122607894986764) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 15972810764) (lf 16040911015) (lf 16040911015))) (node (node (lf 1237015) (lf 3375473) (lf 8781478931584518651940) (lf 1237015)) (node (lf 7852236851) (lf 8855337962174994251806) (lf 7852236851) (lf 7852236851)) (node (lf 62128917192781) (lf 1004417077119418404) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 1044938474622779404) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6778363941) (lf 13087637548) (lf 8560081977201117233194) (lf 6778363941)) (node (lf 16845889725) (lf 139649520484396) (lf 16845889725) (lf 16845889725)) (node (lf 1777863) (lf 9126903816) (lf 1777863) (lf 1777863)) (node (lf 134706416615636) (lf 127553281785876) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 22541666164743) (lf 3227913) (lf 103365502009386) (lf 22541666164743)) (node (lf 1053936882281627786) (lf 7822176171160722800656) (lf 1153024870645727282) (lf 1053936882281627786)) (node (lf 125907571875973) (lf 8855446073854818779212) (lf 125907571875973) (lf 125907571875973)) (node (lf 843877) (lf 8560117987306438590472) (lf 843877) (lf 843877))) (node (node (lf 927820697673220230) (lf 3178821) (lf 134156257230956) (lf 927820697673220230)) (node (lf 62125695688745) (lf 7379562404179991855128) (lf 1153052360450097232) (lf 62125695688745)) (node (lf 114912724082885) (lf 950356287928270862) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 140748494503948) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 8707800041680603316260) (lf 10330428896601853558792)) (node (lf 31339772796967) (lf 864783491727212584) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178595473) (lf 1004406082808283184) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 1099008059235991564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 127005875314855) (lf 13087719478) (lf 7674692304856976687146) (lf 127005875314855)) (node (lf 12953559213) (lf 1144026463994478638) (lf 12953559213) (lf 12953559213)) (node (lf 5973385241) (lf 81372987424776) (lf 5973385241) (lf 5973385241)) (node (lf 16577896633) (lf 6789167512429386874900) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 1138823) (lf 2056315) (lf 8707691946493453205524) (lf 1138823)) (node (lf 57727649128485) (lf 927853686511222860) (lf 1153019372953288752) (lf 57727649128485)) (node (lf 17114325175) (lf 131953610063926) (lf 17114325175) (lf 17114325175)) (node (lf 1007691) (lf 6125057697579801018376) (lf 1007691) (lf 1007691))) (node (node (lf 92919001391241) (lf 3440927) (lf 103366038880306) (lf 92919001391241)) (node (lf 59926403915789) (lf 9371810759746200797200) (lf 8707709980683172020280) (lf 59926403915789)) (node (lf 57729796874249) (lf 1004384089891045384) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852597349) (lf 846754799297871884) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559503) (lf 3473749) (lf 7674611236765148987428) (lf 114910844559503)) (node (lf 106114751766673) (lf 756691601904173086) (lf 106114751766673) (lf 106114751766673)) (node (lf 100949364644900102929432590) (lf 14161412144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 801737494051029004) (lf 16846250155) (lf 16846250155))) (node (node (lf 14832607381) (lf 1080971123154092056) (lf 9002803832771928522790) (lf 14832607381)) (node (lf 7010591510958326464662) (lf 9371846801737359360040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1745107) (lf 140752455090226) (lf 1745107) (lf 1745107)) (node (lf 141303419347177) (lf 8707601871202370748430) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 2483134469) (lf 140204310388927) (lf 91270471270436) (lf 2483134469)) (node (lf 101716168335497) (lf 15033172035) (lf 1153025970023153712) (lf 101716168335497)) (node (lf 141300197744829) (lf 113262583201856) (lf 141300197744829) (lf 141300197744829)) (node (lf 6510321741) (lf 8707610875103090622472) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 3195179) (lf 104466221613116) (lf 13624500363)) (node (lf 1062952877965025444) (lf 123154966773776) (lf 9003074058645175894072) (lf 1062952877965025444)) (node (lf 128106595131529) (lf 140752454746120) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 11006148620) (lf 16443547813) (lf 16443547813))) (node (node (lf 46730922074131) (lf 3309923) (lf 6936777502612443775012) (lf 46730922074131)) (node (lf 63225610002451) (lf 100066161770526) (lf 63225610002451) (lf 63225610002451)) (node (lf 53331750412365) (lf 2097375) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218401956012) (lf 1098976173398310924) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 999903581552427150) (lf 107213658374184) (lf 9002947947960004640806) (lf 999903581552427150)) (node (lf 35737953443865) (lf 1144008871808188460) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002018649834406036) (lf 1062965524495695952) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 8781695092272004923406) (lf 1990771) (lf 1990771)))) (node (node (node (lf 9597689991) (lf 3162371) (lf 97867675353126) (lf 9597689991)) (node (lf 8560118009301034123400) (lf 711647909048991760) (lf 1153051258790969392) (lf 8560118009301034123400)) (node (lf 1614019) (lf 8265069196502723313736) (lf 1614019) (lf 1614019)) (node (lf 1843297) (lf 8560081958509419560968) (lf 1843297) (lf 1843297))) (node (node (lf 43432789794823) (lf 3506487) (lf 130855037943876) (lf 43432789794823)) (node (lf 61027123585063) (lf 9371702677753190219800) (lf 1153035866970128452) (lf 61027123585063)) (node (lf 8634004080183119200394) (lf 122608297689100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129453998121) (lf 765702099425329164) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10268893331) (lf 3506545) (lf 7674692301558441803812) (lf 10268893331)) (node (lf 4094107685) (lf 112160789856286) (lf 4094107685) (lf 4094107685)) (node (lf 53331750363153) (lf 1071972720797663268) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 1062953972912341004) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 774711505958748292) (lf 109964249595950) (lf 6789203553321033809962) (lf 774711505958748292)) (node (lf 12819259563) (lf 12214255662) (lf 12819259563) (lf 12819259563)) (node (lf 2023635) (lf 792708304429219848) (lf 2023635) (lf 2023635)) (node (lf 8523800679) (lf 6272631656766815633428) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 40134926016521) (lf 3195149) (lf 129753781469226) (lf 40134926016521)) (node (lf 26941055131661) (lf 9371702673355143708688) (lf 8560172053591711318066) (lf 26941055131661)) (node (lf 8412634141899923931268) (lf 116562057658446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 8560136001704948105224) (lf 1925349) (lf 1925349))) (node (node (lf 1187857) (lf 3342661) (lf 17181868148) (lf 1187857)) (node (lf 35737416605737) (lf 8265006119719660945432) (lf 1153051262549065832) (lf 35737416605737)) (node (lf 130306155323589) (lf 14161182740) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 936839987327189004) (lf 15638241449) (lf 15638241449))) (node (node (lf 10330573028832560988168) (lf 878307490117713936) (lf 8707908128071660404772) (lf 10330573028832560988168)) (node (lf 93696104730989123407855638) (lf 7084369471799921393704) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 132506252353741) (lf 1044957720908464176) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 81373390077966) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1035920284480454790) (lf 918841539252813888) (lf 7674728333653995716650) (lf 1035920284480454790)) (node (lf 69823350956087) (lf 1144037459110920238) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272277) (lf 1153002877594271752) (lf 15101272277) (lf 15101272277)) (node (lf 17248985321) (lf 9002776801278559600660) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1204363) (lf 2089211) (lf 1153024868632461332) (lf 1204363)) (node (lf 31339370061833) (lf 13691805772) (lf 8560118009296671146032) (lf 31339370061833)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 1810643) (lf 6936714436824497684488) (lf 1810643) (lf 1810643))) (node (node (lf 6198790635083801870468) (lf 3178789) (lf 127555295051826) (lf 6198790635083801870468)) (node (lf 130304007577771) (lf 8855337954478412857360) (lf 8560145035292481929272) (lf 130304007577771)) (node (lf 99135754527527676485861384) (lf 1004392885984198664) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693637) (lf 747678904554258444) (lf 7315693637) (lf 7315693637))) (node (node (lf 936845489248256136) (lf 3490135) (lf 9002776810074652622884) (lf 936845489248256136)) (node (lf 132504104607913) (lf 9371702681051725103134) (lf 132504104607913) (lf 132504104607913)) (node (lf 114912858267791) (lf 14966784056) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722466349) (lf 882802288551657484) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1802428) (lf 878294296917508126) (lf 8707664934791293583398) (lf 1802428)) (node (lf 9076653869361651826838) (lf 8855355982071061905448) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 1062965522885083192) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 7010528438015769264142) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4630814725) (lf 9445881518900173848766) (lf 101166076067876) (lf 4630814725)) (node (lf 128104984289445) (lf 16107462768) (lf 9002893910262034235440) (lf 128104984289445)) (node (lf 106115557171377) (lf 116561118134336) (lf 106115557171377) (lf 106115557171377)) (node (lf 1843421) (lf 6567806576947399835656) (lf 1843421) (lf 1843421))) (node (node (lf 42334217707533) (lf 3391789) (lf 129754989428796) (lf 42334217707533)) (node (lf 34637904994343) (lf 139647641436176) (lf 1153029269363392572) (lf 34637904994343)) (node (lf 8560226109437932765320) (lf 116009482878988) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 11945787404) (lf 7047274535) (lf 7047274535))) (node (node (lf 10268876947) (lf 3309929) (lf 8781451909986754379812) (lf 10268876947)) (node (lf 16308920467) (lf 7600923336363444011038) (lf 16308920467) (lf 16308920467)) (node (lf 62127843434569) (lf 1004399484933111844) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826572574799) (lf 882806686598234124) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 417827) (lf 11275624488) (lf 9003074048749571244070) (lf 417827)) (node (lf 12416639145) (lf 109962706092076) (lf 12416639145) (lf 12416639145)) (node (lf 729111) (lf 140753059438696) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 90169885884436) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134610055) (lf 3260675) (lf 127554489745446) (lf 10134610055)) (node (lf 58827026571307) (lf 86871082516496) (lf 8707691962986127622194) (lf 58827026571307)) (node (lf 46734412161093) (lf 8855446071655795523656) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 6789203534629336137736) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 113809185431691) (lf 3350935) (lf 130855843250256) (lf 113809185431691)) (node (lf 91277957943850287122137102) (lf 918817891967942680) (lf 9003074065242245660740) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 127557509644300) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282128667113555558440) (lf 846766893925957644) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10671546515) (lf 3219847) (lf 9002857874867945439268) (lf 10671546515)) (node (lf 7852204069) (lf 116558836432926) (lf 7852204069) (lf 7852204069)) (node (lf 123709085573325) (lf 140752454975524) (lf 123709085573325) (lf 123709085573325)) (node (lf 1144046262788374758) (lf 1062957271447273484) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1026915284114751620) (lf 1335342) (lf 9002812842170206535722) (lf 1026915284114751620)) (node (lf 137451705696426) (lf 954868679756480558) (lf 137451705696426) (lf 137451705696426)) (node (lf 1826967) (lf 882780298318807048) (lf 1826967) (lf 1826967)) (node (lf 2023655) (lf 6936714443421567451156) (lf 2023655) (lf 2023655)))) (node (node (node (lf 79791760605869320014209030) (lf 3211535) (lf 97868346441776) (lf 79791760605869320014209030)) (node (lf 59926403964965) (lf 9371720687753653223440) (lf 8560226096787239862322) (lf 59926403964965)) (node (lf 5302198343) (lf 9372026966613175435342) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 1153029265873731592) (lf 1925351) (lf 1925351))) (node (node (lf 26939175854089) (lf 3375437) (lf 6936723459416915230756) (lf 26939175854089)) (node (lf 62126769446957) (lf 7822320290746845429784) (lf 1153055660864077932) (lf 62126769446957)) (node (lf 990906280989769924) (lf 950356288330924052) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 15638012073) (lf 792726996127137804) (lf 15638012073) (lf 15638012073))) (node (node (lf 101715094462601) (lf 1080971122617221136) (lf 8781713118765142343716) (lf 101715094462601)) (node (lf 101717107957911) (lf 7379562412976084877352) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085524113) (lf 1098994319367241776) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312605488510795824) (lf 96766553096206) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 26940786663461) (lf 12886237248) (lf 8707800044979138199594) (lf 26940786663461)) (node (lf 34638307647519) (lf 7527136373262611120182) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101272265) (lf 96766150443016) (lf 15101272265) (lf 15101272265)) (node (lf 16443580601) (lf 7231916391796985692180) (lf 16443580601) (lf 16443580601)))))) (node (node (node (node (node (lf 548871) (lf 15638143161) (lf 6789203541226405904404) (lf 548871)) (node (lf 26940786663433) (lf 927851487487967304) (lf 1153052357899960362) (lf 26940786663433)) (node (lf 12953575607) (lf 109963377180726) (lf 12953575607) (lf 12953575607)) (node (lf 1777817) (lf 107761266884616) (lf 1777817) (lf 1777817))) (node (node (lf 92919001325703) (lf 3522833) (lf 114361021104176) (lf 92919001325703)) (node (lf 26941055082509) (lf 1143993478645399568) (lf 8781713126461723738162) (lf 26941055082509)) (node (lf 15503843527) (lf 131956428636256) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 1153049057083326472) (lf 1925315) (lf 1925315))) (node (node (lf 44533509398541) (lf 3359055) (lf 9002758795676143108132) (lf 44533509398541)) (node (lf 62126769446929) (lf 112160387203096) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 1044957719029415956) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 882798990016725004) (lf 16040960235) (lf 16040960235))) (node (node (lf 972861642219094152) (lf 878288798956634136) (lf 6494019617145101828134) (lf 972861642219094152)) (node (lf 101717107859607) (lf 8855301938875533361192) (lf 101717107859607) (lf 101717107859607)) (node (lf 8855378520966094717072) (lf 950367285460631602) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107217) (lf 107761669537806) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 7158066364012550996100) (lf 14093884496544902398014) (lf 1153035863748902932) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 1080980471888609364) (lf 7674692308155511570480) (lf 97318121824421)) (node (lf 11806208975238779568176) (lf 8265060184905422045248) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2056415) (lf 1153011673687425032) (lf 2056415) (lf 2056415))) (node (node (lf 7379454317793767399556) (lf 3162407) (lf 104465953177656) (lf 7379454317793767399556)) (node (lf 130304812916909) (lf 8855355968876922372112) (lf 9002893914660080746552) (lf 130304812916909)) (node (lf 114912455614601) (lf 1004400582565707784) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443580645) (lf 855765297221763084) (lf 16443580645) (lf 16443580645))) (node (node (lf 82814444134824463330082835) (lf 3473761) (lf 7231916400593078714404) (lf 82814444134824463330082835)) (node (lf 1080961228892078224) (lf 864777994169073694) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8781650092566125297862) (lf 15570985064) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 1098975073886666764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10551960982613777399822) (lf 878307491057238046) (lf 8781478932684030279718) (lf 10551960982613777399822)) (node (lf 3825655833) (lf 9371900844932887904296) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 1062965523287736382) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419117745) (lf 8560090969007209201678) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 13221666949) (lf 141304358904001) (lf 127554355527716) (lf 13221666949)) (node (lf 128105521225897) (lf 17047249022) (lf 9002947953457562779696) (lf 128105521225897)) (node (lf 9445602264933595545776) (lf 139650862661696) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 778319) (lf 8781415865796572561416) (lf 778319) (lf 778319))) (node (node (lf 9887797121270128132100) (lf 3211569) (lf 129755123646526) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 756688303369289752) (lf 8781713131959281877052) (lf 61026184060943)) (node (lf 5302231115) (lf 122607358050316) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 13959299084) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108257235077) (lf 3309933) (lf 7674674287159932289060) (lf 117108257235077)) (node (lf 7852204083) (lf 7600959365160463040542) (lf 7852204083) (lf 7852204083)) (node (lf 53331750395977) (lf 950362886474530852) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438291535) (lf 140749836845068) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1351717) (lf 11543085091) (lf 6936768498711723900970) (lf 1351717)) (node (lf 864792845495894168) (lf 123156845821996) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 103367511432038938879508502) (lf 140753864646772) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7852564565) (lf 101165002326036) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 96768432144426) (lf 7305658333200028598407)) (node (lf 10994736874783047434250) (lf 7379454313390888255504) (lf 8707709977384637136946) (lf 10994736874783047434250)) (node (lf 117111747322053) (lf 8855365009061525962828) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564942040) (lf 1153019370268934152) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 113810124955783) (lf 3506497) (lf 134155988795496) (lf 113810124955783)) (node (lf 62125695688749) (lf 7527091320773662916632) (lf 1153049061915164752) (lf 62125695688749)) (node (lf 100344827885064449117683724) (lf 17181696012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404841) (lf 1062939679260966924) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 6715326495144419672198) (lf 3441023) (lf 8707745998485074772004) (lf 6715326495144419672198)) (node (lf 7852040213) (lf 139648580960286) (lf 7852040213) (lf 7852040213)) (node (lf 114912858284177) (lf 950357389721616432) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 1062977062656868364) (lf 1974385) (lf 1974385))) (node (node (lf 88859811084653856798556166) (lf 918841538581725238) (lf 8707691958588081111082) (lf 88859811084653856798556166)) (node (lf 12953559213) (lf 13422362670) (lf 12953559213) (lf 12953559213)) (node (lf 1777753) (lf 78074452492296) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 8707610881700160389140) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1204357) (lf 1108019664322756792) (lf 1153019371074240532) (lf 1204357)) (node (lf 57727112241161) (lf 13423108168) (lf 8560090987698906873904) (lf 57727112241161)) (node (lf 140200686117047) (lf 116560447045686) (lf 140200686117047) (lf 140200686117047)) (node (lf 778267) (lf 130851011411976) (lf 778267) (lf 778267))) (node (node (lf 92919001325701) (lf 3424537) (lf 134152230699056) (lf 92919001325701)) (node (lf 59926672416781) (lf 8265006115321614434320) (lf 1153055656971763762) (lf 59926672416781)) (node (lf 57729796874309) (lf 122604673400840) (lf 57729796874309) (lf 57729796874309)) (node (lf 8929278100447367282850) (lf 1153052355618258952) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605734408) (lf 3539279) (lf 6789167521225479897124) (lf 10035389090457605734408)) (node (lf 106114751766697) (lf 123155503644696) (lf 106114751766697) (lf 106114751766697)) (node (lf 100949364644900102929465414) (lf 14966620196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 1071950177184858124) (lf 16846282987) (lf 16846282987))) (node (node (lf 972878684850651272) (lf 900827138058944536) (lf 6936768496512700645414) (lf 972878684850651272)) (node (lf 135801968418983) (lf 7822320299542938452008) (lf 135801968418983) (lf 135801968418983)) (node (lf 696403) (lf 1098994319501459506) (lf 696403) (lf 696403)) (node (lf 141303419363537) (lf 130851414065166) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 2483101701) (lf 141304358985967) (lf 9003074038853966594068) (lf 2483101701)) (node (lf 101716705222823) (lf 1080987068958376032) (lf 7674701315354766327856) (lf 101716705222823)) (node (lf 1441187619047669808) (lf 7822347334334842257472) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1126021967398977738) (lf 6789149491433807593480) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 2885804043) (lf 3326247) (lf 129754720993336) (lf 2885804043)) (node (lf 1062946280693907620) (lf 113259361976336) (lf 1153035866164822072) (lf 1062946280693907620)) (node (lf 114912455598217) (lf 1062965519663857672) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 1071938082556772364) (lf 15906676933) (lf 15906676933))) (node (node (lf 945853788350218387) (lf 3162467) (lf 9002803831672416895012) (lf 945853788350218387)) (node (lf 1466419) (lf 10603577374) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 16376291444) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080994218402152652) (lf 936846584397053964) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 122056462221454) (lf 10940039198) (lf 8707745999584586399782) (lf 122056462221454)) (node (lf 4362543145) (lf 9372026945722454507560) (lf 4362543145) (lf 4362543145)) (node (lf 134704470204565) (lf 1062965523690389572) (lf 134704470204565) (lf 134704470204565)) (node (lf 9445818464107209818288) (lf 8781505941087655018510) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1006706695) (lf 17248821441) (lf 17181212708) (lf 1006706695)) (node (lf 8560118009301034123428) (lf 83572547584016) (lf 1153049059767681072) (lf 8560118009301034123428)) (node (lf 1597507) (lf 8855355999663247949896) (lf 1597507) (lf 1597507)) (node (lf 1827023) (lf 6936768480020026228744) (lf 1827023) (lf 1827023))) (node (node (lf 43432789811215) (lf 3408183) (lf 114362363281476) (lf 43432789811215)) (node (lf 34637770743823) (lf 7600815246673852039192) (lf 9003074061943710777406) (lf 34637770743823)) (node (lf 15772278987) (lf 116011093688332) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 16375513100) (lf 15503777959) (lf 15503777959))) (node (node (lf 2080579607) (lf 3408241) (lf 9002839860469435924516) (lf 2080579607)) (node (lf 3422855189) (lf 109961766567966) (lf 3422855189) (lf 3422855189)) (node (lf 53331750395921) (lf 1044951123033391140) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090831) (lf 1062952873400696844) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 88255274378863047984037892) (lf 1144021519279570988) (lf 8707655929791062081578) (lf 88255274378863047984037892)) (node (lf 12685041835) (lf 864791188308672558) (lf 12685041835) (lf 12685041835)) (node (lf 2023641) (lf 738665108095467528) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 129752305074196) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40133852209157) (lf 3293449) (lf 107763548586026) (lf 40133852209157)) (node (lf 1417261) (lf 8264898028930557345808) (lf 8707718984583891894322) (lf 1417261)) (node (lf 125908377247941) (lf 123158993305676) (lf 125908377247941) (lf 125908377247941)) (node (lf 876647) (lf 8707691939896383438856) (lf 876647) (lf 876647))) (node (node (lf 927828394321764490) (lf 3195205) (lf 17181802604) (lf 927828394321764490)) (node (lf 35737416622097) (lf 7527136356769936703512) (lf 1153055658985029712) (lf 35737416622097)) (node (lf 130306155323595) (lf 1004417075643023374) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145189) (lf 765703198936973324) (lf 16175145189) (lf 16175145189))) (node (node (lf 10330573011789929414664) (lf 107213658325027) (lf 8781587017975575740452) (lf 10330573011789929414664)) (node (lf 34638441930791) (lf 927833887449923624) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085556937) (lf 950363986791481392) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913489) (lf 140753326931980) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 127005875298439) (lf 1144021519950659638) (lf 8707709972986590625834) (lf 127005875298439)) (node (lf 1564735) (lf 13825065006) (lf 1564735) (lf 1564735)) (node (lf 6510288969) (lf 6272559592575707807752) (lf 6510288969) (lf 6510288969)) (node (lf 17249001705) (lf 7231889370199221420052) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1204359) (lf 8523833451) (lf 9002839851673342902292) (lf 1204359)) (node (lf 31338833158153) (lf 1008918479804039244) (lf 6936804530807277813808) (lf 31338833158153)) (node (lf 17114325151) (lf 139650191573046) (lf 17114325151) (lf 17114325151)) (node (lf 614427) (lf 6493992579054663139336) (lf 614427) (lf 614427))) (node (node (lf 110511187435657) (lf 3473695) (lf 104465550524466) (lf 110511187435657)) (node (lf 59927477723149) (lf 7527172381168909221904) (lf 8781496956978144444472) (lf 59927477723149)) (node (lf 99135754527527676485877828) (lf 14161084424) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047258181) (lf 140747017928716) (lf 7047258181) (lf 7047258181))) (node (node (lf 114910844559497) (lf 3359063) (lf 8560054952304818077732) (lf 114910844559497)) (node (lf 132504104607917) (lf 6715371534432717832222) (lf 132504104607917) (lf 132504104607917)) (node (lf 100949364644899552838074382) (lf 14966718512) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 828759092217905164) (lf 15772246187) (lf 15772246187))) (node (node (lf 1540244) (lf 10939990040) (lf 1153018272770555942) (lf 1540244)) (node (lf 9076653869361651925158) (lf 7600977385056530694184) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 950367285863284792) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 1153011674090078222) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 4630618117) (lf 9445881521099734106334) (lf 93469494558756) (lf 4630618117)) (node (lf 128104447402121) (lf 15033983072) (lf 7674728336952530599984) (lf 128104447402121)) (node (lf 106115691389105) (lf 9371873836529263165504) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820749) (lf 8781397851398063046664) (lf 6241820749) (lf 6241820749))) (node (node (lf 111062084075659) (lf 3244331) (lf 107764756545596) (lf 111062084075659)) (node (lf 26941189349415) (lf 9371954874934276915216) (lf 1153051259327840312) (lf 26941189349415)) (node (lf 128107132035209) (lf 116008409006092) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 11140382732) (lf 15369543845) (lf 15369543845))) (node (node (lf 5704425491) (lf 3342691) (lf 7674647265562168016932) (lf 5704425491)) (node (lf 11289920813158002606098) (lf 9371765731446508404766) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843434573) (lf 950350791846445092) (lf 62127843434573) (lf 62127843434573)) (node (lf 1067481769849749676) (lf 140749434142732) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 303139) (lf 900827139132686376) (lf 1153035864956862502) (lf 303139)) (node (lf 106115288719513) (lf 100067101294636) (lf 106115288719513) (lf 106115288719513)) (node (lf 9003002017000365523092) (lf 140751650029648) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 1153049057485979662) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134560903) (lf 3195139) (lf 101166210285606) (lf 10134560903)) (node (lf 8560118009301034107016) (lf 6715326490739862650896) (lf 1153052358302613552) (lf 8560118009301034107016)) (node (lf 1630403) (lf 8855365006862502707272) (lf 1630403) (lf 1630403)) (node (lf 12986944728738600517712) (lf 8707655911099364409352) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43433863667727) (lf 3522871) (lf 17181474884) (lf 43433863667727)) (node (lf 61026049777679) (lf 94568200896536) (lf 8707908145663846449220) (lf 61026049777679)) (node (lf 1679437) (lf 116011630624780) (lf 1679437) (lf 1679437)) (node (lf 13282160193960349040712) (lf 792723697592205324) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10671562903) (lf 3252619) (lf 8560136017098110894116) (lf 10671562903)) (node (lf 4094107669) (lf 8265069173412979130398) (lf 4094107669) (lf 4094107669)) (node (lf 62127843385361) (lf 1098994318561935396) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485263) (lf 140750239547404) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1026915284316102818) (lf 112163272884270) (lf 7231925411090868355114) (lf 1026915284316102818)) (node (lf 16845889707) (lf 900825483422728238) (lf 16845889707) (lf 16845889707)) (node (lf 1728663) (lf 801715503818178568) (lf 1728663) (lf 1728663)) (node (lf 8523800631) (lf 6493992585651732906004) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 40134926082057) (lf 3244301) (lf 130853293113386) (lf 40134926082057)) (node (lf 59926672416811) (lf 7527046280379342618640) (lf 8707746006181656166450) (lf 59926672416811)) (node (lf 8412670170696942895236) (lf 8855446074954330406990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 1153024867827154952) (lf 1990885) (lf 1990885))) (node (node (lf 9346855575561) (lf 3293511) (lf 6494001601647080685604) (lf 9346855575561)) (node (lf 26941055115281) (lf 105563317338136) (lf 1153052362060709992) (lf 26941055115281)) (node (lf 130306960662733) (lf 14966489108) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175145161) (lf 1044926379994693644) (lf 16175145161) (lf 16175145161))) (node (node (lf 10330573028832560971784) (lf 900827137522073616) (lf 8781695104366632828964) (lf 10330573028832560971784)) (node (lf 93696104730989123407757334) (lf 8264961092519480180776) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556881) (lf 1062965522348212272) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695729) (lf 8707529813608332689422) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8486322021408760414342) (lf 954870336271843392) (lf 8707746001783609655338) (lf 8486322021408760414342)) (node (lf 35738356146207) (lf 16107044910) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564368585) (lf 90169080578056) (lf 14564368585) (lf 14564368585)) (node (lf 17248985305) (lf 1153014973027663892) (lf 17248985305) (lf 17248985305))))) (node (node (node (node (lf 1335435) (lf 2056435) (lf 8707718968091217477652) (lf 1335435)) (node (lf 57728186064937) (lf 1144026468625399884) (lf 8707691961886615994416) (lf 57728186064937)) (node (lf 35738356260921) (lf 8855337980866691924032) (lf 35738356260921) (lf 35738356260921)) (node (lf 1810635) (lf 7231862342004387381256) (lf 1810635) (lf 1810635))) (node (node (lf 7379382255801213173892) (lf 3195173) (lf 129754318340146) (lf 7379382255801213173892)) (node (lf 103915460059301) (lf 109960827043856) (lf 8707718987882426777656) (lf 103915460059301)) (node (lf 114912455614661) (lf 1004393985495842824) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 765693303332175884) (lf 7315693605) (lf 7315693605))) (node (node (lf 114361021636750) (lf 3318163) (lf 1153014974101405732) (lf 114361021636750)) (node (lf 132503030800529) (lf 774706000413687838) (lf 132503030800529) (lf 132503030800529)) (node (lf 131405666967695) (lf 14161526846) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429734148749317144620) (lf 936845484885409804) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14765490324) (lf 878296495940796446) (lf 6936804525309719674918) (lf 14765490324)) (node (lf 9076653868811560468630) (lf 112161460944936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 64327672045637) (lf 1098994319904112696) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057660081) (lf 6936768483318561112078) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 10000343173) (lf 9408965512754617893054) (lf 103365099356196) (lf 10000343173)) (node (lf 101716168319113) (lf 16107044931) (lf 1153029268558086192) (lf 101716168319113)) (node (lf 141300197728441) (lf 9371900858127027437632) (lf 141300197728441) (lf 141300197728441)) (node (lf 14832804045) (lf 6789167505832317108232) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887652990688889487364) (lf 3359023) (lf 134153036005436) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 7084261376612771282968) (lf 8707800054874742849596) (lf 26941189316623)) (node (lf 8560262138234951729288) (lf 122606552645644) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 12348489740) (lf 7449927719) (lf 7449927719))) (node (node (lf 117108257235091) (lf 3342697) (lf 9002812838871671652388) (lf 117108257235091)) (node (lf 1089971177395601554) (lf 7822284265248361283614) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 44535523123217) (lf 950357388916310052) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574767) (lf 936849882931986444) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1351843) (lf 13087604776) (lf 1153051258119880742) (lf 1351843)) (node (lf 12416639129) (lf 112161729380396) (lf 12416639129) (lf 12416639129)) (node (lf 778263) (lf 1071986467847127148) (lf 778263) (lf 778263)) (node (lf 16846315699) (lf 91269397528596) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 129753513033766) (lf 11208351879)) (node (lf 10994466657705893576714) (lf 9371657637358869921808) (lf 8781478939281100046386) (lf 10994466657705893576714)) (node (lf 55530505183301) (lf 123158724870216) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457315920) (lf 7231925392399170682888) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 87420906365063) (lf 3375425) (lf 134154378182736) (lf 87420906365063)) (node (lf 1450033) (lf 10200924184) (lf 1153051260133146692) (lf 1450033)) (node (lf 59928820162573) (lf 127558314950668) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960348811304) (lf 855774093314916364) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 12282159251) (lf 3416479) (lf 1153024869706203172) (lf 12282159251)) (node (lf 7852204053) (lf 123155906297886) (lf 7852204053) (lf 7852204053)) (node (lf 132505178595533) (lf 1044957720237375526) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080995317913796814) (lf 140750642249740) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1368103) (lf 1597486) (lf 6936804527508742930474) (lf 1368103)) (node (lf 137451571396778) (lf 1080969471201902638) (lf 137451571396778) (lf 137451571396778)) (node (lf 2023623) (lf 1044909887320064008) (lf 2023623) (lf 2023623)) (node (lf 2023607) (lf 7231862348601457147924) (lf 2023607) (lf 2023607)))) (node (node (node (lf 79791760605869320014209028) (lf 3293455) (lf 101166881374256) (lf 79791760605869320014209028)) (node (lf 33538124898317) (lf 819734300642885648) (lf 8707800049377184710706) (lf 33538124898317)) (node (lf 98531217785703672605851654) (lf 139651802185806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887))) (node (node (lf 44531361898505) (lf 3391821) (lf 7674593222366639472676) (lf 44531361898505)) (node (lf 62125695672337) (lf 109961363914776) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027697860) (lf 950360686377500692) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8855486620552901755048) (lf 801734195516096524) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 101715094446217) (lf 9663963152) (lf 9003074047650059616292) (lf 101715094446217)) (node (lf 135802102669491) (lf 7527136365566029725736) (lf 135802102669491) (lf 135802102669491)) (node (lf 132505178546321) (lf 140752455073840) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488242360368) (lf 97866064740366) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 31338833174565) (lf 13087801408) (lf 1153049059365027882) (lf 31338833174565)) (node (lf 69823216672815) (lf 7822284278442500816950) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843417) (lf 97865662087176) (lf 1843417) (lf 1843417)) (node (lf 16443449529) (lf 8560081965106489327636) (lf 16443449529) (lf 16443449529)))))))
set_option maxRecDepth 524288 in
private def p35835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x242e4a9890aa8bf01cc0ba534fa69e0f72a2ec653082e06c2a2dc13b02dd507e3248403283d516620383e90889195e2f785530cad515e0719326a8ab166431754538d8e1bfaa28c59b0b2a052aa27c0731bf94fae32685ff27d514b62b6852ca89b01cc0b749298ca624a2a13c5ef0aaa1962494c4090361224e46f88e712c624ac4498929284e06929fbd3f7029e24b40d2889b91d6226aa25d0a5217e0d7481f54498c7615dc33248d192b22342a23c171288b2494a21c959111d51063ee87d90d1d50fe31e85b4a7c3258c9f053d1a7a20692a1ec8df11ce258c495889312520694306865aa7e70fd49f99408a79b4f344b0543b8ca210440d8541da83a224aa1cc51f0ebd206e40d88190d1d50de2cc88190f8150d644c9413085950ce328881d082e20faa18c0e30a5116d62ca85b4a85f190c2b084c909f950b68469067059a414aa15c6a50e6150a68538425210516c62ca85b0a64324ac49440a7a64205c2052c0a50016029a9edc6ef27b5509e2de865aa84b0e84408542385e210baa10c6070311507e39f8828a83b258c49053e18c924f82206c653081a4fba9f0c89312c24f829ecc60727b14cee0b0933aa837036c0d753e38bda163c9f148d791d6235aa0cd30f282f10aca0ac929282724ac47354118f864f92a07c6030dee20429f4c64d0bfe4fa2a06c9212817258c4b054098c921f5c1fa8826a80f04c40cd54058ca606c41ed815d02c60cfaa01c921261d50060a2819aa7ff19243eb8401104d4ff620993eea7f70f1c40853f98dee1ec29fbc5f10cb54fd641393f392c2258c46f842aa7e3050c09e8026a7df058c0d853ed8c9a4fae31e8666a7cb17b42c7863302764f929f4c63d109e199a9f3c58f0bd24f962d386e1261d4f8e2d381711227244c4af888ca7c306942e28826a7bf20743ed8651108a102c41c53dd82ae06229edc7db0ca21b8c347881b0e9a20da9ecc15b03114f5e2ca87cb0e1e1a3a9eac3a308554f4e4958898a7a310ac9e7c893279b258c46f53cb82ae06c239cc64d0e714f262fc880c839f00f40e753c78bee19042d953c58c7e119c2d948a780f2229c4ad8868a75f1c4c3ae538f903a1f9441c46cf83821b3c9c7538b83824e2c1c485e50d9e4eba9c5c1c103e64cbe3ee932e912324ac4485377a6ee227a4a5c6c72715236e35687369173236c4a588b8a7871a1439853c18c0e1f6c40753bf8e0e0aca9dec70505a602bc13153bb8d8e08cc9bc53b980ba17929dbc0af0596098a9dac1c5071607ca9d9c7df2763180c37e880ea75f01940fa53ad82964eae320819ca75302c4136446588a2138423253a7838a1eec19f53a5838a1efc19f48f3923e23ca9d1c1c50cee0cfa9d0c6bd0db94e7e21b832aa72b1da49ca539d890a009a9cdc0ad018d4e6622885a108c54e5e0e28017067d4e56380871ea7271d9c39753918bee17929c7c06503ed4cbe36785e49027011c997480b9016173c409538d8e0e1cc29c5c05f03f14e26212830890eb257443a485590aa00229c3c05f04da19f40fc485790ae00229c2c6b10e6125164ab8944a607114435085a108c913e60df930289e313e4278862ea70718b428041db837e1aac0ed53818d624dfe0df81da88f3115423c537d80ca17929bdc6c10dfd4de602f81f4a6ef257446349498d6a075e0df81d690cb21944a4537592b6229a9b9c1bf00921adc0ed48ab8f0a3a0242dc85b115524de3388865126d149622b80610a4a1b2c24542618e0609829b8c72f26df1c24385862ea6db0654317536b86122316453895b118907be347802703de1a3c01387e702ca0e720eec1bf0d6a1eec0ee800f067d4da6056827504bd4d9e45488b592ba22d29aec227037e4d9c0ec86730cea4d729b3c00b001a07d433e826c91931c34136485f90be23229b2c1bf03b94d8e22a80490d6e11d29b0c45500921adc23b535f837e1aac0eb48b392b622ca9aec1f5002a09b2282c5d1073913fe282861f09fd1c8e3918947818e251c43cc91f10f14d6e2fb93598c8216d29abc87726ab255c47841d5837e07529a9c1bf00921adc0ec5351928a22864ab88a09267216c4998670a69f02c49a6c71304d91ce631c85f50cc91cd639a86750e714d2e0dd80530596079a9a4c881268f258c44940f18b8e22544ac891881df03bc00a80f0a68b014435e81e6a687172c2e49341816a18ba99fc0b30c5d4cf632685fd0afa199299dc0df035d4ce632685950bea179299bc20903fa388299ac64d0bfe212c33344b1802e002c0a58198894312c425085e4a6671c4c3af4cd399a633542f247158e2a09b2998c3df0987208440f868e897b130c2e684bca65f11542d786b308f11c460df86b703b91c3e388870f0c5d4cb6302818aa65718140c646e192461b7e4af89128cdb1b8433686dea653131c272490d89a214ba433c867121916fe2e285bf104d4c9e32784810992156c2945325899213ea991ce011bf20db46ff47639c5639341068e548ec31d8c33e8760a643224c4b1888aa63f0efc98ec60703194c6e4139319913224ac4b5531784da1c540c7c7170c5d06160c785d103094c560ae81b4a627054409d8172a62311442a9854d08c14c3e32285e90c66196a986c15303494c2e32285590be2197a984c6350c8a153c983c5f10cad4c163448675260701140ee530182560cfa97fc1b7039d) (ReplayFast.packedGroup 6 0x16942718901122954360ef8250aa171454a308828aa13169436f89230cb1541e4338954aa0b18f40cc550382ba009aa80c5f10cbd52fea5f84bea9ff1acc23a54fd8992149aa7dc7410a294dde31e8664861b4bfc9bb830ca9f3131c28854f78c2e1442a7ac69925fd53ce32c86e10b4d53c60ae812ea9df1c3c3af54ed90c22462a75c7e5107153a63548474a9a7053ca6954e7a9ce05d2388c0490e21539ea2189250cbd5396490865ea99b131c28754bf8bbe203aa5ec04708e952ce39f83ff1055525e277862ea87b1cf428754278dfa12f29f3c6a908e14f6e42c8876a7af1f7c40753b7890212e29cac3ad29894e1e01f80430b654da602d85e4a68b11bc2d853378bbe12e2331c6390cc5057e0af802691fb138c287890711f94c5e30394bea6271f249eb49638c8e5332322c6452879224e322889292bf070c98b495d8c0a52ca4adc7d7292d256642093da92af18cc9f349538bda4c4a4a1c3652979232617a88c88a5b193c296493f8c8a509a0e7c6a3039d24d60e1938692631a4c9ca492f83724eda232c69d08c924ae1039336923f083c9a2491d83764da2130c1bb04c1069e32581a683c706e40f1465f8c8a197a19bc1bd066d079e0dc81e683cb06e40f242638376098a12fc1bb04bd09960dd826484cf06ec133446188a21182231c45108c5144632385108b4f163c2d345a38b1e168a32ec6450cb9209e32488268357192c0d541a38c96068a0d4c64b035120a63248828904b1924412482d8c9220b228bc6470a2d145632385148a1f191c28745138c8e144a431c92b10c52216495888490b3255c42c486d92ae21b247bc95d11ed215e4ae885691df2574477489f92ba227a48dc95d128524064a989009107254c441488992b22222458c959116123fe4af88fe9197257c46548bd92be22f2093c963024d22fe4b188be91bb237449f48f591ba23d223fc91f08fd21fe48f887e90df247c437467192b619c242ac95b10a919c64978670923324d433848f7926219c22e3c91b0b8d222648c85c690c724742e3447f91ee11fa093c889024d0026431800890bb2174004485990b20022a71c6bd03d306e40f446578c8a195aa70c153034b192c0d254df8be219663228658825b1eec096837d067d20ae324882aa8931934a2454a58c0e5292a53c605294d4f661df93d8a797194c9e553c78b2a4f1a981c03b2605252e0e0894aa77b06ec9de53a983864ea29d9c3bd27654de60e09378a677194c99d54dd8d9a4cca38ac1c30e292436327890c88e31154238447788aa11da3e0c5990f8104be2cd812e83b306fc0ec41f7838207da0fcc1c103f119a632686688ccf193433346658c9a1992331c64d0cc507d60e081f483e707040f941f1838207c22dbc5950b6d16ce2ca85b289ab116426a447388aa11ca23ac45508e914a632785288cd71934335448b88ae122a136c1c304d914ae327852a8a4f193c293452f8c9e14ba41fc651107d20de32888369077194441d433f838a0cfa980c1c526014c7e0ad931e835f194c0d741b38ca606ca41cc651107120f6328883ca97717f4a5d54db882651fa9ddc1c127754d7614d935ca62b194c98a54d9804e4fc40aa8186a9af180c37b880ea9ab04c40cc41b58ca606d20d8c6530361534e09d8170a9a3120c2f254cf8c860662a66c1a30c2e1442a65c4810ace1302a64c03f0146531e00b814aa98b0544983c5f10c8a05d4a229306a7df194420c93eea98719040a48198a983193c24085e4a97f06240c285e300d2203c369849ca97b0d7c1b39142a837194ca0d44a989521792a5dc64d0c7615bc33249458c9a180c425857b0cd523c64a288f0920724ac48154b98d561bfaa5bc15b0315037e06d80df004d52d60ab945c8cb7191432d54b38afe025c0c394b18bc21302a57c64b029e0692a50c53b294152b69e6842ea957237c21648fb92b223eaa54d44502d9504e2f98174911f223c4ac88e30855226644c9413084d529e0ab8097030d25864b1864912c2209aa52c7df077e2042a18c6530902159ca1845a58b1e1692a51d495086151de3259476a94311f424d549f920e2202a4ec7db10192186004891f10c14fde32593f6a69b070c9a6549b829e05c2986c64b08024c329c7c651271d52661118e269c6f17840c348eb821e221e47588869c4b3a1471282031c6d241e4b1890694f31b043ad48c986060c0453c4177838623220b6c1770b7a05b2a4bc3ff290550de404943727b552560b89493a886238a9e2c5952789524649688e9086125464a98950a91f17442f1880ca69f1f949a79432a91b433421090c0a9170ba4a44c3f9085d521e4668920a90b237c2174763a322088c3b148c391d6230aa41c1e106ed52064b488c192a623029e8c64b27a14d3e40e8415269e51fa98dc64926354fd632493f4a8ff194c0b181b4a8fb13243174397894e17921cac3950bc60e5a98dd31b034951ee0a2815b0bf60622a3cc62107b54ff632993fca71f10549c75477834a51d69e7842ea8e74f3421654718c364fbaa37c097265551b60458081004d51ae32981af2676036c08993f1030d4d6e2ca935aa8d3163c22e85a2919b258c46654018c82500248bc963122e171aa33d415085d4d662ca9358a7ff18649ff5465869240f2474c8eb11d1501e46f888b085605c41f19406a8c70bbc217546192d2)) (q (ReplayFast.packedGroup 6 0x5ae68aa8f4b050e489ab5bc29522215ad614791f0ad6709d479556b19dd645fc147912ead5f0d4481956ada2623bb41479180ad570d0c82751f3a3e648d413a8f56ad53083c87b56a784760752b52d6a52d4e09f413d8f32ad4f44ec1418ed8ad4b476c88682951dfd5a8e35884f8a01b5a8c806913f06be3f62806c35d06b64032b51d261200e0d9c89956a1ad423b641388f14ad4309ec13a9120ad3f3bfc8e1828722195a7635881d6ad3718e42fa86669077144c40dc6090cb11f8e41d883d0fc6206ab4cc6fb2c095a5e31a8658ad2b18d42a68658ad27039c0728026ad2303f47c9568f927a1b6ab46c045009216cab45c6810d0e1d7ab44c6750ebd5a1e0fc87e30d9a20fab42c08d02455a0e32085b0abcf579c32d56818c825902b3fc73f246559f630a850eaa6354c40d9567b8c420f72b3cc4810a3e13029e2c5f727891c2e38584d4acef37f42499084857f0afc830491587fe1d2c23e84c7122a20b206fd65501bd554e1ee955307b159d6352825081bf037c0d956738c820662b38c08d0106009ab37c2ff211559b62f8865aacd749240818f64acd30fa4225566781c6047ab32c6db2cc7237445256618ba2178425f565f8afe2d3ab1cc0992c7158feb2f963f069e0d2c81f565f9f8a42541b0903aacbb5074a6f550f8c66543ab2dc7d706e959662bf8122acaf0574494565582ba06c2b29c6db00f25946437893caa932074aa4564f8a6a59362638512ac971cf4415550382c2540ab24c07302d950f62a484c708fa50f2a1dc74b1f1d212642496490cce1744a1d56498c421044aa4d549082220e2334c63b0cd1591e03484baac8b13543175643a7a62352b20c3e9033558fe7e483491f793e4607e8f90aa9f11f4aa7563d9e4e09ec8e8563b914221dab1cc6fb0afe12f2b19d6332c7658e48e382911df958ee1388287050a3c0ab1cc27904f63c62b19d633224a3b5c13f910aac6758cc76a828b222158de1388289050a47bab1ac27904fa48aab19c27504e63b72b18c271050e3c420b3c12902cd531e00594c6ac5f0114b16c6b526c958ae006801d029557eeafd8170814f053c05394aeac53011c23c554f80e6553ab13c60b0cb558963eb96239056503432c46c58d8a1b0c2f245a78c66169a4b0c9610cb15886a239308ac3f05440b8561d8256052ab0dd4450cb510e685a84392181586622e85a4ac2f1ef498056158f764c02b09c3db0e2a0f62b08c00d04d9368e0398e109b0b58446d18d4906a23612b08d6111b220d8c6a05611869a0d246ac4da59aba36941a48d94ac1f190c0ce560d84d61a3a46bc8d712d919a62ba8668ac1717f433356098926435a45ac8b5118d581e7498de702063df2b02c4810aca1302b01c5590cb958061f981532bff191421553c781360eec0ad932a88d711ac0a493c692c3258449055fd80e205b2afdd443124a4c3aafcd5670a2957de30186f7097157d6006809e920317ac48055f385e61cfc3bf55f18162009a49ac0b1126957be179810ca70b1c349c255ed827657ae1d38170abd34c3caf3d3ff12415796466888aabc7116431755e1925a221c08655df909a503aaeec4032b99576e3198658abb31d5429355d7a63220aaaeac2f32ba7033408655d18d82206aae7c3fd2b9b03340d455cb903620daae4c717016a09b2986c8d511a24f4c4b3930cab8f1ab4ae2c7070d1d570e422949cab8320741ed55bf8c86067aaded35708c15576067955d0a2556ee37e8810ab73190c31755b78426488aadac071272956ce37c880aab631d643ab868eab5f1abc23a55ad81ca06baad5c48b0bc956a63a0877cab4f116c28155a58d6611c27d2c0cd1f49568e2668502ab434c8432d559f819e3e22acec81d107d566e0ad818cab3312042935597a6421972acac08702b255c2ac9c097030956462bc85008f831f643e0558f8b9e178c0c3558d8d6611daac5c47d2999562630386f9078a2042ac3c6330bd2151c22e9508ab0b0384013550faa1e169aac1c643285e1324ac0c4770d5e1402992c55f264955fe42087db102155f6a0e8658aaf70f1404a8184aaf3055ca0d933b27e155de3ed8836aaeb0cec3e055738dea1a3aab8c607078a062aab7c6b708f155b60ab81aeaad7436482d8203208955a62f1818caacf242c493556582ae0632ab1c5352999558637b84c0a9b30564a6c555f8e7a145428985c32abb185c0d1555b89021622a35c15728d5556648589691055555e360875eaaab05441d38172aaa71efc980552faa5e25a2aa8c63d2669553e0a780cf02de258ea218962aa9b039c0d7554b8c7a0672aa4c5e30361551e0238198aa8b07b43f386d0aa871f7c40855418fca106441f553f882e54f640e8838aa77242c44b53e382764f8aa9cc4bf0bbe2042489c91302d954de30a8824aa6b186441353ffa68e502c986d3ff2619198e2fa8662aa67133c3a78526aa630f6c1ec88212751246e48d893aaa5f242c289552d807e027aa95c0b12699258e44a890912c5516e2f6945aaa531c3c29184d4aa4f0e841ce5525890214a2a91c151074e05d2a90c4cd09f9547e23e851091ef1b6447b893aaa3b010c239551b8d5a1cc2a8cc4cb0c5d545e2ff884b0cd54cf631e933c82bf05940af55158bfe5122370c6e10b45544e04c86030dfa532aa88c5a52a1f1b7c491865a922b5184287490188ba) (q (ReplayFast.packedGroup 6 0x482cbcd979323320d641b1914aa4170c5415a5199a52a4b241ae91589ea30fa422a8e850d1619e43e695c30d0e0094340801b012a0c6c98f844d067e21343ae81f9033a190cbcb91991ea2482c1a392951e725e74948520ba41649a4933876d1481466634084551d0a1a2c33c87cd2b861a1c3ae92a724f20d648cc925d24be4824160876d13b54a9e1a68341254d3d4622a92bb1ea25e74964527988aa49e479a979d25114a9e22a8e850d1619e43e692b5254e3d14bcec4e114395e6e4e68a1d0e3a2902bc9d2b522fe0d54964579188aa1164321857909f95b1e2fc9682a20b190cbc94e858c825b1a4e7c5f50c7216c24e2c4590d0e115c340856b2f21270e4e189cf0e7a2712712ce851c4a083c10d9104af3315dc27e55c38786181cae157978d0e19e439786430e625e561f6819caf27115422c8502a5cb4b8c920876d25c95e463ae8526af1f15cc27e578da01a405c1a18fe2aef71d742975773847607627dac73d019e3ed28dcd17714861d2c4ed51778e821cf44f04e859d0a46e410091769c5715fcbbd492b9c565dcc4959101042638cabc5c3491c595e2622a84570c0a12fabc3d68b2aed5e1641397838b8a0692bc0c31d0df20952bbfc071260d5df618e844c942b071c932829304f1281e50a85350a8e281a50aca150a762812b63c5fb2d8d5dee22a8457012e181425d57778ada5ddabbccf171e8609dc780577788b2115caec57758afe0272bb9ce2b1caa44ac1009190abef115422b95f6aee317e4bb7c6410b655db62fc85b2a52f181c2cb84570fbe056c2f2515b878650828a6cfc506a23ef289ed13d22b645341a49296a2b70d0c1a0915aa27b44f492f835524d15dae4fa845d13ed28b650f8a1308ba28b2bb4c0dd09a214a2bb3c8412aed5d96b72872f0e1220dabb1c565276d5d8631c85b2aebf16bc23b55738dd655cab86c63d2e194fde305861927ed35d6005800d01e5357e4ee89df0d1d35465e6874b178534e60688b5a995b204c25c4c9f838a070c1ef491f8372247a64ecc9f1a7235441078c9c993f357c64f82031959357e100821b1abd328e6ba8ca2aebb19f4136575b885e4f344154d658c8a10ba6a4d491261d34f602c811a99a3359413d8ce6998f1b1c0f94cbf9a7a331c6688285197d34f6bad8d3d05163522badc287052235b2ba7c6ab048601040ec4237846e5d3abacc079114721bc4515757852a343abaac5db0ca219342e588530f46203aba9c6510c9a1e9c429574d8ca219343ce88529aeb35d465682131aa135d610a974c994734f4651821b1ae95d460678ce8ae9f1b1c02c81f6ae9b088464e574b97c2311c3a58c34ae931cf45f757478e9631eaba2c6cd03e55d0e02f81f08e431c043904bcf87f610045e75741807e0282b96c05903e933be02c81f096df1b1c0fa4b1996322dba648c64f0c9a03d40818107192233bc3cb972c963b03dc05f4b17962e2c741fe8b7a962f100c1ff8b169633193c32980d1019a2c62b9fc48d0b055ceeb9d88a2ae7b1944329841aae7721e405f572580a25c92b9cc23100b25cde36681f4ae6b01440f4573381ea03bab98c0b101e55cbe02a80f2ae5b12dc2c5572b8e0a098ab94c7712e4f1aec36d405380a60b5cb92c6bf03cd5c8e3b396e4ae431af40f3571f8f1e1d825cbc5430a9e2e5ab8ec65d0cbe18242dc8510abb717a4aed4b6f8c9e194c58a80cf16dd5c6e26d8b8cae331b6cb8bc8dd115d5c5632786512e271d9c3b057118d9a4de2b87c0b100be03cab86c6010ccd5c2e303881086e70d5c1ad915c86e30dcc2e28370ae13085410d8e4cae0f180c30380a2ae0b05e40b35703806e11849ab80c0ae0300bc97f56ff8d620a8439b56fd8e1a0a749d456fb8d3e5be49a88720accb1aec34c96652df150e638386cd0f0e50e2b7cc03525fd5bde2579362adeb1c1415d830b116a098ab79c8f510e1401eb79900706c244cab79c34b06923f6ab78c60128915bbe3a58828addb11f429d8510add71d042a0851298af315c627853b18cd5ba6b74835b068a44eab74d14b069e4972624c54d18915b9e29b853d189931262a085531891315e29a854718ad5b96383872eadc73f4c827835b21655b8602b81792d6d5b7e3a984870a4d11be31f84c90abe1ca423784faadbb039405b56db896a1aa40218476a97f180ca5f56d98d4a1ab440456d78bde14ec32c56d58bde197ab69c96912d6242c990850f0b721962b68c73d287a1f5caac56cf828a59cab66cf19224a0a5491556cb80861aa425a8474ad931c3435882a10e654396875908d0eee4392b63c1450b655b16b6291492202082c71056c5ad8a07fc10b8e32ad8b39b410091a2ad532544493444b8642112a715ce2b042a08241108e149c575aa410d82031c555b0eb6196c524595aa6b548e16ad8b44c41488f28ad875b0c8af82871ea55b0e142828b1dd95b06b6091571e9a0a1c91456c1ad823c841428ee4ad830a44145912aa337382c82e8201208d38b68cd821b040638b28cdd19b04023982b5bc03f0145427681d90550406427293fced10522413a932d26524fe3c0c13e8edca4ff0a0cb5b52659e9e456413d91ee84f309e413f8291223109e678682791dcd3cbe9328f2f052e49fa01ec2030412449201cc039007a00d475456bf8aa6151c50c54f38bd253cab5ec88712595aee75c82791d69) (ReplayFast.packedGroup 6 0x560e2b09582b173384c827820120c962de93880dd264d62d60a983f3035162cea0a930ead535aa43bf58b1840e5c9220fc41f08464202862d0e110664312c57d25f216962b60e281c307b162ae02297f6b1530fdca1158a78e5a0c6415a58a580be07daa41c15307fa520ac51c6af0d5a16c2c1fd83f18696286487889b0345308e357873097af308c2018bd6ac9b14d406b964cb13f19f4398589d87d2583ac4dc71b2ef20a0c14791c4a9f711f4a7d53b980c24ee2c4cc79d0e69625e302857309815606ac084fcb08f611c17782f11571611ec238a84b12b0b8c17d8a84b1271c74845547787e6054ca3b5891b1220bc41818b70b1232fdc1748baca6934d24086588f97de033c542588d85c62b7ac45c4c90ac21402be1c8e9085929c6183842c91932324be197c114e16226a498430b10f02640915885829a0e72a1ad4350349562e299958ab107119c74258818ba618bac3fc4670bee4e7404284baae1318ec2ae970929f961f6178842caba70bbcae9587b8aba1992c3cc72d0a0161de1fb83f317a961d63bf95070a2961ce0a781a2b0e30fdc5fd546387ee518a433c86711cd61be180842ea9f314d4a7c586d81365a62c35c7e5082a5672c17c6af08e14cb618c982ea4e312042b3979ea2c7056c04d83bb265940869389021069e458ac34c85b10ed619e17e97b0b0cb24ac5b4471787c6054cbde44d58e2e1352c31c4c30c5d618639d959cb0bf0fac0cd585d86ca42c2c2dc63d2f95616638e8a7aa87f17d4a1f539d88ae4e725dac2fb1769615e17e83e5086161160a79844b0ab2204086585387fa2f8ac28c2690561613e194908ab09b02f47b7584b82624d62c24c87510d5611e1838bf6b08b51d45fd584391c610bac20c883021913a62a880bd0e3a13a2c1fd7c717c160f62b58738a6834d044af48a7923e01444534bf587f62fd2a3ac2ef28e960ee18c82b097eb0fdc5fa5839920e145abe3c53701ae5f1ac1bc1230a3e0462c1ac34f1e55401e803914324b20d3c80858338f36048ac09c6733025134622c84d127e1606e126894b04ad5dee34084570d0e1164bbd57f18a5e1e3c2944c13b0365fc4609583182b60e72c17c0972cb12b466ae8d0b069e3652526cad100ea2932c16c4af095a095cab7c0492add4d8e239847126c6010c3548256b05701cc7095829808a4dfac13c1f103e6018c9975825895e4e1c23a58238e3a0bfc05e8f22b04310dc866581f837e070c155581d8692453ac0dc40308022f4a275c1c5067207ba273c4e70c1213aaa74c4ad29d1606640e83dcb02f0334179810ab02b1c3439758138cfa1cbac08c04502955a4670996912121603e2e785d1073160360678510b017015404e5809a15e3f3c0b58e0cb00f4a641b0914eafb3093cbec8256add35ba480a8fe10686402ac02c5cb0c5d600e33b86850e5d600626385350e965ffeb69882aaffb121426056978a6a5a5abfdc6b126c9561606e9584aff309a41ee55cda68e5732bfbc6b526fd5fd63cd811eafaf19049add35b2fad5fce9a38592afe30ff45fa57ef891214babf6c6410c5d5fae1908444a723193c2409390ad1f151c57f445388a65a3abf4c3ed032d5f9e603807315115f96393868eafc7173c28257e18f861b82befc14f2b99529eabc94a6ac430544b1057dd81c606baaadc4bf2ab612f2bedc6af2c5123ae496854f11d51b862a3845d0dc21962becc05903f15f5e9b185b6953b151c54e57618bf65d82bead3f7104d5f4e31a966cafa35114b3657cf8c32069abe6c303060e29cabe5c3eb03395f263a097c72a0e1df2be3c7412c995f16005800d01d151d606683f728ea06a2be1c8c905f62da2be0c30305fa2da2bdfc3e505f610c2bdec3fb27a218649fa57bb8282052401357b989c248da481c90312a95ede8969591239d36fe6bb8db90ee236fabdac4570b2e1792bd9c5952c55591600e859b2c895ec638e877caf5f3a142fd94ff2ec153662e894d8af5b4aa495b84e11e8d47de79385a11d4147268e4828f04ea47da8e4d23b05064722bd5c155025d5ea60ac8066af4f18840cc57a589a202dabd1cead1d360a2475057a1838a07041cd56b584ea5ad271bc5cd1c6d5e7e26084bb15571aa423c407f8aa2153429b8aaa80fb01f4000807eaf3b20aca30964caf2f056c04a9793877606324d1c9a3134a009abc0c9af1362009abb0c14526b154962b39524aebf17f42b18664ae13173433257058e7a14dc3be56ff8ad619942e881aeac3318dcb0c4c9181f23242b7dc2952df54a9e30f92a6addb0f04bc04bcf88062f3a62bcc4918ad5b9e2a096e6ac6b0864b8454b38fae52caa79c63329e5573e38696fe86e70d7c1b95549882e5522ac8c2712c69164e0a995ce88ff190cac841278b26049a229c45308fd254e1d38952a4d3194493456dd8d665d7ab53c0572e0959f626896dcaa430104b5341cf8c8654820dbc1b7039d119601b84648f7b1ef4342867f0ebe1efc41f55098bd218cca84492982ae24a2af7c5f52ec154a639e967d105150a632b8553124e25443c053918b2a4e42964c53b08fa143a95dc62f254f02cca9448fd898e23f2948c0732bdd49e626396eca4d3165c22b860724cf1f6c2f2525fa852107c210907e9ea30fa47a8920b86424666426844c9ea30fa4b078f5108aa3a14009867926fe1a2c3e686870e5e)))) (q (q (ReplayFast.packedGroup 6 0x118212fc25f26ce0792cbed38105620752c3cd3212bb56076c0e924f0ede4922c0ec7730ee24b9ab66d4d52c314a668468833212149ae32184c90abe61e2930c04f005603dc03c515d8d261af424a87750db53b7634b891f08c223bc45445bdad9a3b7224dc5bd0b86126a89fd15d227e49ac1aa9260a2bb60748ae8343253160761a0981cb2f706342eb85dd0c5d34966918d250c5d65e632995e29b27643c6c959778286065acbac90728164f4acb9c3b728f50b760f082dc8cd717fc33559718c0e2032cb7d76d0f993f7e02081da807300e47ef8e9b00763b827efc033006e3f7acb6d1232292082487d4fdb9fb60d4c8a756cdb2da5b3414282871e9d5b36cb68f2305225b32cb6c293052a0a2478c4eddb2da3b7476b82972d993b761468edcb2db44b4773828b22b1653699795aa86ef1f5c1bb53b78ab64edac50c6350a9e1972287c94d12aa241c990865d0cbe18242dc850ea06740cc95c835b23095bfe2ca96fea72353049c896ff8b321f32a11c3f1284555f62a7957d0b2554de1f4819ca7a7145428985c12a6d222607196ff0c3e14a40d5c5e1035d03c6078882712ce25ac44493d30c2606aa078c6190c2203c40d5575b8e960fe4177975aa8c3150caae8921329a6282416c1a9034e170c2e286170c32145ca30882cb2d7150cc9d883b32d32484c6b51ad87fe07848d64837903a20dacafc38132bd659e22888a9115a23bc42b886f08c202e403c596580561a4c270996389261182cb0c2a12ff5657e11481f0aefb017403085e5030617e4a635597ab2e52ca80bc3c12ef94046808901706c63f6acaec5812a2d656e2ff88430ccd65663ed88412b11655e39e908cb2ab0ec421559538e1a4ea2ca8c18d088a016411881f4b2570fecc95593982b61f7cc9c594f8746109ac9cc3bf2f4164aea0593473271635e0d481a70b7a635aaaec907268e557241dc8971076242c2dc8514b143197432f860931415dfe1fd85432a7753dc490953aa68b1f2c2fc93448b4f17a42d345a38bd2168aabac7e12ae958662f59618922b1f5c48a5405b15a5012282c5051021308e61184fcac8f0eccbbf481b8bde206a2fbc46708d64f142fb81cf026205049ce964702dd206e2aa80cf103564863dd87ccaf9f100cbe758ff88061cfcc9558538d9a4ebac06c15331fd543ec54950f08595f3e9a397cf324154ee067854330a6197c30686090b72069ca9d980cb14316f4c5057cf819a5f3aca6c60d0cb9628606798a10a25652e1fb82ef019a0b72ca4c2ff1771651e1d1842e9f4b0c1c7d259458bd2543e1ab83592a1d650ebe1892cb2834ffcc8e481b88fa206ac9fc6ef101d64f6b6d804308ee1acc40753e187f64f82c9dc54329ed64e60d381a90c3216fac9bc5552da964d61d78430b0a7150c32e94f7124156fe1f595be98072f3cc298c02b2670e8cbde545581ae5152c98c3b1074e3002c97c5ef2c030e8cb00592d8df22042c95c9212f074d1ca05882910561864bc159298d6a1f32c93c3fb11be239c322940b2642589c2df59258daa50a2c91c2b127020aaac90d40b268e100c2df95dc9dbb0a3c76e591f8fba2042c8ec9210cb950762c9941d0cb9646e0959810b23355cc12b4a6d94da01cc5c759178d5613e2a22d44502dd645609d8c84a88f04eca23591387920e72c88c6ad0f9913ae19d84eab21f166c2cc833eb21b0ea4217590b90561704a94549d90821f6ca4e880932131be41e3590790824e3ac76c0d731d964163e18956b20317c41d59600b19b1fcc2f257f39116510c9a3892532011446ab3851092b75fccaed43ad875a256a60dcc1b319a307a60dc553183563e603898f8b2074c849e99901acda1834a57531b8be2053c20087d72bce4fdc306931ab1ff1f5c98d58fd8dee12f2acbd59712d563ee3fa8256a72b01dc9ca58f9875a05d2c7bc4032ddd53de4839347019e06a40d385c329ed63d60a781a8b103193c264855f310253f2c79d4150cbd63c61a09280b1df4aa424992b28de3034c3a394ec8dcb1bc437258ed87ee06a2372c6e50d1d578e2cb95e2b1d7156432f58e98a0613fc264858ab1cf447c8c082831dd9639619c97aaadbf0b1c0d445a38c66168a237c5950c9e13242af96df08dd51f6327947cb1c7035c55754e78aaa01cca73555f819e557a16dc2f3019a100c39f82dab1c3164c5fd58df8e761df2c6ec6db08c2636e477893aaabb033caae58d985fe5ec2c31c0cd0e825576aae85c30a294a4606692909037225c9a3890b1242206c28857f3afe62482a2ac83710721cec1f7883b034e183430b86592ace144a237c46f30c54c962af84c92dbe193c240953328aa1ca42349324a8ab1a3c2619454b1af183432c41a38346557430698d5920e634e49094de9077225c9a3890b124220eaaecc4c90abe5762964c615259163362a998cc9cff39fc8b582012361306e2a08c1ab1a31d2c5ef58cf890e1792aacc73d2ab25332c00c635300155a60a281848b9f173cab458cd8a7630cac65c6af08f116de0ea9373029216dac60d8c1216563261fb8bf8adbb01a412a41eb808e5b72033c1eb00cd631e14a908ab18b239c99096d4b17f154cc5f58c38aa6197ac60d091084a4302c5fc9212da9029e053949b0c1a5f42a7fc42520f916ce2d994ff0b6962f623e96d51242241cab155a1ab42239ac5dc04503a9) (q (ReplayFast.packedGroup 6 0x8e44055a5fa1c6696624990d2a6b709bc320935b09f21adcb635a57b4ae41d413f90bcb4af0a5c141906cafaf09bcd278fc334ba1ac4d2c84f9005201240209a5704ea3f048378dfb0206695483c85a12fae2ac2d2ac6b112921cd439b81fb0ece1a143e686f90b3a69548395a579f866974d2c8041009200a4d2786b104de3b146e69a571d9e252439a873703f61d9c34287cd0df21674d2a8ec8b4af3f0cd2e9a59008237340248ec504de693c35884f91d321684b4e9a5f15620bec17f81091d8e695c61d83c106be3afad2fc7c30d6213e4beb5a5db4ba3ae41388eb4b4bb0a1c13a9036b4b709cc75c5a5984de5fecd275a578f363b427e1da4f20ce3aec137827b20721ac427c8fc300661cd439b9a57211e1a149b2969d001e0d4c1af907d20fe0ef419f5a578d0a1d9c4a4962d0f9a07ec02480410df216748428dfd2112695634b849308c6636ec6d866cb4a71a1439b45a989f258b43e6996f0b525a32d28c48d013d693ed259a4db49a0a3c1419066b49b41d413a908ab4973aec76582771d71692604a9a38a88f17b40a883ab288e4c3ac86c3013219691e1778dfcb48b0fecbc157afaf5e11ca9e9c89b12da225c48580cf0e7a4f4aa9cc6032a7154b6a968198b45b68b4b0c5a43aa061792d20c0810116190c2bc94cf33e25602d1cc607347168fe18d80950231542e3a5950ab47b1d2cd1dd9272bb566c630a99b0b4730f140c654378fb650dad1bc2ef085968d630387db108225644045a3383c24192c62d8c5085d68c631e8157035e553407293f1033168be1e69978b45b2444483958ab457210cd14c7db2a79689e18a8444b44b524c0b65a238fb654fad10c6fd3419687e180810cb43b14fca8f5a1b8fb6210ca9f5591909e5642d0cc54b1d8d069e20181a6b42f0fe4c005a1588ba48dad09c5ff0cc9610ea219842b04b5d843fc9824910b221447354c18c065302b69c6350a6a5b4abcac6432f2968460aa9420a9b353640c65a0f8c8655e40cc5a0d8c061302d05c51f0ec1682632197cab40f1ad4c1483d92cf61eec9b9996eb32b59ec0ce5963838a07041ca57178d2e658a9a5c81d082e0f7273fc6bf0e0a0b34cca492fa6ea22cc9a5866f125d071e0e390ff041e39fa0e3c1c7043639fa8fac1e72e2e1b62747ce8f25ee124c9704e43a3ea124c72151658436124c8b259af8e7e66bcc545a058d4a1cbad01c9590f5168063ef83bf0c0e529440686a7324167fec87930133fb1efc31759fb81364caacfcc2eb05b955360ac954ca62f11742f586370cb2561c492813111f64c5aa54d4a90cb567de1a19288b3eb0fac19459f3899a03b2ba0c15b073a06340c480592e8167c626693f0b3df0bec4be48c991922ee4548ca91170e0bfc5324a9185ee0be454859eda0fe0d1c83e59eb816603b29abcebb01ee37f2063d357018d67a62499702b3cf05649b459e3b3c640e2cf2c2832215627e339989eb3c7419c13d8ebab3c3129c02d848ab3bf1e9c1944bc18e7e1d2c5e055918bfe199a8acc63b26691b0e9f48bb889431b0c36284a10bf211da888d1112c6e56448e35111a24a456413b9110b00f1e344ac5011842e082c87e4943a022250cc0359dd86c644cacedc34d227d496692c834706ba44d292cd14306a24962cecc23d26bd675e2039300b3ab5fe401355bb8c0e0f14add59d3805a1a5424985a108c66746c6d86dcb39705fcce559cf87a64d02ccbc239332d67361519520b39700fc122811130154e2e9c59826b3931a7c14a96f8aa5f1d2c068952f1049671e483940b299a170441259c587721f7c1cc59c382b60e62c3dc63b30f567061db9458b37f102422459bd8a9a1972cddc6730d8e66e63e6880eb36f0e94a41485184662dba334c8510cd166d60fa8059263d5b4e3a584c72da65bbacd9d5a1085965562f8865b125a23a4caa59b18b82145acd7d78311bd66b6a8c868eb35701940fa442787e2109c9e7987e92b3256440c9766b35318f4cad59a7878a4ec2cd2c8432e19668e3009376b24f65d4490489391be649c449940b2a6b16eca9a58f388264f2ac57c163036161761d593f2a9570ec42f898f30855497e1fd9783295522661d1889929c12bf6352880a883f62bc92f841f214920f63ed883c953320cc3b04a6d94da3f2485f835f214929b65368fc706b23f42536c35730b929365268a6d00ee01c454c4a4d949a2bf2cd0c6a908ed667e26d849108c166762218324b3370d3c1a9904ca7170e1c9c559998cfa1bfaccbc2a303ad0b1e39684fe83ef1b3c0fb80630bc90afe163908d057e3e3a163d997058e0b5c82959979efa0b047bd526581f63aea13cd26504f20a5c1408ed4914700c4451807890ff02bc9de80d910fe22eaccac1e7000a098ab0fc3ab2c3d61fe06b81530351517e2f9945e88d715cc23593c508ce073c0a0987f2f755b3636f96cc9227244cb0c48898ad62222c12d7611d0a1acc0a286410bf60614c128738ad030514b405993b3260d6c1a79262b32740641a1900eb32308041099196b31f3f4c1a790a2b31b6624aad858cb31739dc24992bcb313180c2ff858c97bf6624180830517bd662654183031501661e00b801d01d966163b8877725f566060069980aab314dcaac59838e7a65d2cc0c0b13245228e45181b6b2ff4dcc9bf86ab097d5af6b5e810aade71a5c249807d2de6) (ReplayFast.packedGroup 6 0x18f4baf960b267a63e45dc83070c7a19942988bc3329a2edccab8b21029e033c0d4995b27a62f32cabcbc30ece4fbc5e6971f0652655aca6c3070c7a0eac21788df2816656c5e6873d0fae20aac7cc63d2c162ee4c6a8843179963561fc8bb2b0ab51cc4144bc1928a2f22283c50717821d045e549138762244aa69c3b129a551362f9944c92c7033c29f847d029e258ca2f568dad1a58b2b9ac1c1037e093ab8dc3a3084d4df69be994cae331f7c2f2418f831e0f8282ed05d043240d240dc0cf103664eccb457178fba1f643d995c70f61590e32785e4875b05441d655dd8262065aa32d09328ca4292ae8c3b115ad55f631a957cab6b00c4b8b549f8bf2204228ac07308fa034429f810d293e1452aaed1a3042a4632a41d0111c61504e1fe987e907b1f6c41e95d110714e6603b9412a5331944ba298270c5655da839c03f029541be0238472922704ec489506983be0dda7e1c5f11d8b0544c7c446f8c7e11ba74cc151075a590caee4d3da906590c2c948f3830605ec2f24869ae8606ca42ac54f2b691f4e067955d30a916de4a485b68daf04c4b0f4671827668b2307d8d52b15171e35287830e611646027849300f2594433644538d2e123c3b7845308c1144e38387892a3501ee74c886905063ad403d886905063ae476243358d761b6c49c9375059a247a09ac35f209901ee74c813500f621a41418ec910d20a0c38d826f33b2692a03dd06f10d20a0c13b8e9900f6124c75a8ebb339a3732085c5fb0b6101ee434828304ee3aec085906f10d20cd4141826f00f60754ce681d70016373433981f51d6e0b3e107906880f7116c141871b04de01ec16784ff1d8610cc1918579064901ee12d82830e0609dc0dd826f059e3b0c2198323064a144c75b86bd05960b3474981111b9a00c4107807a8a270b3c76185131d260b4c76686cd0f2634f40fa45138da6116cba18111022a0e046e684bd1d8e144c75f42cf85920b441678eb71d9a5c44749451384465c6a26cc7a7209d114e479893d0dad042e43482831d32042c0188eb508a60a0c11d8dcc88a70a0c13b8eba82173a6443482770506042c75d8eb50d7a114a085c869050609dc75d810b10d20a0c19a8453844e3ada19ace99026b21a41418eb4821707ec09a906910d20a0c13b8e991b9a042c75d413583f61a7443482830e0609dc0dd8e9904b60b2c16682c900f6373409a86db127623bc23084d702163f0a09ac7670eea042c093cf7d211a420c84392993415042e11d8eb480f71a74228805120e624e449d893d26ea19c442a88ef10de5cd42c8999f2e2e118c03d807902a20cd43e9871d09b217b409a810b1102220c48381270a26183c22985c6a0e71a7436e506f8e36695a834c6bd092600c434e8edd123e1c74b8c503784de07527e0c03b27313ae6137871090d33a6481b826f10d21c4483748698e363a6481b9a4d34de3f0411c8dfb08b621a483c9a6534aa3ae27e0da6f1d3240dc1378fc133b241ca7e0ce99206e09bcc5d9a4d1bf63a6481b826f26a641bc7e08eb932ca23b49ba81d5001e25240eb90790cee69941a99069067e0dac1bd905103d3014435e820f03d16996d328fc0b4df1c6cd275a4d8e366934d275a6d84de69ae02081d4b49b3a6481b945384de548274cc27d052a3ae2119c23328a521a613789492c5e58b40fd80290092010474c9a4d34de6764113823934d641d47e790d334be438cc04905f037602b422886bd00a201ec434937510aa5cd4092836b03ba427ad35c2831f8241bc839906b20a2124ccb2816b00a223d4438807a9d3307ec1378e9934963b2c7628dcd33b2089c11c869d1d923adc75f84930d7a01440b5807b10d621c447788dd08c21c7436d5a57b4ae3b0475c82811d95674622e8e06a3eb1af48fa406bafae09bc0359a6b04f66742035c06b2fae09bcd36952134df38341418dfab4db01acbeb826f0d625dccc4c8e12aee70104bb95a6bafae40dc137828334d5699e34286ad0f9a19049b7406bafae09bc0359a67050609ecd35d0493132413ad34c5df1011699e03597d704de40dcce8c29520ea626483d54bf89ba041454b535b90121f7c3ec833e97332e6481b829120d92e6613f827b207d01ae137806b34ae5a8c0cb806bb3a24d6cab797d704de695403586b1332e2e64c4c99d910152e663588737160b1a143e6406b850655bc015806904de434c03586b5332e67644a4980921c6697c0fd82270d2e417c35e80510dba594403d406b85063f3cab790d300d243b403585a10d562ac4d3480bd297e59843018239030e2e640388b04b4ab09bcd2a59d1a6b655bcbeb826f33a2695627c86910d62699ace8da6f20d64d6cab7906f005601a4beb826f1f8206140b599d134aa69b483c59d1aade41bc83a9a6b0d3a67644a481fb044e6742d37da6f2fae09bc11c843d064569bed2b930384de5a8c0cb406b88a202b40dd802b00d2168455880bd2606065c47a9997030a2c140358133001169b62d08ab1017a2c12d35c069030a41d47e0907920d641bc0b584e10b422c12d34d0ed21a6697c7e785a1189602f45585a6784de6764015804503aa07ec11399d10506438c8699a5f20be1af402886dd127624f4477886f08c202f403c59d1a0ea41cc837905132ca124c35e99d0b4cb0d7c835535ba6b6698e35a826f0bf24d94320968cb4c3))) (q (ReplayFast.packedGroup 6 0x68ea3f0c3ff3001199e4b4890b2b1519160a880730be60eac2fbd84302e9139618383f502665212208c14f0ccd0cbe0398912846307fc90e41a58fbe0ef427240d9b41643ca036c41101b22ee41188ad70be201b45db8bb310b22f2417881a51642243c32f892d11d24d3c1d88856834b08c456b80d9177221645e48bb30be2053c1fb8645076262a206cc06d176e103459093df179a036453d81a501b229ec1188ad700da2edc2068b21029e17c44e4888b12425f4c987865f326e2efc5e285310bee2ef206cc23100da2edc20693df179a0ee41f4840716422b5cc4e97eb177e2ecc5e498ff2fa501b63f080d9178e0cbc590823115ae0e9c03647e1865e2c841188ad701b22f1c98d8bcd07e64f7c5dc432f865e104606c8bc6865f0cbc2088bcd07fe2eca208c8c317722114aa4432f91862ee419787d7179a104442290cc865f08c456b83a702a2230c5dc85f10fc22f24487865f124223341ba832f08120fa4a3c95368fc308c456b83a702a2230c5dc85f1108e2f343f0865f12422334a058375104e0cbc40a840907d20f6a423c411108e43323f0c23115ae0e9c0a888c3177217c44e689c90fc229eca73854f0a862ef45df8bc30c864c92487c5590a9a15042a98a7b177e2f0ca2b8bbc918708c456b885917920e9c2f88bb32846238c47394432642587c98781312ce62f123f0cbb30fae0ffc5d9989d081206cc5df80e330022f0a118c23116421f844948bb88fc31f845db915b121e29ec06c8bc7261e24b447489cb179a0fd446149cb846252d459048c397660bbcca347e184622c849e5823108262c821b8c7e106760e62118d15b01b22f1c4878a7b261e24849a389cb22b616740ad8371076e670420386070fbe671498f839d0676016411899bb03e90dc68ad80d9178e243c53d930f125a24841b888c31765456eb678bc497830c04c9a490f81b22f1c5e08bbd121e2ee41e196cf178a456cc4e8bbea2b718cc2f785472fc24c5a5e0c90f17720f0c06c8bc7121e2ee4302809726522edc8ad813113925b3c5e286330bd24a645e08b21139a173ca6c98b71786577c5e485412bb6248c36f85a70f86570caf38bcca6530edcacd515b812e243c8ad8bb8a533025c4878bb90286456e1e181849783243c5dc8157139a2724abc915a921f03645e389cd1392243c5e68bc11642055cd0798f32fba2ecc5df8bb7178635463eb9a169783243c5e68bc101b22f1c4e689c92d9e2f1431985e92bce2edc0ad83bf27b24c7ca37813134822ef4ac38bbe921f243c5e0c0d9178e5b3c5e285e917922ecc1788bc1179a52d459083f7261e24b4474950e97832ecc5e489cd13925b3c5e280d9178e1cfc53b8b2102ae06bca539a0f2fba032c62b9a3b178529ded229402939729dc5db49c782a64c341bb490f90b22b5c303884132b22da49c78bb717664a64d19485981b22f1c1d888590fb62104487806d2a7e2c82487c3ef2a79216642c8bb290fb05442f8865f2956248449288cd28860dd41a5961e90b32f341d88857176e0fd43eb815101b22f1c2f8885914f60bbca73975b085e2ef45e188e30c061bdcb02944300d2548a42ccbcd01b22f1c1d88857176e4c6c590815107ea1f5c0b4841d10b25f742b680e30ba217842f196670a5a0c7c3c6879127f521665e685f117863544c00882b177e502c321940690af2ecc5e680d9178e0fe49fe806d1641199e1d8947489cb17fc425992c86e32f340d2d7cf1765049e2a28bc081b3036453d93e9024e2ee206cc5070bfe6574a248bc9177e18f49bb995b0ad62f345e180d90e7a50f423e96d12ab2243c4858bb70b8a226c4b488290c324ff40d28b20824f049caa88bc8824f03d420e85ff0ece0c1c9bb863d06e2656c3338b21179a03645e4853114f62ecccef80cd0e7e049a1b8ca7b0c7a4cd45e4830732b62f3406c85ff0cca14c4283848d0cce10744e689c91766677c39f8127211a032cb8f81af3462058456b952d289d04cea0589070e7a1514c8540d987de68ac5e693eb109e63545dc406d8be2029c09d8bc50c82053cbf9817500d204cc09895d10bf25db4b46845b06e201b45b480d91772139453d945f177a4f145df98a1124257345d944e5863663ecb7140d98be2053cbf9817500d219149e9842f22a20b7cc7d406d8c8217c40a797f302ea029c01681310c8a272c4e3807100ee01b45de93c5177e18d4be9892112464d1c47f81a50352185c0c9885710b2590443e8877177202fc21784e505d214d406c43718be2029c09d8bc50bf2053cbf9817500d204cc01681313206235432289cb138e1ff41b88b6900e201dc0368a7b177a4f14a658bbf178618d4be985351242248c9a388ff034a4ca40c993db017d0dc61e083bd17722edc215842f06960b7ca868370aba304c409d8bc52a4f17e49ac53d3829e17c4bf9949b0c8a0d8421548c3918623a444d8bb905de1f9420a986b0e764d3c59080cd07ee652c0d4842f03be0534a93534f882a2ee44e4934f07c610c49e595d094ef164c5d946c3813668e2283ca77177a4f4c4a28bc90d86668c31e975f267a2514cd2970d060e10742838bc297830fec5e053d3a67a29ea5e0c73d27a6033c4164a77977a2b5c5e093e914ed141e5d9971f0652141c8464a77a67a1d9ca5d87352c1629dc5dc985931f30bc45d95859b0b21d9cc27560b8bfa) (q (ReplayFast.packedGroup 6 0x4fdc32f99032fe62484491892512d664ac9f088ff11f65f5406a850d0a1618340c887d113aa25c44eb932b09c601bc24b845f0de126de50f969712df24849a398ed13c1034e0a780d3143e284c4e0863500ee0ed498340d3829e17c4227858b0e8e1d0c1fd93f70cbe640cbf98921124624944b5992b27c223fc47d97d501aa034c286850b0c1a06443e88f8d137226dc4b784e3265601bca76845f092d3e361da817500ee275270bc21f0432385a4d1cce9134626d6500858b13a5268e67489a31336162c4c449a399d24d3c4d18a1f14265b5449089072c1249e24d1c6070b165e5c94b83bf136a0ebc68e444ba7be4d3c7c785ef109a0c844d186352d2e2484483927901ae112c1f4844d07862622225c84d07d2112c80b8407136a4e544e849a39346287a7c2cf8d1f6617bcc5e89a31f093ece9a78ce91f1f284c2c589d49f1b4d3c7c6460fa69e281c511873b0c1e3e364d598bd1351183e9a7860f140a17bc5038a230d0e1a047c288230ec93e1650f87db103a275c4209454931b5b54d2289208c1f4d3c5038a230d0e1a0430793df0ec9183e39d934f1f0a115431a8e850c825db40988f8d13e2183c4c64f8d8c6a3e344908925120e510cac59563131e16e41d8949a9f1b537c4cc4f858ece3e1448389212d2e576c2f7900c9f0b1cec9a7958b2c9a27524cec5ef2b16241ca86450f8346288c4c1850f133a3e1439d8a2328c226c27c2c5430d0e1a2c3408679136233a45238f7b8b16357a674c7db108220da4d1c58b13ad26863a589a0933b2674511898313461f6c2a189b12a7651841f798609347195451185431345267632a8589003600840758a2313061a1c34093df0eb654dc2a191b91f65143e4ce89ff0346143c51186870d161a0433c8a47143a584c4f68d511abd138e47b86970d26138a4d1ca4710a6453c520450f9446260c2a1865508aa115c9ef87db2e024d44a198589148227fc50e89990e760c1c2f895f90a1e1dfc50886d30c0612e24cfc603097d2676010801b1f19162e06b874b080620ec41641a383465b8c4c141a38b16068a40dc74b133d162e00d96e3004254c40758a230a86195400980250d0254dc6748f89252e07e47bd8f8f0bc6206c93489a303c226741e294a71f02162c1b794a132b2106c7c252699446206ca9b801b2dc6008407586810d0e49a4adc8765287627ba934c54307fa54ea40dd5371342274440d95b913c1206e2a1840132d6206c39e89d52bee276a7c7ca232a6254dc00d96e3004203ac3408ce9252e07e47bd86070d0e49a43b297b51f1e45dcacf85430e960b544d98a43103657dc509559f934227442a18f930fe23e041b7953aaa6f033cafd5531adc65af20d1c9991446150c22a80250be2068caac86432b7265e440a95370bf216c4b868fc1274e04c4a98865f1242567ca058a1313ca50244f8553187d21024bca9530ab3f2494a21944d02a227b2a9bc1a32dc6006c0108a112c16288c23e8647326e56e432185f12a6e27b4492944312420544a2f959f0756163c4fb559f82a20eac48b87d714015566afb86870cf25b5a7c6c409138703b40d9499f8e7a276a0d1c01b2dc600840758a230a86195400981a3013e68244cf858b2b3e26c24cfc543133e033caac8de6933f26a44cf80731c12384c42687a7134e0bec6fe41a38d0e56e4afb864300365b8c01080eb1446004c22c85970cf268244d880cf03465d444e1862f0e623e3403d83d31f060a4c9b28f78abef15c4afb552987ea54a2b8fd34f13b5069e06b81a6ae1b18fcbb657018fb62104a9f56e38d0e19e4bc896d7a20a682439855b9903a194422c85972b715b4e0389a1eada31d2c1ff8fae8347053c06785431076068ab5ec021003603b4ab65641867e0f82b09c0210036582e07694daac13035c4f042e183c20b848c35605946e2874b698a46abf703444d055f9ad2a559cac555ef8c7a115422c86870cf25e6439755ebaf364952af1d1811ede09ec90255d184ea3b42163c579058d5736af7962f139d51fe20c947e8dc317a437055c3933255660398a10a29f288c34386810ece1cf43ad858925d94036513934f14113f6e8a7900d068e0d447ed550f88aa1164321978eaa1b2484b4b54b1a27e52c4cee9258a96344fc1ac9258a94f026c37e9788a9432134ac4545786b6424aa17c013004a008400d9780a80f4fa44ff54039086212c52153db87520c0c21453d3874650629a8c15724d115ee2bd95f6a69f15fcafb532b88fa14ec38f817509321a5c1da88f6a64b582487444fb88aa116432184faa62f207494cc64d0c7a578a8cbc7db2a7e50cc420968aa29f4034bc68345069e453a8adc6810036456a7efc2431fbd28562f4813b02a20e9cafd4279942a09e28adc31b03e93f063ef865302c65ed263ec62b0c4e1792362c61b0c3a1b1238fc5ef29411a7e380869f0e3e4d44b804be395762d940678c7c979b3b6c780827d1e852f26b5e8658978f30dc3a08be2978b0a8c4a448b98e565f92133c4051172099a5e1c69509263f025dfd32b0c0a52c25dec6b532412ede11f97f696430a7cb164ad78e6a1c1c39886730d5e50bc3af4a7b82a257aa4e6c0f91b99272ebfb880893933c5c76d82711e01244eb09826d0d0a0cfa487c7bd067d230e108919690b3055cd244857adae11f4afc48478756508a413c5410e7a) (ReplayFast.packedGroup 6 0x15a62b4951693a704c4ac34973819606d248dc91b13f6274c17989749237246c4ed82ef12f9246e178830712e5118e249846291271a4c35d893112361b6a43fc3fb11250b4e169887e940f00c476e4a0180625bca4f8c5f329cd113e2f9844e90ab18d442a49ef881259a24f3c3e9337d279634e999e93c3033ccb5446baa1e11aa370c6350dc12766150938493af18d451b45c78e0e171a4eac2a731312746bbd806e938b271403749c38c524a9a4e0c041176d135605a84d4937718fc9a249b7aeee01ba4dad3790cfa4ea20f7d96303dd268e2a2986293431514aaf49898be258824c2c5372f9125c62a898d8814f17c4053496fb05a4d8a480c637120125862f798c2922f17c4a4d49158ce619fc3ee86eb293e1f32478c88111064d1c49398d6918b0c1ca3b842f0c1a239c990960290b3207caba48498c86190423c47258d2e1384232877711e21c922d5c12b0b56011c0a5483ba292083c87d481b85120a3c75a4763869e0d4c8c247478e8e206c3b1821f043a38ca40dc7471c5e463411091a28e8f1d1c40d8207041239b240dc7471c9a083c90e4747840a08341058e5484631d1c118996d040a083489547478e8e5574108821923211d1e87d90f7043e4402118c1fd040608c23a1ce7104024542378c6530c5e175c0d846638cea2c1232cd6af1fc9191e29a8aac8c2702c40d94611a1b61384867460f9d4a3ac41a38ea28af743942bd876d0ee2438a2bdd08b0ed24222048c6050122061a29fc34f28ad0c2618488c503c9143e287906105764142287c2c1056e41da286c48d0915142e87990e10ed643ba272d45d0bc650ca271c6072ac9117e97392eb0ed24bb2227c53f2a9d06963a583f9105501be03789b1034a27fc9f4844e834b117c22784e5144606943b3850b148d0696326929708aa004c00d9403271e266c52191590af6069450f8a131382028c29983b500ee258c4c285810cc628b473c445f889e138c511812713061a1c41186810ece1d6c511873d089e17fcaf7944930b6117a272c4e513d9142e286844e89cb277c51180d707e61074227931700361a040fc802100de03cc2278a230d0e1d9420d96d11f5e3e648bb82c1059a078494c8a431f423e744e083130e29068e23e952881a701ec845406f80de28dc0d180d309ca142c3b38a470a1b210ccad86212f0d142e27285ff28064fb2272c9830bfe3f0451196bd09c627b44cc83ab09c9138e31e93351481068ea0381a288bf5e6c87541a380de27e420480d30042006c4e140d380de288c34386810036034c0d189f9125210249ef840d132628e44f489d90eca07e43a583ff235a26ec1e083a72541068e0d1845f3436280222fc849148d068e2ff8fc12892657451186870d02208c3ad81a313ea28644f38409109e1cf496883ff13ad068e2ff8fc127d24a6499e937713c620544f88531122a274a069c06f1446034c0d184d7089e17fccae8fc12532616c99e9377102a5e6c298881b338e253422f8c1513b62454506445fae0a619cc7c444f80de28da0d1c1a32dc6285a0d1c5ff28922872069d197148d01be51186870d02068c287806f01a6113c22f97010eca4ff4340801b03f25c0431a8535269e284c2f789e10d0e0084c5e86591242241c93c80cb05a60b5c15f9051063209b222fc0d3232e117c51186870d02290c3ad917713c21a04329801b27fa27bc0fc84971336181c0ab88592f6a27041d481e1234e1fc48e044978be2211ca0a969488bf288c263845f232e290c5008929081206cc4cd89e1019617c4b7595672d29117eb808a0108120c844269668889f068c287806f01a6288c29a8635098e125c27187d72ffe1f5c24b844f0a6a18d4323873d0a1617c40a8865912c22484308891708fa117a285c44f0a1617bc29a86350cb224844839279019655b44c4450b9312276c71589d489c7113c9fe89d0892f0fbc22785350c6a06cc9e58989019617c432c8921120e65d493c873d08bf5c7c4ea444f8a6a18d43a580d530020fbc0d980cb089765d4c8e40d58a6a18d42dd85c10cb2559ca6640d381a6288c2a08a07269e2862069c0d3232e287a069ca230d0e1a0441180d514324d3c502844b13ea1d944eb874b01a5112eb6a8921120e502c4eb874b07f24b24b7740d59046288c34386810ece1cf43ad80d313ea275c39e882307f20354acb865d13ce2484a6d80cb32e9035632a860b2c09034e20493fd2192275c1ff89e680df068c03789b101a6275c5118a190a821d042c5968b143e035c3ed986b2b3a279c1f7844a81a701bc06a80d313621f6c51185352d1661acace83ef13be27b406b8741089720ecc3f40d581a6288c29a863513624f7c4fd865d12424d1cb4589db30d6035cc5a8c1481a7288c29a89b101a6290c2c589da81a7288c29a86351362034c32e8921120e5f1c4f040d38d1619e43438681144614d47bd406f8a1e068c511934f140e183c7c2806f19d226844d9406f9446068c287934f140e183c7c28647089633a403780d313e227d450089e308fa17bc0a984010fae5a5c4909347122e184ca7040d38346143c9a78a071446034c50f8a1313de18d42f7815312de1962069c1a30a1e4d3c50380d3140a279431a994081a7288c9a78a070b165b5449093ff13a101be674934f0ece113c4d185f1029e26d406981fb136e162c3a3874307f6))))) (q (q (q (ReplayFast.packedGroup 6 0x110c21b8b1701b20ee4d159591162a06c40b081b32caa18842ff866b2cf651e4a028b51274e4d6c33b867f0ac61bfa06cc0d9162e0c3c9ef83b9162903661878b71162e10dc2218315062e0c3caa481b327fa21a453183ff175e2eac53a855920ca438416a80d894c730545318b7716f6156439f80d921c12c5e2219820962b2c5c58a8b6aa257452410b821d2255452690e8213229146b6068950aa30b1814a65516181c606ca889d4c301bd3b7e0ab81869c572484c504d63903a0f82691d0fb225a473c13d8f229a230d0c1a3918499f34a4c90e8421253932c66588cf922260a0c76f4cf9852a09f47824cb19eaa458413d91f0992f2f341418295221d314e95d81b4989b31346299213068644ba629c35d068e4482627cf15068e3c9a626d22122460d449044c4b939e52f4a1f4bbb882e5702390c7690e412da634e803708c12d4605880ec968b2d147048f8901fa421a5a2cb45020204246f34b459bfa03fc7be4a03a10e38240818ec690eb0f1ca0745018a020fe41fd8b288a032fa41fb8b50854f20fc3c888388187179465c8a0316d2179430e8115022218a42ca8b4509ae1404b7e8d131776030c023918d091a1304a288169031a21d4153819c90eb4eec08880f5189632cc056802b189a21ae4358875018131366b1807c9897091ccce40c38b2a045408886290c3a14040618bbb854a4d849a9823d0981030e30e81150c521404b7e8d1309ae044407a80c327762eec67c80ad1a4e343413d941517cb1a6410d92fe9777326c649836720c232c2061c111192e33e430e81150c521404b7e8d13015a135c07a8be5189646342468d1100a2045407a8d231a1a2eec10080c2989733e4b7e8d13015a135c00891ad1a2201446918d0d1776349c10084950187030cc248e2a97cb135c5dd8d1119f202b406188731166098c6964b458bca2d145014bbb9a1a09ec14a8d132dfa34a25a2c61d022a0444aa385952f3e4632131c705059a098a501c1150bca348c2f28b6919720454314861d09fa044425d8665140618a42ca8c971a42124426e8c4f189630646268c490a4e038c6998be50e762d141fb8a771a3e20cc6294a038bca2da465c81150c52187427e81110976199418d8315192e348424884dd189e280c5c68bbb189a312406e8527269a5c4403d8d111a52083c8d68d2696d3179465c85e516d2044408a84bb262e18a430e84fd1b5a34cc3d18d231a42325c18f831909222eec5c68d2928ee349c03d935d041e34425b4c5e50c3a045431497b518fa2da428093178f3a34ca5b4c319063e4d4c088811516d2527c98b94691a265184141827b1aa5527e31485990b2a1e343cc86a928d211c423c871900221b925b4c319063e4d4c0888b6928ef325c6868d3304361e8c69354698b2a0454314861d0a020c6408893a90cea55842385461991a338465e827d16d2339410d87a319b9229e01588a6a8af5bfc404545580f63b2c83a827b209150ee2fc85e4a867180c25d46118c223b1a8fed1fd1ec609ec8b642a98d620aa427c5415ac76030a718d151068a45026dacdb51c61501e0f6839ca80717e49f687cb10114ede23393b6a77f17449df948ea7db1aa435385b0a7c364e44f553bf8d4e204280ec345203936d66da91aaa72b51b40c353858f9650fa9b3c80f1fbe0dca9b1c7a709794d4602281daa68b1ac4b3a501b86022dc2611cc230e6936d610d90fc9b5b406c6d68db49ac7358c6ad820119652dce30e8198962b2dcc2008b14a66b12bca8e4d4f9a1237042d08dae9957353c10a82131955353e64d82211a9d4cae1bd974499f300d40198cf8a62f16542e985c9319660bc02184c0a037137480d4a998a3e1e3c54c45978b32165cae352ef84565cb2975c2bb2e554b262cc8595325128062708a0090f723d443d80c8a54f06340a552a18c3a067294cc24103b549e602198caa4d31a6410186bd0db5496624680a4a4571a943cb86fea3ef0b04c5851ad8d8246b28e3c5950b3647160bf9072940f124c50351b98c3a067a8d6c5990b2e1a94ae251a78f12468e383875ea32f1e9c2935191809e03f403c518d8c52165430e958108e545de2e498049e9f09cc7a7514f84de09dc27c8e9e9e33453c8bb8efd05023c628bbc2970506471a8a7cf23239e09fc915513fb1365de413a91e6a203626c90f50fba1f60a1c1478275223143ee76a8ee704e23c3276ac27705123b52872c287051e354a864c35d33ed41de3c888529b5b13846d650618d5a5bfa828c6730cea1d7280dc4df1b5d405e2aa8559189d40362ca97ec9fc7006c01080e89f6717aca344fa1b25624827ced7cf12413e667cc85510a9a2a6a7ccca970ab2313241ac5df106a149a7c2cf851ebe4b5426f92de9f1f1244a5f45218c9e174c290862e9f1b4abc960835925dd3e167c292eb09ba3dba7c2c4db09c23d9279fc0b101d13a8e79f8f851e85250e321850086e7250c75183731fba0d7480d4f7b9ef6496489f4f8589b63cf27bdd9db29613b763ae93af277d3ac6c74858c9d47250c1b9835506b23f8a73cc48d2b5d09860f1936704c139363ef87db083538ce38282cd015a5c949b3826287af0f5c3174e2b8056041403c4bb7a3ee3c724e4c9c9176e448c13a910e976f0a1c13d91c4960b6974cf14423a08240e4211903c955b623c06698e294470feccd749db80de) (ReplayFast.packedGroup 6 0x10741fa8bcf16495bae3ef99c2adaf52cc9e695fcada30564040818cad7b046405b808d2d5f540c0d75531875654c27d7cab916c62fdc0668c8b18f61d84077874b1f5d4cbe2f2932f33555a861788a86ad3f52cc542568b838206fc12656758e6a0bf4c49566b85e266ca59bcb3707f22c92b34c04f1145594ec2088e4a9f714f4a7d564d87566224b0f548da91a4242a9fd53f082e178c0da5637882e0f82229c6bb08a558861d18aeaac270e8c574475f8cfe1d7ab05d32f26f158260989904ac0b359cb01c3431a7522661f988988ebf1a143af55fd85e20fc421655fb85e215343bf55f98a9a1df2447c3ab111e587aafbd5ad01ce009aaf7c14f2f7919161fa8644abcb1cb43d6490392e2240c2744719a5721792267c4cf0e315786302809724e1571e0ac818cab8b1c7403655b98eee4362adbc71d190556be02082aaab3f0eccafe47e18fae1f82762cec52bca0eb2acbc80b0fb21f32ac8c73d0fa550762ac941cab030efc3ef9970aa3b5474b015575820641fa102c205046153ee06b94faaac71aac35a880eaac31c4c3658764aabf0b1c9b998a6aabb14bc037554fae2e202aaa4c5592b2d482e1e1920aaa771f6c41f553187ea17c4215953130b94b0e2f8940907564b0c0a8896712d6510c99081750212197aa9bc4030e7e5e0a7c6cf8d25824abc1aa835722e662ac81355318c165682a94d23f0926396aa8ec307328552461839490aa1f0ec421854ad8e7e0bc492f5185812e4612961d409075652b27a6d2c31e9a455c14b8ee49e9b0a4c14a8f4ca5873d9c8ba8291258538be1018e2e87230e441c9937caa1b542c63f874117f5542e39f9748a9d7135431754a98c023b7a95cc0610ba618bc29099ea8c7718ecb8499f30c5d498e329833f321e67f243ac1f5073914b6118874700824e020d5c5472da9048607181af02ae038c296856d10ea047c0d781630bc617440d587910f1a4fec11b831f2ce204825bac2831cdd2b265ba83b107462b225bacb75074e2b2a7fdcffb24420d4c9044c978be252a243ac52d01c615b40d5887502420c7c3c68791035e17442f1816302ae4fea43ac1ab0022006429680e30ada047c18f8791035e178c0b1815710ea028a5e6cc9723ce2f3413d914a8a5b038c2b68321023d06ae07181ab0a5943269318ed905124322931c343068e5ac2688cd1124c645041ae928ea4db0d9c9094ed99db24484147913aa03b49b41a0901ca4db49b41ab900e9fa743d41b38fd29a2334448a883512571539eb50969ea9c35d0c6778118a9433db41a98f32a23309d4141921106a6494a6e8d4772941230e02886bd2ca516460188590846f11646e8421d8c3e02da102c205223208dc10e922303fa46a210ec1ff118508168a89131043a08147138237221144b688c9151226208747135119a23239c41088e5aa233085cadb511188ae1164293806ea2174444a70910b04e60a3488c510ba25a0a0488554e1a22258dc14997b6a99b5334a708f17051a3d0aa70c2970516487aa66d2171e720a3c94a54bf88ae1164037856d1e9d47be38987649e9f3d3c2934fb38b9a69a27a7d52b2b9214a277bc6371f65374622b94bf00dd08266e88209040e377a6e8cdd104423bda78ccdd51de2083c7904f039e323c0c8f782751e9d47be78191ef05163c32781c28d051e09dc78154c38262029aa5fc56d0a5144ce90491330512497287dc07b215d3a8e05e8ea289cf1174273507580f641d240dd0fb103641241438ecaa1f740e4c638eba9a4743ec69154bd80825d3cb16880aa96309d47fc9003068e3fea7fac041045607527f6c28f23853fae7f58fed23d20d4c8ea4feb9fd63fd41a291dc9fd70d7c1a38feaa94f0d1c8e854a19fe6527e7f4828f1d3d47468e88f11051e480aa3bd47704ea0a0c80054779d4209dc756513faff6440689f91008b635a342d8546584e20a1c7894ed7a8ca44c2691cd231dae0a54cf24ed79dae09f477e4fe59dd609d488e4e31b32638c47f2546981361bf412b5465a3a609ec7945461a4aa0a547944d3f868e34faa28ceed226209d488f544b851e35a2819c28f22954066819901906ba0d7c7f25019a0320d9c8a85415acd63a02a07c2751d6524062638900a81b0b7cb568289050e3dba856d0e321a6123c86d505d81b21112363c6c73369415e856905d20ad42b6a0690ad03fe411aa06c203041a40f29d2cdf7040637e298bc5592bc24c2a95dc7691d914a762ac8780962f5034a5940d9962e03642038433061e48767e4819d243a29b48f88641177948767e499d72c2a19dcc148baea29358545d74fc9a43a3f2484a914906aa0d6481d98ab21413f261a1834706820d1485f903f31563f2290ed0a5212651941a5834d1f8e62ac8585149a12642541ab8fc4921b039448650b5b1563f7c4054b6b87b24e941ee4b17962e110406c8b6b2caa4ff48a4829b07b24e9c85a514996d64ff458b84412caa03645d793a716f751e40ce4b6b962e110406c830f22922dac9ef8b7aa3e347c4852903f06b63f228f8d1f1207a0d847e351f186aa0d5c7de5149861e110485a829b340d42d65d7829b33292ebea258baf06c60d6481e4bafa1620d548264b7b96362dc42018bb096ef4114855834321352dae85a90a706aa410258bc0d907da1122531c81d29d520e63ed883881b30c5418b830f087a)) (q (ReplayFast.packedGroup 6 0x44d41a28fdca0130d0c1ad9008a52704a40bd814a9ceb39d48ab8e1d0446450a73ad293042e086473a5293a526086c7345937b176065aa1dc607078d36d6a1d8db4aebb07c40f980152eb950eea1d8203041e3872c9acaad165d50ee8ab8e75040246aa95fc5952875455695f9155052a3d2aaabc7132aad300e05580f7180564b627080c6b23b1b049d753c98f924f22c8cc9151015642e3299a42b1ff540c0da58fb8d921d92c7cc0b1035a03caaa1c6730ec903261de9542818b057c1cd40538156014a001c0c500060322c76c7df078d27eecf789faae0f531cb8358e3a98e027274ac02b00f137ae0838e089bb73a546ed80f91bd53a5607e81031d2961a605080a50c0e679ab94c5cd10114dae0398b929cff22cc73f51f7a3ee0b049b54213842638741109156842708541098e74adf312342c34475891a11d28c8c4932321598eb319728ac7703d407445c784f6171a029c02b01ee014a9cdc5c72c765be219ac4950669171e01a939a818309bc2e3405380a661a40604bd7896e2f5a930c17f2d6d21ae01580ab10d64982b28c02f2e762f925ebc78b17ad24e634c86bd24d224e449d9375113e079c00092fea32300c434b91912ca25ca21c4c3890bc92a7654e90178a9e405a553c67303e9191e3238aa6ae4f1da4b9358d984764dcac63c20324d2598cce457738d620a94bb9446181561182aded5bd0191118607d98c6818f00dc063846090f700dc14784e110f62da2b81c10509ba5c0aa5cc26f2ff52f5e360824329712a765eb854d1539635630f819cb1a305fc0cb58c7891e631ac67c1170b19631e26e86972e05300e34984e133d12f7e137873497af2a9c2a98a96963b02ac58e4bb3883a2f7a58fcbb307ee2c7a59ccbd716712cce6018b33164e0ffc5a158c3891a1612b09c3b12c25534e2f694d2b17b10acd2288deb16f147c99956e78d2e0cd2962d98b25892b9e95e8ae71ea53156b738c550a923192576c5491549292e5258aed00ea2b2aae2cc872b8a31ba8fac69323e9273e4e784f50e714f0e33b93c2a0f341e484782751d9d62c603d90ea9f9f01ec7e75607ac0e0e6a81fc287207d5d4685e9751207d626e1378328b1333ce48a182952529624ec519790b11f081c8845033850e40cac44da6b03aa01140c2587faac613e2b46c67734a50bde0e482f72071042e2fd87112d1a042aaebc403034e1d2caeb587d96221c7458358779dce0d44799585d9d6a3b3ca2a8351079e3af2c06cc450e3a30aa60fcc1f08ba30a2ad3c71d120110e621c90a491af1f5ca5988d7336d4fb61a9835f06e9312e200980c8c7318e42ff8c4b27da203a5bed7cf17c1131626295a6951b2df4532807715192df6039807116f930ce619873f0e7a2f6a619d8d118650bb6261985c85bb0bb416e579d8e9614e4068979c888f0c5c4268446a80f0344a8f4b23862e46623f3c7e7280d2c7e58f83f916452d865fa8b2d16c1314e3298c52979f0b8c5e7586d80de038c11b89d094c30b8c17d8a60b0c709d4760586184d61d92469c8c111a52b9e27092ca95cb2b9422e8ae6a1970bec17e8aba97f3432c55d82ef17f12f7e1748bdeb0bb58341ee585b80e601d456a48938ed2224a4e3c401138d610642098408e431a4c3904ed5851e3b52231c69708c54576107915cac6f2074b1b4be5805e2f925b4c4e116d14efe2f193be93cb00c44f2585980be657a4e1c625138561563a8874d0eaa01bc347487d876221f2c24c02b32cd610e33f99ba894319cc2504649882a6062078c64901e15a2eb459918866b083c19a5841a222680aa1bc841286d60e61f599cea523155c9484725851e1c922d4c6b50b51071e03481c6a2cb12548b256078c9a52ecc3d937c939b581c9ab80fd139960bec3b8b30ab9b1c44ae6547381a251ca333c74b0cce0692a39c74b07f20bbcba4947330aa237c2e0861530714e561d8816c8e831d04712474fa9e24e52267c74f04d6133ac16c64f0fce633ac10c51d0bc960161e59454aa3f131ca8f539582ae506c9ca555d88ae1164aae54efa8fa53bab50c3110231432e18396a0831f130c0c7868ea12f502ca598b2ea083432c8208351212d60061d88916afff41f4847835120715fb61fc987c918b0fcc46257eb80de15b488857e58bde196abf0c5f90f9664fabeac3a316695f260a783b127a1547e299951e966f0fe45974b31966e0fd41f88b30af6f1bdcbbd501b85de406aba3d74717ed4c56cc393148e33194c38c57b580e20ed40ba5769a78a31cab27c7552ecd505ea0b98a08e331f7c38c463f8b2a26ec31f9567898666b2a8cc7dd2882130ca8c55138a6a559cb2753cda9664f34a115495aa2631e2090d76902414fd69fa842b0b8a16eca4a40d58e960354d0b579f8b2a628c9b85567aace1972bccc52900dd5e469b78730af1f0ed40389a2529155e3639e9a2caf130fdc17199b2af0f1814c36577b812e15fcd065779af9e2f52bbbc3cb079e0e62bb6c7dd0fb222e2bb1d32f07392cb61fc83fb16592c961fc8b24aea30a54760574987f268daa39d47303495caeac38c62976b5cac1778bb4ae5729f41718a8680fb19b4b28807cae4b1bdcbb1571f8ba2178c4045717876a522ab84c6f70c065d8aad9c3bd2b655bbe1fc874b034a66c4b7756f387f22f5238cc71929b553fea7f9092979f10a49e681a4964b) (q (ReplayFast.packedGroup 6 0x29c442588030fe218f4d098bb905fe03d42ff864d1f6a1cd4c4f94bb0aba0664b518e3f01ea4c7c1e2832d26ae2e2449598a519da07da7dac63d34262ee417f80f50652422cc069377297615746238b41186a30841e280ef0ec23ed436a8b88a6ef60345a0896315ed497e31e9a131d7f1cd42bbc5771525258ea5d855d0aee308461a896315252ece70095751d7d29c69f4863d3426068c1f58bb914e2497c9f481a3109615dc4ea8bb2a4bf4fa442599f49c7f2d04549995b15ed38965a08401180129c69f481a3109629c2696c595312529c62ff83eb177229c4a248735176760348574a7187d62ee454982ff20fd26f6a9581b2920b0efca5b48ffaada4f2c1f583cb31761cd4ba18d2330c9185e3fc8e1089d30f4ca7544e78c7a10c62ae9a12834710c4cd1863d334a180442581a302ae52a4ab293cb2ada68e40a1813d100668bc54c84e7191629145d895f728d60c0ca86939f2119139ecd2863d279668bca548157347255b43009565263e139c2749579111207040df89bd2a1a3892274d7cd273e5d0c1f598bb211a24ac39f8b7089cf52a409e814302ae68e4ab693cb0c025594cd18a3d175a57dca358bb318f64e7c5fb874b2119068e218884b263e668c31e99a507c623940d18b67182e0fcc1d183eb00da0bf421488df11c223fc2738abd2de24cf4b678c7318c65b3464244e785fa0fcc29894f7113231fc30686170aba13a463941a3a63e668c29883e307d601b459281330742061409881452faa049cb78933d0ad60e8c6078c09180e569c605412785fa049c21693ff11bd049e17e81272f862412099cb2505fa668c298863d026610a4b78933d0ad65b3c47081a30e7a31a462c96cd18e904ce17e99a309ce297459a83f50852237c470940b026623fca048b5b0c1618542ae84e916a9139e17e83fb0852237c47088ff27fe049ecd185311512049c60585630aba301cb678c09181e02f438e84e691cb66945b18c8b182a054c3eb99328db31514cc14431ae0a212c36c86671086212c21841a391be2394483940b12a2619c6348c5103463022218c5ff07620fac036863d0c9a10c444495150ec2543439a8d2d307262c2218c63d342614c41f5806d05fa4ff41f1843111c62394a21895114e2305c55e815128be318ca5d975f18e65434c334a7191be502c20e863d07d601b417e93fd0c9a0f8c43383291a2a37f4c1c97e72fae5b5c3eb83f530f6592c5f74867aebe1d84433466787d6210c6458a7127fa30543eb933d111254546308c7b17ee199c6384a71a7fa30541fa806d083a2ae417d864518c252ec194979290cf5434194908c8db3210cb8286d90bfe0fac036886716ce0ec4c2b88df120e29c455e933d26ee15ac6318c7f29f62fea538c3b1308928ee38e950690cf0fac03685ff07c628ec99e944926ee15ac5388b4f16aa2d6c1d8985710ce50f2538c2fd2a1a497a51dc3eb00da212c31e83e334264e145388a3b16b61574baf873516aa2d3c38e80731c1929c603682fd083a053c1fd8127286a29c4306861711c223fc27493f5065238fa9fad3f50aba5d7c62853f598d252ec62c53858c7a0f8c52e83fb07625f2430c94d527e928fe2e994fc947751cc59746d98c7a212c32683e3147628fc5b1814f1086322c1fd83eb00da0ec4be4944f08565ef430c81910326320c46f88e111c616ec3e887d70faa4fd42ca9347348a232ca218175026204e4c7a943f270a013c3e187f50ff25e4442e88610012217c49e833706d207340e489370db21c04958570590960f8c588884316260facb8293fd15d65b5c56f5705962201b417e85ff07c6659c583987d32d24cf49bb856b15fe2c2ca83d43d2a0e5c12cb4cac5149e446c56f5967958a2c44a248a4f024e61ec58549c3903a105c27286f1138606cacafc13b17e1656e61a89631841655e06598f4b29b37f4842849321115e4e17d97d70796420aa27c3fb076204ecbe4861927e938fe17d944e9bb3056cbc94b759bb22dd471f57598c7a06c42e88664a2375f3c46f97489e1f01ec7064b43967a2d0c3a58b26972b616c5ca4be597ca09f413d8f6a9dd34804787829522352f968be82831dd100be017821b092a5d645f2594b8a9e299a1c4c2a132a50e1e1c38388b01704eca844c3b8c8e2aca231c03108c5307e60f8c3aaf3317342ef96d898af14e42a78c3098ab315c62e8c6d0a6631da624cc4918a90296052980b0c06010c25c56e184ea3d2aafac15d035d498622b84592f31463600a95f49a8f00fc93080172759128625a80430dfe4634b7084a0999f351c6b58287199d572e37c86f7014120d62938835090e572ab94c5d703151b46b9486d095fb1ab457e594397323b02c71c03f31c5449614a8f528427084c8928e4f043648a2bd5c26f04d91e2e3c597aab1b71af400281e69bb7376c84058b78926636cada588b891a1632bd5c6c1316d47de3b691f6ac23028c9b4c05726d1520e02097f6a3eb01448fa546d8002079a3fdc7eb0ff612a4c345383af5651b28cfc0511d2907560eb81d50cea58428a1c62127052ff65ec81e117f94046321988a9f3362ac4054e698aae3e6270ece1d2906467a70ece1d040240448a14e1d9c3a07fc7344acd8d6e01249bf831326c92a9e5348b8d00e62b324a3c00b154d1c864a38720b27f152c2a78b90a26b05fcb854fdda012) (ReplayFast.packedGroup 6 0x1a45498b41029e52ec61088430bfe311cd09987b09ce258c61a888b1112113ca2d87df0262063c61e44e7824e213c6229347120e26842738c34886318f4a5d89ce871b29c40d741338cfa5912093c1331096049c31e80f1071a210c2ff9a132892045c63983eb2cea01b21c6c843191504ce4218132831f4e1c9e28057013d04ce42583eb0266213c093818f157a0c1c39a806d18e61c74c27418f9096049c6454133824e2af41f180f1024e04cccd185311096063c1f584e7071a0c1c0348b6718fe033cc388866871b01a455d8bcb16ca2f8c86598c910cd063e427884b07d604cccd18531024e03c403483e3279655b41f783cb079a015454c8bf933be063a0f6c84f33460faccef93cb2ada2a640788055079a0f2431e864d0c7606646b391c711ca580c6b4418f819619344338d1514fa18ecbeb4133824e18f4078806907d62af4589888500d9049e07881270a0e02541f5818f2f8269ac42596f10e6a668c2b5811702664cf431e864d00da15d469183fb079635bc274418f824e04cc425850701e2668c31e819916c60fec0bf83eb022e02540368bad075e10c2051c0f1007e17fc1f5863d0c9a1f7c30085952b9a015c05183bd0c721fd43e487cb2e6a093c1c881ed26fa0e340c7450781e2049c31e884b3426066401f856b022e141c1f587350c9a01b44e4814b0b3613a4d2749c98c9a1654ae6866789d2348a300c7df007e531cb0e962b0296028c011859b02520ef49be80c48aeb2d3c5ad8b5516c60bf451d4507aa2a049a218c3eb033200fc4e483cb24323cec1478287253e0aa48a2413387d6049c078813332ba545439a863d342606642188113035e057401f81170796052cae68b1e8267668c089956c824f0f8c333857510960fac099812700d904ce07886670aea212c427882302660faca82817902fe1804c3d87350fbe0ca428383c907960e6c7fa8b1f9a4601b2283c0f10c7a5d7cc9c87df02f205fc1f586010c9a5bacba0839d079e0f440438ff51a46134458f8d1f0c5d04ce33399a301e2212c099858701361234427857507c60fac39a8507065a69ac592817f1a460f2c1e796eb024d2c964258667334604cc2c383eb091a141c2ba83e327b2049a472c03f037e69ac472808733e12516662827b1a75239638897fb0a0504ce1f58667109e212c2ba99a30c0203c41f1806d024e1f7c0ad93d9077e00fccef8b37308e04cc1e483cb0736581c4e48ff52c0904ce41187611f5e542c9194127964a239409981272fa906260ad83bb0311219eb29842c8aeb199ccd193cb2ada2a640788055109e0fac1e583cd33be193403697d70aea18ecc238d148ccf199c1f5863d01e201a40368867270a22161d897bf11c6510ca6a816c90cf0fac036884b0bfe199c078806907c62c445278ac532ce0fec4428b068ccf03c431e89cf128a0fac4278667091a141c17e882310cd199e3338b10966f0fec59b405780ae016c99c4a718332057483949c9a27e27224e7c9cf003654b24e7d52d231a002c00c80552d5d221617e8551017a10b4442810e886306cc0899758834700fcb0e40f1a7d2068c4258c4501e24cf49f4863d08620e840d1884b139e210cd09856b14e22bdc2bb83eb1772603431e864d17721cd4ae690e48aef30f409d857694e318f4d09856b267a55a40c281310aed273ea8a80f08aef311c61e8c21186a5e3461540f187d603c2245c3a5180103c60d193e9109603c4622406b80d63b2a078d3e903462a4c9f4884b034603c439a8bb9301a122a078c3eb27d2068c4258c4527d2068c21883a101e215dc9fe8889b2622bda078d3e903462a4c0d193e9108617fcc3d863d342614c45dc8431074203c457b94bb05fe311c6108b41186a01ccac840f1b0f652ec549818d029a566cab48c47184230f45a08c35180238942f5847d019e1f5c07845778c025592218c8430861122e194966e8863068c9f4884b188a122c21895151112212c9f4863d342629c440181a30c9a15dc08a89d5035e55b42eb8163078e08e41888bb9178e1d84c1c88c88aef545444480f50c7a684c3268bc70ec20fac5dc87350aee36fc9288f6b09d209d490048ffaa0606c2218c84b27d20fac194843091932f94774443194e2122c31e819927d223240d183eb1096200c3fc85ff11fe1cd44e78431152658aca6380ed139923fe1f58bb90c7a066447f83cb1a4613e4828857a91ff18f46d39a129193122c9fe83eb14e218f40cc884b27d2684c40187f10bfe068c32693cb2ada055c1e283cd15320ca446492b911fe17942188bc71af1369e7da81b299db666c85083672075122e1f5848a978f30cc5e3448b90964fa431e9a1319da29c42ff81a309160ef475f863d033262ecd098bb90aee19346d3832d0ad65124872d4551a5213a26d3d8bb177218f43268d23307212c66bb90e519c1122e42581a327d233b431e9a131d7e212c0d193e919da18f4d098bb90aee29c43f885ff26ae122c5998a930c7a19342b594490836369a245c63d03321934ae6804509f212c40a5867302ce166c2f28a93267a15ac24553579096068c9f48ced0c7a684c5dc857714e2200c0cc83c531764d5c5c44da79962369c27445778aee6032676c3eb19d9273e31e864d139e5e7a702d0831d86040c7025357a092383410d90e29f6b682c2bd4e3f860a2e22676c1a327d2)))) (q (q (ReplayFast.packedGroup 6 0x632467c6350c6631aa448c13b192d21a61f6997690c72dac589458f81962f9223dc58f08f66644c474173a7d205ca325c1f3198e609c33987dd28ad163e23d8e2703fa38e223dce5b332244c21f3d6a70bc90f0600e8bca877356bcc91417390d20ee4be586410c62187430d97e907ce583c0b983c127be0f0c5d48b5f298e059c098864b161e053c5f98c1118de322464087d7075a163c2f688cf11aa1b7c44888632c3216944a9847b18be116c0348603319a12fa7e1c1f303e219fc9cb4e9997e6304455a8e99191138ae9b58a7296d7305c6398855157905ce0b9886988120f0420688690366595c1f38b6b1c5627bc06c829b2fd2672cc5c4e2b88120f9c221884d1c565014310819c9c575e541e083e70cee38ac0cb417387720e848658173166a2f549ef8c170806530cbf44173a19617c41e083a102a24f7c89f8b2f16362d9c1d688d511a222444b38fc3296629745b183152fd204c40b9806900ee597c091513f87425fa4be581310c6244e6be88916a23f17c488f931b0c6a31ca865d0cb07862baa865d3df21960f0c56250cb87820e841e18adf15a644e45894e2bb052432a53fd7cf1c55295e53f840314ad44e60f089c6a23f3ba455e95e715113f8e7f189d0a1f30cfc7bd4bc98fbe2f22872d8ad33a9432e15582b504d61cba864c5f1029e5114b36500995523024638941d17d53fd681d834520793f9614792269f6b5aa432d4faf8eaa2d6a78cc3e7088d3ba632d8921268e3ba4af398e09dd35de460b4ed58aca3b5276bd53715093b5642695df0dee553a75fd8ab29060612734c35d1f7938b64b881f497f322e42678bf89c4b104cc564e198d021a1c3ae91109b871cfcb1142dd85ba52ca225c0d1089536fe2c181229b631f0c09893670315369e401892a89531fbc2544d798cae154c36a96a89aef1fc440185e50d9e38b489c90f9041e38626b4d6ab2145359e85990a306da4192287c50f2859347e3b4924498ab37947a382231ed121fe43f8ab898931f74a684c199c2642440818ed097f3074c3474be580e20c1498b4be380d24c5a5e5c26916d5243e98a890e8897150c3a5844a979315d41ce41218ada5f742f0815d0241244e4898b6a8abb153c2ae49bd89ca26f49a543358ede0cd25e3c20723ed21ae07b886a9273080c49c4bb989225c0a5d6c6eb32312d961fa92c293930a3c4e44b37878a51a2093c533024d2c966248c54963f03d47344b1d86aa402255dc02b16392a46110919094fb1a4cb934a7180ba63e2033c16500cd133e41084ce94c30bd45304a638fb24f2238cc1630e3128ee2ea9518939f0b7c86448c3841e230a363c6c7198d27268a78ed4881f103c53149a1a0c2699a4b8c7dd3085258e31a95129213015c84049038bb24ae247ec2091e3114b60fd852c914f083c45348f9ac623f92472c2f325392236369849a910b1df438d82b485bb520416e487f95125a7c55e486795be293caa48b1290975434ba38c8a8beb0fec2fa47d380f6431a39ec74b0a2917ce1fd85f28db3190cc40467d8ada599a333c543184918eea0694612d5918e676b946528a118de7898295223d18062a19a3c8beb10b42f9c8df10fe4d1ca05860d0c165e122f5c54d160d16ce54f807714e5161e1fb966a8aef400491d85a124a506d60e195f1036915d62ca85f9265d15be32194ee8123055ca7880912bed157631a80bd1791141e2aa854f183113a603d90ee89cf09d490244b1848a2042067c0cf0b2507b679481ed24a9049e22e8637024d113ead293e7101510c66d88dc309c23392196ce7d1bca138474641ed89c248fa0c7c2031c71015e02b93ea824f11f447e40f187620fecc5e40cfa79e653a051c15127c5015e32680f1109e18f409380570146033c57b99a3012a160408b856b07d62ee439a9a6b301a12c433340cf8146063cc1280f1031e668c0519335024e213c1f5884b019e158c5dc980d0e6a2a4c61e8c211856117405e8f5c819f049c42783eb1772028c425980d0e6a063ccd1863d01e219342c3809b15220cb4d358d770ccd028ea8a884301465b3c0c740a3909e049c42580a3031e311407883eb1772311ccd1855d00de15bc298863d00d22a4c4fe8c3d184230d417f85eb019e1cf423e98750db21b5447c894d171212643be808708b61c6ca8295a327e1063e4278057024e2bda051c84f024e212c0788057014631145a08127109e0fac5dc99a30aba01bc425863d01e24f2c0cc81ed0796239419482ff24be348a051c431157d015e421884b031e213c0938057089e17d431e80f1270e4cf42d98c21307a30d40988739022e30ac62285f313fe05a40348c47287a2424a21955501463002227cc45267a18f44219a130ad615da02bc84f024e063c615884b188a05a431e80f100d22a4c2a888430bfe311c2748c3d270e113c5a0814f09ce5d7c2d98c21013e04c4a26805711161f7c9ff8c0089cf2d046238c350e7a1f4c1f59948889f213c0938843188e2a4c2a8863d01e2273c227975f0c1630d439e99c7129a25c427344e9824e213c0b4884b031e210c6238a931856311431e80f100d217b431b813b089e2d040a7816f111622349a389070dbe2684b0c8c352ebe3082227c84f024e311c549863d01e2273cbaf8c35089e139e1f58bb8889f131c39e8902831f545407881690862212c093863d109e) (q (ReplayFast.packedGroup 6 0x3822468ccd11ab9230647498a8916322c414982911d9522c675a82972091226e7348fc6912b574483d488586a240f243fd1f12c122eba434c29724a9219e75d8ec1050a3ad2431c0b112bd211614191d28e23194469645b18e2216c22c7cb992d76650a1f6d04f21de0a5476843b9972a29d218ac131219105ce2bc95e481b3036418a83ed077205cc8cc43b987da0ee2102c20519de44b21dcc0d902e60ee42049a26888b31ccb958c848773111406c97e9026205cc18a844d108a4fa4be5989d28b20ee43208b5f18de321c5878c8917e6304464094b312ca259c4b486df11a2242cb0c83ad2f8e317ca4a8ba8888b036418a8173088a0fbcbf48131089a2114be5989d28b20ee4318864110c617c42c78b6716aa2d8c5978b350a9a1cfcb124863960e2c4c5888adf15d62c343eb873f0a9a17a4b11458f8be25fccb36814f02de2484034934732ae04621dcc0d92f96190430f989d02e60c54c0f844d108a5fa49f499770c0e3d4409e96d107724fc42c7998101ba1b0c2c147c98f92216242ad537317d03160078025025603121dcd81f1c32048c013809504d20ee22c7c9d10b1e009a2c9c06f0ace444228ec1190246147407942db85b62a7454d8aed1565162e8038b1d06ae0d047ec44478d3a64b2207ce5d0692386a206c8d5150d0c5e0e981d109d50c3e58b98ea85db182c62542dba02e164a112d34931e903669f480d907da05cc1128407088d089606c840d05b62d7c52e840d16c62154562930b124a510c5978225061e2c6cacf81310276162c5ae4225881a2d8c42a8ac52616249c4a8855905e60fb418b8b670e7e1df438d8407124a510c45887df136226bc0b9840f16aa18d41128b1b110a07440e98863338a1f9c19d82ec90c761440af440f87da0c5c20795be844b0c14112964703be6212207c173080e658c3ef82f30e7e1df438d82b1056a09ac134804502be0e74ce2985302560cec2758d7b029619cc31f42db87da05cc591840f156a03645f983ed062e322420180cd190e0b6c42a98f5161d0b6e44d896d112e2304a0f82db102a096420383dc8b272c7c62e854b18d9163e13480b6881f164c431840f01b2101c0b98f193412219c31a858e90cf31c45f58f9d2615103e4318593081e03643ef814f02e6101cd048f1918e6322c31a93090a9e591c490892d17624d1c4838887061e2fec4d195d5252231fc0348c630c064ec424086fd3442556c409858b12dd218e2c9886301b2682442a8adf14fe2c1a42ac40702e62152431c0d902e6101c9ef8b1310ab670418784388b2703642c993df157a05cc2039a091e322aa455c97d31dae24822c9c0d907da05cc527997327b22ac4098960f1552561c54f93c7080e10e22c7c40707da5fa482e813100e243222c5c64130bd10e63ef860702b665cc98f839d12e25cb2207c0d9062f211420740d9a7d2036216ec3ff2f3905b6aee961881b3036460880d907da05cc0b68b23182a2a244948aeb081206cc2c7905c82db03649ef8c1115122cd4d048c0923ee305a06cd3df07da05cc18b8c8901b22c8c5f98c8707da102416e81b281b30c5c5af80d9161e0fb41d3831727be32242008ab50872054c3eb817317e63a642c98ba9112a0c3ca2188d128be0dd41bb8c5f0696077c37e96dd02d9036618b83ed02e62c8c643886927be32245af84010fae2ad45f982f30e7e5004d048c8118de15442c580d917521b0c2c697af342a317a2c5c0cd336e234ccfc431787da05cc18b8b232f2a218c2f893df0b16219c43f840910aa2faa43fc5f11d8a102482e48678fae2a1455c8aa907fe1cfc31a854d2c45162e0b98abd17f62dac64583a724010c5e431858b27be29741d3817307da219c22383ef109a0c5c5b381510be22cbc7628b1b0df22eb443f8b550a9e18d49849307124201a446690692dd921fe396926b056261843d5486796ce2d8c98590971241218e43183ed02e62c8c43f88669a7b15646e1487f925210240d98b1115be0b7616e905c90cf218c9ef89291625218e2c593df07da05cc5b38ac514ba2c8c5b185590fae5a04d048b5d119e2cbc2f4886285bb032c16e485590aa4172431c73f07fe588a2c5c58b27be682488f458b90c621fc9ef8173341234f4583899715a6266456f8b130a9e18d4abe830f0b16219c2f78b0b1daa2bfa69eda092d02233cd04815307da05ccb408b2301b241741f7921d0d86405c2c6865d210e24849a38593035203e4ca08bed34322fa2361c6fd0d862cdc04d956f2cc1218e43f93df34123ba44318adf0fae34f2774da0927be0fb40b996811646233c8048ee90a9e17a4ca08c8490ff0fb4865887f235141760b9905c90ff21349ef9a09149e21fc55c8aa92d0225ac2a698791561432e0d093df07da05cc59190caa433153c2aa8c04a35305cc06c844c9c7346a471c8217221139ae8d092ab041e39aa900c2f301b241fa8fbca7f17a91bae33f86eb0fba66e28c8c6eb323d453eacb8810a28b115c22a84b895170224bfe4a57810e571a46ac8d514aa0ffc52b4a879516297c1fe8a869a7b0e9469e4c498c0631226b8c1ff1c4d089603883b32b3e485c1b082249adf0e746b88d6f265d44fe8bd92b3042e3a1a16ec3ff0e7e0b72433c8671621432e52e8abd150a235c55c4bcb8c0e3afc405880d12a73f7c2e748d58802295a2e6c5cd0bc2) (ReplayFast.packedGroup 6 0x19e406c873300da004c010823722b60c6c4ef826d03b239a44be844119625e6c90282c9237d08de00d809f2dc61a1c33c80d90e66008476b40c78036027c037856b138a210c335401b80de15a419480c713ee006c04f89df046e032c4db986d2dc60ff44fc89a713ea100c4eb85472cba63d21fec09f2dc61a1c33c80d9064252fc39b8ed48653027c4db8a46818f006c04f80c713262c744fc40c793ee006c037809f13be26dcc36856d0c9e1154b718999252e3a1458e841b13c627d4bb58547259a0ff44d3401b813e5fac39d89b730da4d3c22a801b141626a4509891b14ee263c7428a0880371074037809f13be26dcc36934f0c9e115400d80c7133626cc94b96e31d0a0fdc20d8a2d2185031e00d809f146e0ca4bf5873b136e61b4b7180c68653006c037809f13be0fe451b85ef2fd61cec4db986d0c9e275c2a3898d2c46261c3eb92971349031e22a899113563a1453b8c6a8037031c51b809f136e61b400980250042006c48d9780818f027c4ef8237019626dcc368a3913665b8c1fb98f5143e4d1c4eb854731a5027e03780130036274c20480c70652262404f88ab12d625dc50589f900e625e42af84fb2222277c3c49a4692f322ac4bb8a1712ee25ac19488ab0812031c4c48a0b13a6004c00d809f305627e4039854b12f21e9cd2389de92f34444740879113be0bbc729497793b6031a4b5c8ab018e01bc2b4897a9157260c45589d30026006c0638989013e0ca45238a11108260aa455c9d30026006c0638989013e01bc4b5855f13062844ae1911109f61554455496b92d60ca422a89770bf250bc4c18a1d1f825dc44f68131173125de32a80c713120ca44bc8977156125e64bc83290be2233c32d89252886031c4c48a25140a2c8c6354a2594560ca44e980130036031c4c4809f08aa289403999d0944b031c4fbca11131301bc22a970892f310244ff496b865210244ff891b8be20fecc8193f712d620a439d91112aba14c40658fa10cbd031e063832993a62662063ce99018d0bfe09d9394818f29044c189d3065217b451b855931d6249c4a882ff0e3625e4063877d2ab21cecaae80cb2b864c5a17fc409220a246c063c983146e0ca42f698eb125a221c319855905fe09bc4c489f70e763ed43498a25021e043406580ab24c216342468be3018e602a5f1c4e1301528964c18a370ab20ca42f6863313ee1cec7da86d3144a115403480732ab628424fbc983146e289422a91112aba1634065931717ca01a4aad86fd137d26264c18a37065217b4c75892712a2156422a929d0efa1b4c39d91112aba66340658be2865328dc4c184090be263ac49294431312556476289f7060e0ca2762c40913a61154b86813113fe570c9ca4989943a260c2f898eb124a510c512840908aa27fc5159771076204c448b8989285e3f044f64977827625da512c983081227fc5208603142217e430183070652274c009801b013e01cc2ab8a2533123822512d1050e3628dc2ab8073060e01bc22c8457261e4c5c49380cb12a2637c297432980de116422b8a09144a01cc2ab930b262e249c06589510a5e498439d858d0efa1c6c88242ff8d0e19e4398840900da0bfc19491052f36422a4bec0d91daa10cc734440992fa4f7c1f480d908aa004c22c86870cf210240ec8e690e6e1cc4321879f09f910261f480d90d0e0084762826d081266524bec0d90d0e00844be8ed784da3b5606c806d002619e44f7d3651a4525f606c806f0d0e115c010867900361cdc39895d9109a25f44f780e89d8b0c747f149d38cf2274c06c801326ca115474283c30c0e1a1c00d8ed71d8a453cae58ed49d8b03643438679109a1cc47624ed78cf21a2c22a8e850f9a036400993650786181c343818d0b9e523c407884d1dab50ac762c3e91cd1274e037864f252e27b47628013004a008400d978113fe3b54cd284551d0a181c0378457074628dc4c18a2b118a2904b9295d92c9e284450e89d32f4d3b5652384551d0a3b14037864f252e3b542b48fe29dab28dc00980250042006cbc089ed2bd228aa762c4551d0a01bc327929702ae06c44ef83ef13063a6451b89ff05de27b41d1842f316628aa74cc0572a9539a6343802104da09e272ecf0313f70ac40364975a24244bc1a98fd685ff27ec17f82fd12e9370e6e194ff2129370e6e190a5069a42c26e1c341068e42fa4e8c8cf0cb925f603789d10abe49824bcc9df1236036403682e505ce25f24bbc979156225ecac38976856741b4c31908084f30acc13c806c9b4f190498993589af721048604d1f8afe63f2668c925288631760a895ec989717cc1fd842a975b663c8274b99874e26225cac5e90c66196c49688e9060e54745b5d945085d2c8e1d8813b2c912c7e2f486330cb62494a2194d2963b0fa49054b179b4e11ea576c15b076e1f7c1ce482db1ee4c644164ab38a8617c4cba94e48c13150c1fc844b0c1618248d685c12a5d26f620b89bc953b237c473890726425c7246ac2df11aa1dca54dc4a309661792543ca8717ee1d54c9a4a87950e29745b180d11f5d2a1e0668aad0eaa2ae24d8c1c32c19268e191977b064925c67438201237525be6ae8dbd043632d24b4d81d24ae4bdc3bd92ec8ed72594920924b0ed649324b2c9650eea1dbc92849659a3e490a3b9d2e50ee61de497848d58ee21dec97448d3838e))) (q (ReplayFast.packedGroup 6 0x140459c498facaa0f24a78443f887e0f1a3a1ce390e86082c6b8498d9faa09d474d498b9316457c77682972301262e4c591252595262e14982911edd26268b682911ec522c64589750930f42e414b8ec6930744044bc82770506313a4bec353216125ee4bd91d109f61684a4f497b84ee0a0c5db497792ee25e41a289c91fd125e67f68efe92ef51dc13b8283068a3c524b6c493114d23e647c910092d7440445583450ec5246e34297710f991d763ae891b24ba0d4c95a491b8eba0d7c1a2928891f322ac1a392531eda09d490148aba4223ccc13a91da90870af4453477f868a3cca3b1d4771fe51d76817900b068e4052399cc150e3a3022346c3cf28a9196632c829524a60a1c32c468b8c360662344d45500d91a1e3438fd48d071a0c88e46879fc20a0c74d4683a2fe0a0c77546819a963534317467996c61c745aa4669850e0a54929835124210a2632c987706a20a2478a46599eda0a247934647989a273c89990331e8a0d4476d4593a26e45c41a391468a735acc904407f80fe164c32385390a8631b2323cc3b00ff01fc32385410a8a2a92323c07f15461564632459398ee191c2a78c668b17268446d456ba30e0a3c77744fba3923c1a22bd1932476281c925443da3d64adc1418f46886723e4b1e912e87b3551c27f42dd80f6436a158c0132676506cbdd401f803e27f416e83e3087a0ac41ec8997086613ec4d7856b08ae4f841d181532c0210ac9e885ef11ce17cc3068a0f26422914c41865d103a286cb278535144115ae0e181c507de0fec6b18a4489f710cc1ec8997279659cc1f7845688670f644cb82dd07d601b421e868d0cf605143e681c3037e5154582879d08651226a2a8b050f3a116683d904f04f63b421ecc3b105620b741f1843d07b226bcc8089eb320e312c52243d985ba0f8c15881c1038a0f64a9889eb0826058c3ef839e88af0b741f182b10d1a06fc33d81c50f9a28a422b8fda85bb0ac422c82dd193e1884c5683ef0d1a1a24341867b135e17ccbe5806d07ca10b41718d5e88b30b7464f8815315a0fbc71289eb074650244b688e9085e0b7c11b42dd85ba291222bc3a128311156d04806c887b0ac400f843d135e28f432a868d0d121a0c33d81c51abe11541f182dd10a629143ae8a230e7e0d04946445585e20fdc0e181c5295a10b452288e71ac64c84c81841512c24c3c4cb89eb141e28a41d188c52e361814bb0814513022884ac980970ffa532a21eca3d0caa1a3434481c3037e1a0c33d81c52c6e0f644298d5f0eba0fe439f928d23064b441a484132dae27aa219c1bf038a102e82790a306a243d21fed49131d5028e31983a301450f660e181c52c6e291216ec81d193d0ac674c8a32855b1d8c32c426d8b163f7211bc1c3037e607c13641ef855a442c036401f8d12007c33d80d9056208dc00f844101b201b40e181bf1a45007e00f80d900da070c0df8638803f004c11b868d0d12008c008801f0cf610cc21e81ef13d608dc21e81c1038a359a11bc1c3038a08dc1ec42b1909a1cc211bc237038606fc06c826dac6601b211bc2370d1a06fc33d81c5087610dc7bd87cd14665a044f3840b080e265c4d78a45263627aa11bc68d037e19ec0e28237086e3dec3e6843b2d3508de06c806d0d12070c0df867b22161cc43348736818f1f5c16e409f91c6510c46f940b268e52bca9a949a80df19ccb4440258026070caf8402189120384bd4401bad3a3972009c06f004a004c010809f2dc6006c6358a27141217bc11b406f813e5b8c50e84551d0a4eac4ef802507fa006c136856a8043008404f806f08aa116422b85672a4a0444a194013818e28dc2ce801309f61cec04f802105be5b8c00d86330562281450c96bf0cae35e449389b912a20c44bcd877c856317a400d82371481004e010809f2dc601bc0098459056108de1fe84fb0e76008416f809f2d2a153449389512f621dfc036831113be08dc50886d5137d13ee010809f22220454aae42b18c065494088927080430ff4158801b13be008427d856b932a006c0638a2f0be2027cb718a1913ae0f8c32d892d11d2543c171856987d601b227dc02113be0ac404f96e3004a2874136c2f1018e0f8c4eb826d0cae24b4474950f018e275c1368657125a23a42f783e32fda161cafe899b130e4fbc4c5426d8a9a031c4eb865d05e20f8c496892711d2254411b950f131d08de04f806f0c06159c2c991450e761b4cafd4025818e28da010c0c7003600940108a2e804b027cb71806f0026115474295e10d1600943279297067e006c0108a19141a289cb5f845d2a1242641a986e08043277c178868b0d0e08dc158802500de193c94b833f004213ec2b483eb04da358a2b4c7db0562027cb71801b0cf220cc1f597652bd513ee158809f2dc6006c00986870cf21cbc27d83eb079627bc03644fb846e10263ed959c846f027cb71806f0026115474295e10c9e4a5c4ef82b1046e006c34386811c321d74c3685310836102446784fb148628b4178908489f70fe427d82f12cfd13ee4d69941182910261f180c7003628bc51c96d713d10ca61fa93d285630ac404f801b2dc61a1c33c872e85630ca4158868b0cf210241fe841f2f960f5432087cd1b8510261948197056a004c012867930520f149d643fd846e27fa194c687004209b4781806c846f006c04f96e30d0e) (q (ReplayFast.packedGroup 6 0x32b4a6b4579b1461cda265c3cd201911fe99d801f0ca6533c23f89df01b6133405b83d3201911fea67801f13de15e409086532c5638e4091803f01be052c4f6859b1cd213fc23f96db09961eb43d988330eca19cc3648a9b08ed39a6a67801f13de15e471c8123007e58ac39694b902ee2c1271cc01f13de533cb1584d70ece0c8418c831f1a7e39a471c81770f324ff41e38e9b007e011c73f4e9b803e27bc9fe83c7299e34fcb1584d70ca6037c0a58a11079a166c08884f11cff26544dc8e6b316e3794713827b1c9139ae8fc8f5f04f645a271cc319063e38e2734c319063e1e7471cc47f1846533c69f94549c4b2bdc575992f15fd11261f484488ac305149ec426f84de1582334c26f0cd126f613789bc9c3309bc9c6473184de1cc24d1c26f2d19006e137801a8b1709bc2c5486384de218a2dbc26f13450c5e13785b680db0c5c03649b1936201b20b9c17300d91c4613787108b6309bc2d84a1b943601b21e0c3c100d9370ebfc806c942f285c03640d981b201b2489c26f1225369e137989e9a5b09bc69641d584de07526cfc26f2eb9363e13795c49b0309bc9e1410b84de042a267c4cf00d935c6b50806c976b09bc5da4a09941201b26b3c26f2f2105de13781769ac7557c0364d5f84de3d3a6abc26f322d353613794bc9a9709bca154d439dba01b24dac26f136922e645c806c95af09bc56b4d3f84de62ea63bc26f26bd31b61379952858f0b1c03645a984de16a246dc26f11b5144e137851298cf09bccec494984de2522626c26f33bd3106935806c987766040364c2384de572260ed8a700d9306e137962c97f309bca8d4be5ab7e01b25f1d85f00d92ede996806c96d760ec0364b3984de4d02591c26f2d452c76be5806c95db09bcba74ae384de54aa564c26f26992a96137969c954709bcb17493584de24d227cc26f09f1291e13793a8948b09bc9a941dd84de077238ac26f0e29290e1379304854b0a9403641d183a201b2520c26f26c90a8e151806c85430a84036429f853e01b214dc29b00d90a7614e806c84d709ac03641d784de075a0ecc26f03b10c8e1378322864b09bc192432784de0c9a393c72700d90c6618c806c86270c4c036472d8e5a01b239bc26f0e6d0ad615a806c855f0abc03641d383a601b2395c72b00d90aae155806c92bf09bc4af4311862201b2134c26900d928fe74c8c8694771d7c4cc4a3987464ffca424a3787ea596a427c3e5329d158632190110ac2132442787091845213e32190110ac251f456b8a3e819f0fc4067473585de2dacd1b4435988a10d4361c3e9032d10d60a2814307860364303843507d20674a3c86c326ca64845d746c38ce619dc980815b32a22bb221ac3c3109e0c6c06c806d086a10ec0a281430c0e28dc60a960f0e6a53342de8e5d0cd258b427c83d514ae1b0c339858d05b607e4797834706da46d251bc6070fbe583c39a987f0b7924a65b18929145b311451694b516c528b620e8a2c9467007c4c54a2f925a66cc4748b6a945b3a644294a2b857a0b3a514cebb051a3b2a513ce6b0416088c8d849919322443488e8347221d265e13d8996944b4dd473f466983aa006a144c669051128863898636943f1f7c0af839c8027004c8894a1d8026369a18bc013062d26c600989b09437004c5fc474f80261d3a50cc0132d25285e00990e4836b004c0da40918026024241ac01310691f8e00987e29427004cc854a1180265aba506c01331fd282e00995669413004cbb64a0580265af24ffc013147518fe009863e93fb004ca2048b9802622e24fcc0132ce120f6009883c93ef004ca6c49f5802656124f7c013341d27b6009950293d7004cd1a49e9802650da4f3c013300d256600989588dcb004c372446f802611ba275c01309d5278e009968a93bf004cbdd415f8026057a4edc0132ae5037e00980de93af004cabc49d3802656c24c5c01327e1213600993128987004c261468f80264cc231bc0130d1d009e0098026889b578cc73827d0c6d05b636f816c88733f245d7961523e10c6e1e183e9032e0fa4c4e80d900da113418d832131121cd40ce8621131610ec1ed8439229111361f4844d027a65dcc4e80d900da213430387352da216f472e9889004a68fa4e7c2972296440c1058e2285270a4c4e78e6f03fe38d24e7c217040246924e4c9c90526378410b8f429393373c769820b1db5271606c9936931326248aa49bf81b254824c4c98905260a5c77146c783f61d0c36389b9a27e26e410c821b1ce126e6a4c91508cb31964b5849b7802605fc9c149b3a60240624d6c05710a526ae90b922106c6448a1d9c293052e3b6a1d2cac9074a0ebc1d98ae29353123437f49a7802617742eb805d267e009a344c3e517110fae1f586889137306c60e8c310a7a3102398c73100d904d644d89a706b604d24d3d0b106ce40f229fc9a70a7e3fd24d3cfc51f8e0d0c7de489b91363f424d2c6ad324126868989223068648524cdc99b1a86367c1a88d809337266c69f8d5693370d0c1ae8d8e9327181c4074539a0f23fac29c8992933359549fe833f2c6d265e4cb8f4506a23caa4cbc34306ba3cd247fcd5d19ce0a1c6bf4895912a4242468c01311fd1cc6c518d2d0e621c3446849959ed245ec13d91fe8a730d7c1a98538932752c43074991932247a41a191dc93230d741a891d48a03) (ReplayFast.packedGroup 6 0x372227bc4f7292d1b363dd996e8bd7172c2ee81868b6b00fcbba96b68aef36241a18d9888d70e041e342ad855a4504235928e84430884895456f9fa6413a29ed25b228e0d4495644cda2e6409c1a7928088d70d9c80740f9a10e3b1c07c8f888857015c44d80090856321c5a6853b16b110ae02b846b085614f45a5446b8aa615045a3442b80ae2d5c0048c3086d3015c5a98009184d0cde6868cf5069e3462170c05714b6002454742d980122cc20f0c2c9059d0646c0680090cf105d613e82831dc904e68f292b105063d0207fcd0f1a2e0a1c65d40f18f2a26b2027c05715690026027800901e20b7c07f40f18ad20024027815b083a1f7c1df80f12eee04e40ba81908327644c1cd4191a63e6734a2a41758f3a1e64a524139809e002407fc5690fbe056c1df9777077e1f7c303931f160a0104ab18a4081e3015c06788530ad2056c84883253492626a067c7df02b60efcbbb86070ad2194440e841530d60e7436680cf3492626c68a856f2fad033e1928d15265d013e06782e10ad2002406796cf181e18cc2f480cf07c65e245ea40098012013c07f81e107ee03c45f840ff961a03c6027856907c617a43199789163e2b7a027c0cf00ae0f8c0278ae9181a584c5e9814f027617b42b482e32945013e02b804f190e15a407883b130ae238ca2194d3190103c602b8b0e809f641c02781a100ae2d84587805707c60ec4215809f02763202027c0571911002602b80ff05b211ac004990717e9002623582d901fe002402b80ff161d00261f183b10856237c9a398f511c6510c47088cb2f9206440c9814f019e015c2fc9907146a28c464485690c8203c4af7809f0b761f543e88131027205d42da804f0f86002442e885f066e0da40e689370e8a2fca235c0ff019e0b8602b8c1085b310742b486410bf216c402b82d910a61cc41f642d98ad219042d885950ca21c4423540ff87c603fc1d88c4b029e07841f783f717f6207416c84090ad22fdc3208651076217c400f83e305fa615ca5188e702624c84170865f0a821d645f740ff8c8215a42668b13019e2bac20a86510b2a10742fc80ff0e222b7cc1c83f70fa513361f183fb0be610b4c46856888d760e4a2a42f5a6de1abc39b40ff8c822104c8380fe83c30f8c2f8814f076257fa0aac3f72bfd033e0678568827f04fc013410b8392078481a40cf819e042cb6781550746054c1f983e32c024f4421594190bde183446f88e7268e4c84c5a865d019614c462d80970235042e1f18155320205541d183f307c60bd4a0c810a85eb0f8c1d1815518962c4a085c10b161a10741b5864105ea210407f42f5883a033c0aa83a302a60fcc1b5801f07c62c449e8842b0c1a239c712932108d617ac32e410b82aa0f8cc8040ff8bf2007c328881d2aee52743a8884c819f06841f1815502160fcc42788df268e62d417a881d1132183407f951d019e2a1cbb340cf87c6055408583f31132183407f951d019e2fda07fc0ff02aa0f8c1d183f32832109eb678ab085eb055408583f3109e17cc55e80ff02aa0fcc085884f11be4d1cc5a80cb11ce4c841f188990c1a17cc1b581a12a3a033cc9d893f18fe322c20e8be92f0e1594993832308362fb42a7922e81ff05541f9810b109e237c9a398b511ce4c84471944307c6226430685f3084e0bd406780ff15c1109e0aa83f30216213c46f9347316a239c99088e328860f8c44c860d0342109ca8e80cf099a2c4407fc5f129be03fca9144cd903a593cc9a442782aa0f8cc808a4e8217055417d810b05c60f8cc808a4885eb0e8c1f1990118962942085c42705f60bd416f83e302aa0e8c1f99601189650642f78a7515622a84320810b166d109e17e82fb05c62a0ccac8a6085c317e4426935882ab1c5c02b8c89103a0b840aa82d9908220e20aac2e100ae1c5c5f982e307c6033c55a8c89103a19441d183f30fb620fc214873b11be238c45f9443084e096461182d9201a07846408ba929a60554587442780ae1c5c5f982e307c6033c55a8c8905c220743ed883f15ae0fcc3e942e180ae1c5c64486510796109c1708c810c8217e42d88d2d28a90b86213841d0e2e0f2c02b8bf305c60f8c0678ab51912207432883a307e60b8458794d32926213a170c05717e60b840aac01f00ae6924abd83c50bae05640aa8143032a4db4268898b134e31e426680d717be363c7d542e180ae2fcc1b58ba9064a53840e481e105c243dc77893731a7e2a944a482830aed109e38b805719122fcc17183e3103a0e8cb27842718f11c5e3eb83a30e2d2a6e359993d2dfe2a6a375c6730dd5131618c8122893315fcc43447d924a23ec490890700e6687423e84c509313a6e0a4859513be28440308a12871b0e3408c4a3b882e06cc57180e3147539fe34986bd041e1b6a734c6b50ff21fd412a8041148138e691891930592473a4bdd1d124a60a0c79348d5a38622ac1418f148ee725ec2bb476b8ed623543bb8772995b1be43d649ef954a13fa364c697091e1aecc6e45e38d2e124c46144d580ae310a265cf371d660d4c7b9432181b60872158c01f00265b3c320847f267604843298199056217442f181630642132c00f89df09aa134c32083e90ad215e42d88d230f4e0c7c3d293fa8643007c009864103320ac40d681630bc617842e8933b2d9e11fc08f811b06420c7cb5b83c70dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x104ca6d83dd07b6015419c81b48d931dbc3644a2780d2289a548c27b27351b463ee86d0943f658c50f419187d206421ecc64307b1266620b8998818b007406249c584722712480d97d0555178e01885e289330c7c24c45338a662402546c097312d162e2c58568951717b462e4173863205ca530cb611a99292e06c973c9443070c51044cf8e4e133a010c08100410abe69182ae94572fe42b448db91b615a2155d633055527fe1bf9616838b07143dd863693df275c0ab81b10e9e0f240cb483582fe351a3f1c8350fc520b62ed89fe8b7b035c3a5882c87231d4c1c842b58b7a0ad24b5c62107bd1bee00f956d2c562842233c2d505a238a20e7c6fb1516119c0e793c490d703d4435993492371bec11d8acd097922ae72e8b232c6521ae5568d38858f0b1c9b08c1c90cf4dcc4f7477f8e5a13fa373ca8d14951b3602a802481f303e43668e93020e3df2366c10124c916a60e882b489df13bc433828b207d13be4339081052240e2243d2bd25823d4c7c78e768723121c373954482d73d8c1468f1e824b0924088832a80fb2a8c35a8c1b12923ae4020891b2dfe0e44d3199290f7201f40b581251be63254277416b83f640045fa89a30ece1be426b8bd2824b2a8c48d9a63177a64a434281250742306c006816b17f228aa0b5c07d34c664a43428bbd123604941d0894903f63ae455187670df205ac26b89a30efe25ac81190290206291c2c88f7682d7252437c876700fa246c0fd8eb9154605ac81198b7205105ae4a486f90ece01f4d3199290f720e4435a96ff03f63ae4551816b316e340c277416b80fa698cc9487b907221ad4b7f8aa31a0e13ba03eda6332521a145de891b024a306c006834500fa2fe4bd588aa80fb2a8c4a48eb91236698c5de9929024a0d142d486cd02d607ec3b386f900fa268c3bf928324ee040c530407d9292306c020812507421be43b38aa31d72246cd318bbd32520d142d486cd0f721a141c881fb001a1ad426b8c8d04ea2fa45648a47152201f45f6879b22ee453a366c1fb242248345fa89a30ece1be426b98b7241d16a6d3183910d6a5bfc48d8c1b00822ef4c948e63194e1ee4277cbed0c5d0e46092894903f6306c0208029001a3ae455186b50c3e1b342d48b5917ea268c37c84d709de0e441a2807d1c12392c7308e5f1bae114c13a8e65159238f203ec34509ae1d9c0b5807d241e62dc906407d8ece135c646827502062fa4636807d24ea49f47d3849110d501f6c5b807d092a49ca646cf31316e3cb25f4d1d9316e475a1c8c949183601045518eb916b22fd437c861f0b52268c27784d70ece07ec00683910f622b245e98be9191a62dc7f782751d5132366f782751b952fa67f882751d552f4e7ff8df1316e3ff21c8ceb9183601044a48b590c3e16a44d184ef284e2a8c264867f0d6a1b3431686252dfe00340bb839107c12d6630f86b515463ae4366891b024a0e845ac4a91a506398c93b9211250e2a447d44b59984625aa515d7ab12d51dfe3bf8eac9237246c4bbcc1b001a334248dc71b024a2a8c35a897715461eec75c88d492333cdc1a28eb2824b306c0068eb915461ad448d97ab15463ae446a87bb19da1fe409248d5aee264a2456c91f115e2374456886f0d7a014434b8493140e1b6cc11807888af464c9258457017a25b2430c2cf1df521161478cd5198633645158cde89cf3234647862e824b2fa42738b5911aa21145f48eb916b2472422881bd129233b4120822903f6306c020802915461d8c8e78e572326492c09280ad0926014435e869717a62184c248333123e097448c44e79a3a0a3c2734d1d9e2609dc7b74cf59da243bc147909099db306c0068be92202334675c8aa30d6a246cbd54cb59996512c6ce4c0d8b925ca2500cdc51b7a339c65a8a011b650e4660d800b12921fdc734839103f12fa65f68be897eb2f7c6c0970d32212fb630d86430b152fa6551819889f709dc2b584fb1e0a3c2c5158dd297a725240fd8c1b00823ae45ac8e572476464c925805129c61a5c249984894431b045104b59983601046ea8aa31d4200a400689491d723c742288f230d3a2f4c34287b50f763c540de8345024a3c5c12082291e423bc45ac80510d7a5eac77e870304b653b25e9c5a90c8264a25b0c23f34d92d664e08eb91baa0b3c78e4b578fbe264a5a9cae3023d2d363cd8b4b98da047a5a3c6e30c6d128635484a096632cc481d4b37966e0d741a18d90966f35641a38d4095d32cc4574904d16630d741a190a095d30d1c81d4ae19b420d446a24a8f87a64db2543d0b91d8e0a4482245b9a68e248444b890b2d2e16e4a7c4a83a74e5854d084a759a1e34741a18d1a94cb35a48594a61892601f252dc3c51325294e405943b1011294601b8a4989ba114a51ac16308260e7a518c841209d26b60fd8231125605fc1e3485d90ba03bc4e6497582fe048a49fd099068642a2108c2111ca924de303814a90bb217452948e18c361792465c97511963fe41a8900291970d3c93648bf8ff2217a44dd73b25fd22661e4965527fa0cfa442c37b1f85217e676914d1fa121364268d9290bb0024532484f8b924184404484d9ab60d446e347d58b0627d408c47d1876258823acc60727b9088689582210436448a3a2d0b1110a424a398c1431316679c4fb41cf839e277a38bccd129bd1c466ca8d5d06a2) (ReplayFast.packedGroup 6 0x9768808bcd1e7a3c04417828109f1077645788dd115223bc24995b50e3a39fa09bd101179a479c7a181bb04fe02b494a99cd105e2dd495284930056114434b84b1256a2f1455181fb044e40548d2805103ba22a4c2488ef026e118a0eec0510d7a06ec0f4891f06d609740ee925d06630cc419994ec896309fc94a882f254a1a5c3e184b11a7e075c81b90150eba19cc0058bc3191e23b41b5937503d207d48d244b1892607ec11391a508931af436e8447892624ec49e88ef10de56d405e919e886f1a5c34a869325b910c613f907a84db09b480343b784720eda214c24909610e9e7ef89c110210e766538ccf05160a4469d40919216145a027c04f27fa0e7452e404f87d22a24549804f01220f8ca988a4e8123013c00f83e30ad20e741d38a5d31e6055c9e5956d15120fbc1e483cd01961f5c1d19895150a10a4b6b88df11ce2ae4483940b26425bbc4158aaf0e765534ad6898b01222a7c0d586d915510e9e1f48a92873b0fa40048a9287371c4c3d5436d8fbe0efc0ad86070c6617a498789230dbe168c6d885a483c30e8c6b2419f8bae17240f0819f031a18740cc82a38b2a166cc08419f937e3a642eb85c90ba6175431184370b2a4d84151819f0c5218742818c6b06da07841cd858d0186160c29781bf0b320e74ab189d310a50e7621b859526c210c21cdc5950c5218742818c6b06da1e9c218436d9b5a335c67084db19b50a8e15281e10baa17248308c67101d067e5b9819f16460a920cfc5950b360db48dc839b033e07842ca843726c216642cd85d50bae0a8c1e783c9067e344c1ce8283044e335c65b89490b42338a1cdc19f0b2a10dc9b0839b177a353a1cdc5950b360db6022814b254207842eb85c9339a06320cfcd290c56067c113935d1a260f7c1518d3f178a0a0c361419f83c216542cd85d70b92067c02292a7033e078411d98ab1fbe111a0cfc61d033e18a430e8595086e4d84281836d054646e21b6c1e1181a17542eb839b0b2a10dc9b08c6706da365c6658ca919fe366c270849302762bea1b6c449074e0db42738cc886db0d141b68cfa89cf165421b93611b0e32946c584e109262bea224c595086e4d8422484e702760d145728d8689cf165421b93611a02341464984e109263012224c595086e4d8466b8cb702762b920f0c2390b2a10dc9b088ab25420a8c5e299cd1a7e31dc224896d0c5618a42cc859b0ba617542eb861d0b92335c36184e719ba0f3c1e4833f06f6344c66981e1198111262ca843726c216642cd8daf089232bc6a78db9067e0dec2498d61041e2e3a4b6d2a104720a8c81b800d332e19d414197ab1a2522ae55282a4905f3ae41514437886e20bc75c8568905f10dc2ca960f2add111e2ea85c9101d087e10f9388886f10dc2238cc5008220bc60d94b916c232d44b688ab196e0d7c6714cc58b92174c25f882f0dfa31da4b6ccb51a120d7c6e048ab8e360a3c65a8cfd06be35f2417c61d088e2f8a361ccb719c60d4c66444499a1237041a98d8c888f18ac31485950b36174c30e85c9008a052c22384bf253265ea223c59b0b2a01140a585d51fbe026c0bf9483132510de30e8437339a067221bc437008a174c2e484bf047a65fa21bc5d30b9210dc25f8c6705360a94689848d197234a469080ad088d10de30e819fb39a067a173c10305cd0ede11e881085cf25b417385e283b3076438680d90d860fa41db843713461cdc356882e886f22ac18d8449076f076406c8177003a00341f488ab086e065c0ce8b7b1346190498083b7029522ae1f488aa994f331466748ab81b213bc361c1d90e1a329c06c431d949e02f458341d981b207641f488ab0d8507661f480d91a821ac40ec831d17bd331666282851979356e913829122510dce1b9812b1ef535667678eb506a23af23a2cae90e8935361428ee09a8f47b4b7092269a8b15b46ba482f905e0dca64ac2231c2d20beceb8f7a8567325415946f18362178432184c929fa20bc3784d418b1e0362696c98b0c0e295a220d655143206ca18dcd2d063603646a08bde8637036418d844111611c5661186130e2a1bc2556c86b155a29726a0c31b088203643ce88b0864f0ecc7a682190446373c73a82971c450c6e220831b0f3a0c9c06c831d03a934e624a84911eb513e694a82831e710c6e220831b0887337ca5c80d88637036418d844134ad10eebf193d6864f695c06c431b88761104193831b1a710c9e9ae843b0886110406c83270476065c6a08d39027a13e49d18b7a9a73065c69c8b7a9a830e54bf193291a73011409593ac9a5b1104b074d078362184c4f641d999be0762681d369013933b695d8ecc99bf01140cb4a6d9a7e25245364cd980f6438a66ac6b1008a07621d9c3b3313133467b592c7052245f2661c70d194f1ac439b43b387663d0c148914a85270a4c70e4c95992a0a2cd2d4c95a0ce09fc75d4c8fa06e075c00793a2991b2bf44fe49cf89f219dc98049c982ee0034cb04869a45a21a4794429393920a4c4e74c5d8f4a1e5c15a4ab38e962aca60ec21b1ab52fd61fa842f11be239ca0593212c4e50225f6c7cb2ec11f8e1fd93ff11be64322e1c3b5273116e61d594668a23593c31688410eaa610429397990fc5131e2bf93f88353131c29a83f701ae16e40d498d70b8614425f4c41703652d6631a99bc8673689421741b582c6)) (q (ReplayFast.packedGroup 6 0x14e417e828f0eba1e544ec40f187d2030400f828901e21a943ca8d811b4e19444018bdf0fea266c3218a0a85131fd4307858d01823f6c32382890cb223b4465460f87d20304b5282af0f461fd413d83470c1e2f322c6c19507d2030402b858d0f46191c3fa899b0586214c40e8b388c8f1e8c1f4860f848e0c922c6c8030b1910766ab841c8b1b03043fa864681830fa4060427b8d062a5413d8295240514f61ae853c818303042b444cb8232273415f8a5500122a020c9c009158903062658803079e0f2420480c103260abc6ab82e683271fd440184cb10820f242048c670fde0c9437a86fd032604d229ec35f0d0d132e02b84cb01e2015c1e7856910a61bbc37c81d7055d1466b5a8f5504ee3c12265c7a310a5111e4ff958e884300dc34e84e10e4510763ae82bd051e0bf64218ffa85cf01f488082070ee50af615e860e85872cdc5708d8284c3015c2c682db0a7908ce164826083270f3c6ab80c1055e19441f481950d824dec119824903264c04cff875f0a32148c08d989a8327007c42c81930c6e175c387415585be611cc48815517ee277417e891f17e60b0c56f80952d9e04640918bf1032e032c29889d72bb62cbc4909347263e62d45ea42c382aa2fdc17e82c302622f8c320995e8587055416f984731222fdc17e891f05862cbc5f983b1227218d4b078bea8587247c5f985f1032e0674b0793ab0262187c3188beb17e2196cac3892517ce510c04c94312c3e04645f78bd50196258c9f7884a82ab0bc4c2382e3123e321c51e989105be055458880952d9e04640918c83032e14c40a1813d13ae576c4fa8b63124231ec9a3931f282630520aac41d05c6247c161815510a64302161c2f105c6247c64385f1076210841618365014e2d8c9fe819d182a18c4b0d961e82ab0bc4171891f190e17c41d882e7182a4fbc5b1814f02a90b9e17882e3123e321c2f883f12bba223a161c91f190e065c09889572756320a0dec2df281a0b9c68e8f6f037a0a347b88f5315c60f2c03e8e971eae3ae47b98b0109960b0c7af8a410d560f3c7b48f37068e3d1c5b0822910c23792173c2df051e0a2c13a92cb240a01f497e82e7008a0f3c22342e7851e0a2c9658eb925be0b7c03e92fd04ea481452090370d560f3c97a928b068e4adc5b082291d1a0b9c8df41bda81a0b7c68e8f6f0eda1c041468f5300fa3ae47b98f5f0d36114458081fb0996290435583cf1ed23cdc35d81bd0f6e23da265c04509952c0669f84cb879e132a550cbfd16fd281e31985e90e2e2bda476ced906a65e8c1478fe09087210c1af83452425210e80183471ff11dce4bd835f28ee3fa23b1d10111f2313c13b94a712f10af615e8f35068a3d1215ec35f06a63caa019c4650eba07ec12082290ee600cc3b18e8b25e646f496e82bd259d1dce8149023203e37cc7f384930206210a3b1c03306a649dc941919d24de398c15ec2bd11591196929900106a648420f4ceb900fa081c4bd8a07239207a43b1907522320d7c1e4921f16c22adc72b8e3915f6115a0f4ceb9239201f4103897b0ee60a0c2328fe911da0d4c1af9375238644045b08ab71c7615ac5508c77191e47341b581e895432d8471d8eb923921a840fd824108924732503c07d040e25ec75c87731e463bf47508f1d2b6e0d4c1af8f1522020f245b08ab71e36375477882c9140e2bec79042079d7201f44c68aa128ee09dca508f5d1eda0f2401d835f1eaa440415c8b611bc22adc77c8207115a3d9c57dc24118ed2ade1bd8229191d2a8603e898d1d723c348e88e9f06a60d7c77f910107922d845508c77191e0dec27d4aa1848208a427d498d84ea41d2219c4331196539c1a88353131929be429844c80f347f4537829500f111262498448952b3c4413e8f6c94df3b8c7b1827d1e11297e05882ae938304ec52749bfaefa56aa4c4c58d13110c5e08c89cd0662002418b498985b643824a2cd13128a09c413a8cbc92db065442f4947883658541ed493d8c0e0f148c8491f8c7a2c72485c0051145019603280632e32609a0f7c1bf038607ba47acd5b1e3d16f620185bc915f207420b945d134e06ca454c04f157921c6c9f88830a8e29ba1dcc3b910e22a840388b009123072425848839722652c5c648718772616c437c077149d20be3d3879d13111c4e7c980fb1da11b668b982911ec91b0e3ef85ff10211a563038d3f34da061a311c37321f1172624a96e68b474adc14b8f468b43086c1018e348b3317a45fa4517841e40d2245c3e509161a22281c6f726c654e227cc54f021e220c49398a089cf18cc4484175a22e05d48ba44b1a2f644241078e2688c72024c76880a80d701ec0354447a5160d4c8184333a9423ab2198c04f15290c5e0278a5e84bb190418b425b8276567a106c057009e2ada0dcd183240e09ec7b84139841a088c70a4137a20645d41078e2280f344541418ee280632f3409c9101026e00c45ba99cd00f23c041408f3880f30a0c14b91de806304dc12e9101179a00c403c82832312089c0eb867326f2300c7cd40799de6089c0eb8947206d00c609b825d0062114434981b90d7a014416781dd03d201e478082810e060b2412d8f391e760f241988f2a80f304dc12e8051041e124c018910105062da422388f522ba21c48f18079087a03d418d8c4c84bb44045e6825d05060a5c8f0882f23bd) (q (ReplayFast.packedGroup 6 0x5efc17d89f111ce5934631932102624c24bb442898512194c02b83e305ee30442b4815107ea1f5c17c804f2f7e4fcc46f88e3102a2334a05944306ee20ac5458c810b2a190402b8bf316720b3483542f9824231e45e78bf285ef0f8ca9882f7009e11fc0908c09181603545ea42f787c654c417b8c0f1a920bec2b442f787c654c42fc96f32956505c2a185551812302c9db8c068513007c02b83e3161e2bac1fa828927e65064473860b161a4c84158865d149e150c2a78b0b08de2c1a17ac00927fa1f44444429981a22aca0f4c3af15a504e6b6282190271061e27882f4819f210400940a5835e007c4f686fb06420662009c05710a62fa420081ad02c2058c2e8805710a61f6c004801f0182029400980e301be207441f80cf2d0e01bc3af811502261f3440783c704a228ec0e840a580ae214c40e80a5080206b40b1805710a615a43ed883f0ca6007c571989b03d21104291851f201a061a0f4c90f2c6d061e4cc8d8107b2270c0ca81e900f1029620081ad02ba058c2f085d100ae214c3ed8009003e03042988187053220fc052807f0ad2190c57188af133236041ec40a58a62007c06080570de2110416d80a52cf10a6602b881d10a5061e29880e3103a033e00f80df00261f6c41f875f00de1f3440783c72d0a28ec18840a581260292004c2990012030402b82f9030e0ca44298a2d0fb60bdc5af85e90c66033cabd93d916360c0caed86570a822d3c8c28b5a86070c0c0048b3500ae2d7c1f1892d124e23a44a893db07de15a4ace94cf0e762d5433c95f8819f002402b8b5f07c6297418380cf07f90bde098800900ae0f8c5af84fb169e0bdcc82820885ef002402b8b5f0c6617a43ed83e3166a0e8c1fe8a5d012e461417b8b5b078a150458d95db0606248c49689270dbe23a44a885a527b6116c1f784bd2b3a15a42b9873b0cf21df227dcb5f0c661f6c32b8923125a1b7c47485a70f86082452d8b3516360c0c6bc93db0e760fbc204432985f2061c060884109f604c40048057065208243e1895716bd13ee9ec8328886724b44749749165d0ca60048b670012015c1f18b5f06522cd20c3c607003e194c9e581572ada27bc2198187032a04f40a18a1909f6007c2b494b918da1e744a283cd0c5e240c059870b0bca1ca44164187803e181c4f781572796061c3ac44fba796030427d856907920f2c1578aa31a7e0f1432c44fb832a007c30389ef2ada055c9e58653018215a41e483cb079a0c8c1e29a391a5a00c4a2980b32d4a18bc1a18d131aa60a0c65e443382ae100602b945d10a50be602b82f910a652d420042f7812e564ca3785cd151a0bda200c0090801033e00483a3019e2cd217cc00905f21006b678b5c85f3181c00f93cb02ae27bcb6793fd181e2ac41d1856907920f2c03d82fb05f242bc3ce907e85f32ac417d83c50ff21a5419197fe85ef05ecb3088132781051e635854f028d0a6602b8c4308662d0417b8299188e0be45498401184213ec9ec8c0089f757a40a38c3d0a9e620c6154401988e015c62185552daa2df449042f98532311c02b885305ee10cc5a08c4301822574b6793d9184230f4600840102a61f5ca678c2b0dc2561c0d5948727d90a6602b8c430182210421a84fb053215042a98c35230a308214cc4fb2d9e30f402b8c432bb6249c4a88923117a18cc17b957b1712210421a843307c615a417c81c9299e30ac0c88bdf2f62649414c873b18420964204959307920c943fc827689f7210421a805718862a4c2ac843305ee2d049ec8c0109f659cc61e44fb92b62f8217bc4331682015c62180c10262050c0a28c3d09f621043ed84350a322a4c4ab87c314b62e242b4832b206e0bda28cc0571886051461e85e90262146461596952b0e24846108907230a60fa28cc65100ae310c3038519012e46145468573177e30d42f085d3097a046c1e285412c164dcc4698b888a33015c6218145187a18cc0a18c212b06195c61a8921120e53ec5f044fb80ae051461e8131086603046238b41188657a44ab8c010f860822219d6cf187a007c30389ef1526055c9e594b5188e13eca108187830e0f143fc856907920f2c5b08323086513eeab680cb00ae310c00f813d028628645f0860118690d4e73696351c350ae62708ffc84130efc5ab41dd86d63ae45b08379156e00ec10482b9050647242b591cd1c76083c0ee42b99de223f47908f1d1baa077602881dd29c5082614784fa80773ae422b898d041214647868f671eba378477c82b9007622b213bcdd104ee11944c694a084ef37441a9828304ee14f21a9d1d106a625e232cc65911f1115e791923b1cae38e422b468794865eaa29ecf151e4e0d4c75042bd857a3fac141875c88cf14f413d42d185aa0b4423381051ddd1a0e7f782831d5119664c180310ec60d1c147897a8c8f0254d36452181e61484b21460f9a3633dc1a98d308c1b424c4be8fc68b27313403c458d99920d44671434f8b1a164c944834f205d164e1b38351201516368bf8fe106a644ea29cc07b28aa3c3c8718ecb20be3ae4d2f88a685fb0bf43ba876f22f90bf68b6876922dd04963c6812485db284410e819c85130f8c9ea4147b2821834176413f828e04fa130ca1914210306060856881e3015c75898e901e20b6c59883430b2503c602b98e904c1030606080f115f6319c03e8d57057a) (ReplayFast.packedGroup 6 0x14c3ce806b0186033c3fb87e92ce6066430d861d00620e94bb181651c5a1a341ca4031a07a42bc0188295079e60d47524175a07a42bc14a8ccb02e902ce059977682eb40f48578031052a3334c1c40798182002402580530f3a01ac06180cf0f4e5d5403c813387a60f3c6118fdb13364db203cc0130012030403c803104f632c457483a508ce0d7442087df29ae4f5c0ba85010bf216ac24a848f0346387a067c1d5178a40dc0eb8031001619cc1d281f50875030e035832301ea014c3d387910f3a1d9c00480c100ae030c75c81d528a634fc433825d206e075c68f800b005219cc34881f5019e04cc70481cd0506064c7ac41cda3f6462c72188c283273bd42f18f60826704cc0c984db039a378c2298dde839b0a0c7238a491c89064e72082831bb904ce0998683032631ac26f8d3918b5064e09d8b072d1e2c3a099c4db09223142067ceb9019e04cc7b58f5d1e1a3be47b385c91bc104ce75c907502663a247418a491cf504ce0568bb925b646bc19a92d6819f38248d992e30bc64b4a061c00900a61e743d3806b087e1fe43f8832300965154c2e83cf10be0654059839f136a046c8e398392eae34aa059c5d70bba60e2035c0530f4e1e74025801300120c7c03580b3048a1fe4061945507a60f3c611904112da45dc69282f7293a1032061c00900a61e7403583bd016751541e983cf184614fc3a28a75201a198cb1597aa80d7014c18f81fb0f4e1e443ce87670096004c00480c11d72067ca2982270472246c0598195154613fcbaa983900d502ce16f83e3016601ec27f9673079e0e540618133019e2a7c90c850707460a22099c4ff00ae13541b482e12c263a8a067c5550a8e2aa2061ce090c22433cc5b90d8816743ac86390ad20be602416a8ada80a702cc02b885300961024c4d8ad7064a2074328801300120f3c5648c23001a0074806814b299e0644029823916421d72059c32503f6015c429804b0812626c56b80c128aa336403d8ecb1d72514c11390d31e1e417c052c6970891014eb7487f9069d012e02583cd07960f240098009003e015c052879d2e9a36044ea8da710a6135c321863f30d620c40cc94c72c566444c4d832504de0aa40fc8ae903f603cc0598245023613dc68980c300a634da061c1cd15221632029ccbd19d635540298c9a81674ec44cd8991085613dc4cb9146814b012c1e580130012030402b98050166214cc3583250472029401840b3b00a514c75c804b07960f2400480c10f4e13fc035831f178a34fc15e846b09fe01ac07a807b20ea62c429c82cd20bd029644499310325012e02b883320ed00ee06185d300c218bc05985208027002400980cf27fa0f1c3fc804b01ea15a401d83c9079602943ce824504720bdc17c40a58ad200ec1e683cb0792012c0e780cf00121fe440287f101ea029432197d6814b02940cc82a91609029607a801f055e2d8413b962b008a0a8c4e68903142500ee2b4804b01ea004c00f81b1036659542f0816100761e746268133014a190c1ec9143134d04ce6118d5f16a102960d885e10182033c00493fd078e00ec12288050ad2012c07a8c4d098208bc11c80130f221e7416f81cf0742015c1f182f9119232c414482d117e500eeb2a81b30ad2073c004801f0076052c4688d072f4e06641f08643113219dc4d18a4114bd00ee0d881610bc259540d98569009603d49fe8013001a03b401d95332f5602943c2852729fa18b44d19640814b03d41ec97d68077004c067800927fa06cc0d88161009603d400680ed0bae15a40e787f90ece194c060879b0f1e146c2af803b151e0114157403b836205841e380a5079e226433f81f9055e37445b0807b007502960fd885f16c23ae41148033014a04cc09d82b9041a14f2099c0f502660b9417d8ad882670c7429e40a5856231ac05e853c809715a40e780090026033c1d093fd1082013c05283c7063e048423f81fb0ff21d9c00f80c1093204cc1e783cb02ee5eac56481b30e2a341c33a8935032a0234238804b040e00cc15c82b102762b7c1718af685730a3c7538eaf1b963aa474e8eab058a0b3a019c03306650ac65f882e31879081e02b853d08ca081c106813b18d62fc46428c75187a0354640420d85722f4a103c05715be2c2c5838af7161e035458941338026033c00493fd078e12640e780a5063e048423f88050fe2194c00f820d040e0654158814b01be27b42cd83cd026626fa158c31f011a0114091879b055d081e0e780a5019e00249fe83c700260c7c3fc801f0182263c4fc81230f360abc75c822904ee081c1e4807b08ad083600f838d0c3e2812052c01f001a036c06f83cb0149013e1f18ab11526013c1068bb51a91073e0098841056222a432080cf00124ff440280130ff2549c00f87f11d3615a42d885950ca660e4b6382b1078e073c17c879d16090be62c982ae839f19042b485b10b2a073c0c39454839f14c432085690b62007c41083d105ee09148c682af039e15e217bcd59020a0bd66ff8df706a23842144c54f0a0e352463541dd9a4637440ee827684e3315c61340cfa7fa002400982f5019e2bdc14486410bf2165432985690b6260e481e90fb20d61e74138907e8513015c6218c01142a30f2067c2f5019e004c00480c105122c4c02b8c89182e0bdc50a8c8485ef015c644856902a217c41f182b1157a)))) (q (q (ReplayFast.packedGroup 6 0x4642db958d0169022e00f8185011626dc01d802d077e33bc0be809700ae520c303874f0fda0f0c0048569299e5b3cbd786630d16066446d861d0bca02d4d1488370796149410e40b58012106c05a81c9162a408205ac41b001240848b48eed2302442416c84e1154100ee02b8185028a198c0ca801f0c0e27bc0bf802d315603d43fe83bf078605a400485690076106c0c48325016a176431397b707c207ac5238d9f023632743cf8a00816b06141e183bf00ae106c2b48145032a00b4c5587fd0c0e002432581cb30720f843dc80b4839705fcc5580091122106c0048b151b51062620d800929c204644d68b151b5636a443191f2807715a40ca801f0c0e27bc0bd817f00ae00b4c5587ed078600243289a29103a20dc1e5803b02460abc4a284f70b1500ee19287930075061e35a81d70ad106160c380090b9e5c2c0c2802d18ee15a20c3c057005a520c0c2c00914c9015e02b80d9005a00241e1880b18ee65c43ec958113660364004880b18ee344209fd2df0eee4b6202bc0092b0200b42b4813f1a7e015c5b08afb2b1e294a09fc5690012560430380f1027a04fc98083cf26b605d46c087990c7105d6004844c807700ec08d413f8012102a078c0090add015e004997112a6202a016c60700120f1401680571016523c0c582432031015e01683c500ae061205ad9110899015e004856914c200b41e2860703122a0c718402d878a007c0048195027a050c0a28d2d02ea02d4d1c85cf277e523cac495bb08ee002402b86631456568c0168988816b05d400f83c51a5a051409e81950012181c02b8095013603c4ac49135101a64f41d386f52dfe648433187cd14561ee415795a31d6202d416d862f0aee1a02078c7d90fbe0cfc3ec85db0baa026c04a8009127a0f1400f813f01e218bc05a84d3191a0aba09fd929027d03c63ec801f030e1be4b6d87eb13b61c2407841878fbe5f620bac3c5028a06540048607030e673412484290baa176c0ba8afd039618bc1e983ea839705140a18187013600241e28249101656340ca801f1a5a181c214817515fa568c33a87db339a025452b8057016a13442c298fb0f520fa45378568830f007c1e28d2d027a0024303931f3472173c9df948f2b1256ec1db93a70286051423b956514ae065400f80570cc61f3451587b92b4665ec1f484d10856160c5bb41758012453a09fc3c5001265c440582430b9d04ce57b8b411802310c98d8c4681a7472c13f8f1e819f002406c831b0182583c0ec40c1818242f4845828b1d950306060829714510306840828f1d8102ce32184fc80d755bca5d9360809f2d4c3d6400987d20022018c13f0bf6295a016c01f00ae1f54091401393ea160a004c031019e0024009856900fa013c1e79a4f005a0104a5c404f8c1a013c7e883452141013e1a3835f1f8900b60169a4e8027033c035823f001200c40098569139200b60cc864317be60ccbeb4013819e01ac11f8229001207ec0188013018200b42b48eb900fa013c1e783cb299e00cc0c8878f099602c4bd5867514823514be2404f9d723f3c03d8cd91e1e417c87690d30d7a674a016c5690fe21fe4067806b047e08a400480310182015c75c804f10a600b405983cb2b3902ce06783cf00ae214c75c800900d600c40098833299e0644019402d9f9e01ec16e80d319b23c3c82f90ad086e1dec01681091185013e099806b019e08fc75c942700121fe4a9383a10062004c06088410f5a106c027807b0fa642b4280404f95c6048c4e6804e8013033c01882a900120f3c0e740098012033c55185688013033c00482a3055201ac0188187045202cc0ba81cd03960a7a0eed80f27ad073606780310552073a0c3c0cf00120a8c154806b006203040e6823f030e073ed278568830f0aa414f8c2307963ae45478d17030e34aa0e6c0cf00120a8c1548031016605d42b481cbb49e0a3c0ca83d319762ce20c3c845193105d684f90ed068e42ba0b2c64f304104ce1de806a819f15a401880cf02ea22fc018816481ff1fe484740cf80622c141e780cf2ffe40e483e87f9068641fa067c03101fe015c0e5881b10a61e143cd8b0507a606540608133050e411c68680cf208904ce01880ff03962c141e983cf032a206c65c8d59030e1fe409941cb80622c141e9881b0e1a0654004865116725eccbd541a38232678408f41938c862f7a0bac53f02cb0f3c58241338062206c58283cf14ea1d142c584d700ae214c3cd8b770f0a030409981cb050e24fc76484531d9904ce02b88530062206c3cd8b05079e2ddc1e58eb508462d340838330819f412c0c38a51208501ae0358568816767b4847406b80d600c405980cf03aa2a9469f82e6819f2c14061c3cf058604ca059c03100d601f405983cf1846206c29f8a7520c22a3a059c07d160901ae018800901821fe421f87f10ad2033c03581df160a0f3c1e58c230166217c1cf85dd151d01ae060803100121fe421f8569019e01ac82980c32069033e0ea8aa51a7e0772061c2871d6d01ae2b480090ff211ac44280b300d634c43078d1b1a7e0d4468740b38c5634bc68c83e106a2075468640798c3618749c5406b900a4e2a029d0471f9a0d9c873404ba15641141ad8fca806315a400480c10096014c3ce806b0186033c03c8031032a05d40ca8009074a1fa40599454806301e406080090096) (q (ReplayFast.packedGroup 6 0x245dd439b80124a821ccc00933290e5e0048648872b002461d42b580120ad21c6c009083d0dde0048c9e86e300245b54369801244f21b3c0092d810d7e004955286bb0024b3d435b801258fa1a9c00927550d460048d84869f0024ae04347801250121a2c00927590d0e004868e866b002487e4333801246aa198c0091e910ca600492bc86430024739431d8012489218bc009216d0c0e004915284f3002413c42f9801235aa17bc0091ad90676004819c833700240cd42e780120f72171c00907b50b86004922885bb00248c742db8012489a16cc0091d810b4e004908085a3002470142cf8012393a166c00907bd0b160048f82858700247cf42bd80123d4a15cc00925810ace004929a8563002473b42ad801248b20c3c00901b20aac06781868557002422142a9a61202f4475416b801205ac7f28f4a82d70a5c0b542a7a4860a2c7b1426d801209b40598f7a8547002485c429f80120aaa14ac00905650a3e004858e851b10541b84289801210e2142c69904064e820cbc009032d08ce1b78232840f1af4450885b28da53d209cc009291900e606c803926ba04e201cc009138a03642d1803918aa0a5c1038e8c8073036401c82971da10a0e0048197033a187447941fd801235ea01ec009007a48a40fe915683df00240f787af0f561b942c2427d82be0e6213dc009218109de00489bc81f74ef445d88790156142407d80bf00020b4a13ac009217909be004960e84bb330c8ac89d8848f002412396b884930024b6140b380122a8c155870d17f25b0c3cd86ad0e6e0e7465f864318462ce405987b90b5e6442123c00911ea0a141458ee2845f007c31b422187ca1a246218c2b184207242a3916b22ca3822106c871110629a42aa8b9a83d7002485d41d5801242fc876828d211d06e61e183c50645067e00488b0832738ac5694191808e668209cd205052e3c4a078c00934ad029629d871680fb27045584057807e015a016c139005900ce1108352805b5b140168e2f1c3500b610d883a801f124c8ff4009806600242b48459005a003c2b481910066002475c8c6700fa3fdc6fa902520561a5c7598d0b033e0a0c056903117721ac4813879f0326359a03ec5690066002415484e880733a3496f92f51ede02948df402d8ad207ac01682a9041900b60078569006600247fb940f2009003e2b480f1001e01f40f5400f848e03c4098856907d200cc004800f064607ec0168eb9177a64a46338239007206e40ea8767045e62dc24984d70cda268c49d843d11de0d1448c9965251508be0c880091ce20d1473341d58ad20fa4c4d41b980124aa41a2927a807300249598345250900b61f48569001e0c8c0fd824701e2198c0988033001208bc4d2991120c2236c5fc851315a21ee426b84f709e21e642668e6b0072265436481b8801f091c0788131001e15a41f48033001209244a4802d03aa0e94718915123d6269413e90ae8493091c07886630ad200cc004831f17f213a2078c5690066002444a822f026215a4004856f001203c4552422f845e15a2123c64129a908be004803309d1081e11192f4832306440048ed083d700cc00486390ad1075600783c683230644019800908b215a20e6c7b309fe3e1461441918066002483d99cd0012424413a8568806700cc2b441778fbe1412061c1cd25ee4bd43b6924e811700d444d403b9c4e040c776403387d2022c01d870d07a600cc35688db20c228ac32187990f3e2ce461181770b96176c2ec84fd001a0024007881103220f1c1229a2103d659cc23b403b818625dc01d408b81860754045870d11b641841e986431671022e061807d0115075600480c300fa23fa061c3e90067030c004803307da15a20c8c3bd0059030e3868009006615a400783cf01861abcb6397ab2c560ab2061c70d018615a41e9801f00121cdc4fe86431012213c9a185cb12bd030e2b483cf07a61f0400f80c303221c343528b471a95030e0198569018600cc103824700590646019808b0ad100ce2b483cf001227240c880f10066090420e4033801200ccb8f83cb036106460ea8568806715a44e483cb0ad200245308eb934520f3c0ea80f1062e02c4bd5867514862904a6780332f8a35d40c8856d2d0908360048cf4840f15a41e983cf00122134156871118464db20ebc14b238a011c4cf41cfb0aa274ca6e41cdb30a49543b4877724ad072e0229298837b0ef4361419587ca30f20c4c39b1cb9061e0de8868830b0fbc40e82a682eb289c70440f1847a698203dc6770cfe1bfa02bc5f92e0d00b62b483e9005a0c9201dc00907d900b62b48009005a075445584e8805b15a40048057007600b403d83cf184634cc5478bac807700242b480570fbe00ec3cc884f032a60e422c4057801234d201dd4cf01e21a2c2c5402d801243ba007c03b0012003cb679a00801f015c016803b0ad24e9c00797f7079e1eecb67991102e905f618c87b28077015c01681870ad200b40c283c300760c8c02b87fd0fda00240be817f03960624427863a8397194c3278ca310b906260c283c302fa0654016803b06460024c1c863882fb00245d640b5872e61a2045c0090c7500ee02b802d030e022c303801f00761d3c02b81850ffa0efc1e1802d001215a4a6796cf0bd6192c2c597a7016a6014d1440b58bd6162c3318e3708360f84bd580b1001a) (ReplayFast.packedGroup 6 0x42a00dc0391082065400d938f078d006e00980a510821f6c00f81a913d620244f486ef0f06006c41e41a9832a004c42087fd03525d9c3d588192d9e64420d4c039035206543fe99070026007cba281fd135a0ad43ed88410ffa44d40a281310eaa1d44328871b01661e1c2cb872d098a23cc40998fd0a4a27345588a6714d614cc53441fd8e9a1d440d48013014a21043ed82b52db207145d641a9832a1ff405288410fb610e44e54195803e0294abf89590f06004c15a80a52afe06169a8819680370f54157801b07b5042e1ea8bbd134a0aba009c841271e004a077c0ef155a3dfc1a583491eea62ac7bc4013908209ec00f80a5030a065432888410fb6279c40883c50c96202400981fd021611540d441fd908202943ed801f13ce20440c283c510122b34c5586b505365dc446a99210cfe0d0a0d4c039171266a45cf8ba916e22e840d49701163506e601c82710a9e199a085c01f014a21043ed89e7101220440c28651078a192c0858a3106920d84101909d2c2a3f32085d03506920d8482a96151f7d004e01c83c5037225241f286890026042c5f041858072210405287db003e279c40899a9078e0c4c18f827b07ca2a4cb80881d106e310c5a081852c9e1cec4f08c34831300e41d283c7056502960c480a503fa0f9422a40a5832a029430186070bf266a4674873b041f31bc62f8b0f190219c463c40a5814a065640e964e814b5c0440e81890bf202940ca8c6b17e22d740d48c74832b029442085f904f600e40ca8454814b21040c486030bf2029413d83e5058e07de0778aad1f250296420883907de55dc39d81890c06181c2fc85e7271e07dc10780a518a22f9c62c81a9169d029631980d9160e0294634420f981630244ce8c0683ef18cccaa941907420e8c2278ae50651062630186070bf2179ccd49907103a593c01c81891841072601c8c42831300e457b8c43187a30d46008633014905fe01c8c3c82eb1c9c0c44137941206244fe40218072004c1e380210c820a2421d8b1c804300b474c802100262cd46078aeb163e3042016c0391801008600f803900260e94010819d0c62065c034813100262bac64b8e991821008601c819726762de474c83fd004206cc0d7811b0232178409b817502f607c43a18853106614bc016417b80720c920bac31908861e7c19341378042065c08c843905da34fc14d402196f2065c74c835304de038cba18021005a4dcc9a88747063204540ba84bd164900b601c8e99005a01ec3a18853026e1fd43a24137a6021d7c272407b88861312010cd3f0526268cc88847e8027004c00f84cc802700e43038197003e050c09e8e9903ee05fc0108d3f30525fdc1378677260201ec2158b1d1c9a292c21b8283053609a44ba8119273a004a03dc03913d2106c2154021832e07dc0bf8b7906e2008440187f308164c04c87807b198e04da03dc26f0d0a19dc00f8143027a2de4397807b02f62c7413c861b04d24e74479417b83921ccc8c04137900611ec3cc83ed063100861b8819703ee05ec0bf8607027a2de41d987f1072a3274237802105ea0d44bc585d31aee0d34883820f22f1008601c819703ee05fc5bc860706e23a6409e83b30fe20e5423789ad028a050c98086770d0a1efc137847904421cbc429813704f20f541f080210f7904de0e48733026d088601c83190f4e347c110439582f61b3c7e1835186a20e521d9d35b08150dc60cb81f702f605fc3038b790ff21fb43fe961506e21b3c1ec8395873617921b8c46f2f1612c20fbc607032e007c0a28b792da209bc4c5819d0c3618741b883cd0766644433f87d93006268c0fb8bb7063214b41ca8457a456047a1d9c197028a007c1b883cd0c0e5b440ce8621131609bc5bc82b507661fd426980970d8d0ece13c845704d200e41d98733091609d222bc0392afe115a269c039003e1a9c3e6807b13ce115a1b8c039032e007c30396d11316050c74c8d3f03b64e0475f8bcb2782214c134837089a300e41d244cd8c0e27ba153c039078d013e15a839f02462bb4027416b82d60a9c13a441f80725d2a203d6550e2a51c4309841e86373a645f941d78252075a155c62103390766098819681b31b841b29586819f4ccc13c4039819e036401c81d907d9096633a999883b309bc0ec41879ede3eec07b8e8c8073061c18d80d928a609ec6338eb90556101c12c8038880f132c1cc80d9080e273c0cb44cb886e0672004c00915cd0556004815481830024060418980120622176c00905d9121e00498c088ff0024311446f801236d21b9c00906e5119e004882e88cb00246a3436d80120db222cc009090d115e0048946864f00241934453801233420dac009036911360048a868893002427744438012317221fc0090b5110f600498d0858f002416343b380120eca149c009052510ee0048a6c8873002466f4437801225aa215c00916f510a6004930288470024962441f8012244a20ec0091ac510360048668881300244c3416d801205b200dc0090035100600489aa846f002411b43fd801263521f5c00910fd0fa60049818878300241e043e38012370a1f0c009142d084e004821287bf002441a43dd8012376a1edc00913f50f660048da487a700247c643d1801240721e7c00919f10f360048bae879700247e443c9801224021e1c0091a850e7e0048e5c873b))) (q (ReplayFast.packedGroup 6 0x2fc420e80e882fb0ec40be818919122af42738319083a01a4b2c844483130ec41fc818917522ad4a4588df013e23345af83ad27fa00820c4d447163e4c3c49688e92e2e2de49fe8b1a82fb2a145f99447163e00840bad3fd165d03be00980d1076205f409d817501dd05f66408c8517e20a641fc82ef18ea10bc62088e718d64c849844175802603441d8817502fa32244ab930f09ce1f0c49280732886078454593b3182d05f617785ed07f20ce4217806900e6238c47381e128864c84301969902e24c3c2e2975b18f105d606883b117e607dca23895700e62f543e193b303c103be06883b101de05d40c4817d16e201c40fb418999122ec403884e682fb5e3c17a8ba882eb2e94642978f17e103be1d8813102762e946408c8517e22f94074d48b0be2233cad040d1961a2b7c58782f51625032601c80130262032407481e1299201ec077801b1016179c2ff83a102fa05d43218c410e5a06240fb80d103260644175841f15ee145461a40d1962632246428abd18fe1554aed80d108f906460c8819283ef2fc456f84e717e5064e5588a4f09ce2ad20c8d78f161e18245854189807229cc5d88ad317122dc45d0901b0e7905f60be819282eb41bc0f0817508460cb4748872b06c660a47134175807231ac73e8e910b3e30ac5548c7317d60ab463740ef80f6032407494c90dc606449a884430cd61dfc077879908b23e140ba817d1c4e0d8c748417d83c201d44374175841a2a9c70440ef8072007c15a88b910b20f1c102820d07a501ee06480e9299203bc9a8807a81df107418c80c901d24faca648013101603bc3d5872b30520624442840a81df0c640ba81f7056a05f4c14856d2a8503a630186f700350326009866301d21cb4c8897db0cfe03bc9f5831901925c243b284c6819362ac18c94c7322219fc0fa872d2fb62694a6480c9031207de3c384c4819300e40f099110cfe48ac3fe847b01920f4c4d08b89084a103c24892a8831300e449587b1171215b45d88b9f17522dc406a8ba081df03a4356843a81d362ac15a83192aa262ac13c843b0d6619dcc7182b50f86004c09880e926020f540ce947103ee5c247098039149a0ee437390cd12ae2cb2074c039298e10ec33981f50d661a9cc7198ab2c5603a49fe83c703120e94281840f31de0782074c76701d203bcb8483248877638cc558663298e58ac00f87670f9a64844fe867f03ea06743219629087628d407480ef07965c243fe832583c20c9470990e921ae3b44c5c80f70b2110ee01c83c7079503be077827a816f009c13480b687cf025c0f043db8c3606721ecc4bd03c10ece87490e1091e435a04dc09b03c10cd641588290b76589a0d3c53b10ad02462de861901ae16f40d395d70c2a225c2e08090865356640f043259bce3e1c2498f8a863f5fd415a42c5873e0a7c157c6b10e5d09de01c832b1add07860f08c6100260aba0f0cbe7063e07841628c5f0be20ca40a883ab066a09dc24b884711c6239ca21932102e263ac19241e183c20abc20b93cb15fd07860f08ac103c20c7c19a8a5906520abc59483f1334a317cb678b9516910e56aa680e51316065a13bc39504ee0aba1cac1e1169d0dc62dc9500866b07845a7801f04de0c7c1948353066a0eac1628c5f119e17c432d892d11d2508c5f34335899a2bfa10ec81d082e0e748b087bd068d078610e8c0717ce0dc457f831f05e20cd41f981532d9e316c2f481e086e30cd418f83ab07e60d460ec80a6866b0abccd48c5e8653087460342c787ee5f7a162d9a9055d087610e82af855e318a10ed9a9043a4fbc5a7831f18be194440e826f082a0b9c6288b1f076218d462d913905671904806813118462f8a10eca0f0fca194457f99a502b6317c15980cb058a5b3c0ce8c5b0c3a0efc303931f28421cc41f5821d0c8e09a2162d3ef153e2d3c0668be685670acc57f8c5f058a06743208c5b077e65147c042b395fe06740ad87e50ca218743108a0f077e181ca108731082a02c417342af863e0accaa882c7055d0ace18f8e9905650c9e09d83b106710c9654b813117c90c7e01c8c20857b050c0cb42b398be0acc60382bd27fa2d3a15ecc6117ce54dca56892107ca2d6418f42b3857a0acc5a742bd87460af457f85f102aa2fd2157cc5f180e0e8c1598b4f057a2bfc15785f1153e2fd41778be6857b283c30396cf13de0af217ac63305590ace0d093ff0566248498796cf18b50b1e62f82c731e62d3c2f982f5153e2f9c88d8a7f07ca0c7e22a8c5085eb056cd248b9317ce0ebca4542c798be2bfc9fe82c70c820ec45a782dd87f6312c05383e502622f8a163cb4f163e316a15ecc5b153e18cc1568be685672d3c98d8afe855f04841378c59055e301406a8bd0855f31446a88be6855b0fe42f4930f05de28ba149d56d2a9a0664072898a851300e4c4d427188260b9a110c3ab17e908560a985f1075635920fec0390c42130cbf08853280506a617895a88083010415a41a3807a0b7410a8334832b07141a1410b855a040c15e40c986520ac424882b8814b00e45c4401b8072118a009c841014a1f6c00d86f910120324009865119d21d443aa9701103a54f408582cd032a5c3c53880b12e5e03cc1288061259217920cac6510fb60294009801b0df221040648ce90ea21d54b8081f7073604640d183e7032d042e00f9615143a) (q (ReplayFast.packedGroup 6 0x8dc0cb898b09a262bc79f82b50232048c2b684430f365c3c0bb438d823208dc0cb8bb300fa048c1dc8353071a0f1c1e789d701be101c21c807b0f360ad21c6c3c9071a061415a870d04de68121e4c3c908720a7a1c6c38d0832276401980a48833065c11b83b9023202c44c58353056a1016c8d842a879f15b4b9883c7873e0a7c3cd87971f310ee608c805d263a005c0058345032d0ea61dc83ad078e131c413844e823304644e6807c8667092466a8cf48347124c18e403d807a068c19942e985460c5c24781ea85bb15fc0f0427787fa50c2035c73900d5099e02b8d0283c7101446c885b03ca078c337800504cd088624981e083fb1064a3f95411432166c629418b9fbe4d440c54141856a605414f408981120782053c59b142501f60a08abd00fa2a243eb847b07ea09dc0fe83a11d322ad42f8953107ca0d2c32d860b0c6a5024554850312cd01f613b816903fa0e840a08abd08f6088455a93fd14ba0fec05381312ce601f2110d551044109de5278e99156a07f41df83c515120ea453941fd83fa2ae40a08abd08f609dc54483a3279a2a1213bc1fd04432ae40a08abd08f62a1439f82210762288c9fe8a5c8443050455e847b149e141474c98f315622ad453b8a5c83fb554455a8221151207f4527850515624c3c49688e904ee1454539427782822af423d83af29162a120fec2772aa22ad40fe8ab1261e248c36f86330be205a41108a890fbe11ec20983b100fa4f9427385a50f86535c0f085b30926124437c95b325561e9c1e74277aaa22ad40fe8ab1261e2494a21847b29a629720fed551156a050455e847b0c820ec40fe82dd14b907f62fc86410b2a088454487df2aa205044c0816304ee104c38c87e703f909de1108a8902c6194c2098bc88443554455a8141157a11ec13b8a73075217c41748220875311ec1d48141157a141455885e917ea0ba61748a8484ef050455e9551156a260413b8a4f084e141455885e92bce29743ac815704de67ec06a81e0884f18cc213427788f6050455e83a30df21f5c1fa9551156a26042f8953110fa0d2c1f28531261e196c55886310c6a17e45548be513761dfc41685af101d050623d827715120e8c0a08a4f00262ae454299a9156a508c4739321261e2d644b08ab11552620c0f0414184ee2a2423d8a85028224b447488470a2d0506cd48ab50be2260498795010cb62ac42988635155214645578141278a07844b0851115710506cd48ab50be211ec32d86351552146455784c90c624c3c558827715120eac54283f1026205040538a5d24c60e7228cd9a9156a54042a0851780262ae2216d4672a0109de9f7847b3352297455a8a8507ee10b453982e904ee293c289c14f0be20ed46b24277885a2a1423d8a7305d24fbc52e83f70fca056c0098607077e105413b442d88f62a14009815527de297423d83f70a26293c0098ab93352056c55a85172b2a55c48b1808f03c2258449688e9085a0f9440e98e5082a0f8228bc131028a2ac498786330bd2255c496858706b2230228ac3bb278e51ec9ec81e1156204c413795871551144e23d83b1077a1054853450989020782283d4c103c11416b678a4e86eb17f40f0434b82a2248449288cd28860dd41a58a7a8a07510c36b8be489d709ac13484ea8a0308b442882b483830704005801500be2832092c655147d00e601c812489ff00e460f41cd8072073227ec039166513ee01c8a06826700e409944f7807238fa278c039321111ae01c846a89df00e444444e580722d0a26dc0393019135601c8c3289a700e472644cd80725d4a263c03917090c8e01c8322865700e419544c5807230b2261c0391849122e01c8b3a88ff00e4613447d807227ca23dc039152511be01c8c2e88c700e461b445980722f6a228c03915e1113e01c8b80888b00e459e443b807230c2218c039187d10a601c8af2884700e45ff441d807230e220dc0391869103e01c8c4487a700e461543c780722e1a1dcc03917050eb601c8b8a874b00e4577435180722bda19cc03915e90cb601c8af8864b00e456542eb8072214a156c039188d0a3e01c8be0841f00e45ec420d80722db2102c03917b907de01c8ad8834b00e459f419380722c9a0c8c0391681062601c8abe82fb00e420d417580720b34173833b083505ce8cd821b0a2d05c61c098b881e310c476840ef833a00e4321863d0c3e03a407780f117be1e243cf84290f3a14ac13d83e5188630ac61a8535089903c60748641032e03c40cf8a431a7e2a8ca298c6704725eacb1585cf132503be07781710872290433a8a4701e105c60cf80ef81d210a4b7e828e81d30304214844881ab04c406a958715622c344eb8b5c81ab2aa458389d716a9027e1d881690026027c5588c81190a2fc41fc80d506a22d7206acc85024209bc63a80d518d5027e00980ef01d205c404f8bf3288e2c7c0ba8bd482e304ec6448abd04de1264222409f82760ec41fc8171156a05cc5af94d3029e027c445842f268e5b7cd224173824209bc24c8c790e96083a0b8c3f9027617b418986f903f60ec43b394470c662c7c4ab930f0f8e1f144908923124a502c36f94430b4a05c422885c50b7e069441588170e761d240b9897f1512297447b83bd08260f3a0b9c45b02e658e40f0958718d204845aa40e9876203a409d817c81d32ac45d28c81190a) (ReplayFast.packedGroup 6 0x646cab780e30ec2013c155829b2d92008413593fd01e624540fc812104aa030c08981cc8243090c37e8dbe81e70bac0c0880a81ab2f7c34384e8816f06743208197016e011437d40b785560ddc0d781632ada57d474c82eb009e065c1fe933b04de0da405b803f1ae207c415387430149013e0ce86411d32065c1fe826f009e5f74071812104ee1784294852f05d6078483790512dca0354c67814901e609e20a4c04f02423a641fe97dd0bc2038c294819d0c8209dc13782eb0a5e414406a98cf05560ddc0cb906f03c2011417680f3b23a084206ac26f00420464243823f0281013e74c826f01e60c5c01081230132013c1758148809f0c5c11b819701e6048c027829f056a2d2c010809913ae06743208e9904de03d411b81e103420352027c197046e047c06d8021024627e4095803f05560c640cb82371d32048c010823f090e0bac04c81e113ae0674320826f034203d402780d5813e035218bc1ef1d320bac3b0884b21e5052659290e081e706743208e99032e0aac1fe933b04de03d40a481e10afe0bac18b8117022a06bcafa94db2ada0ddc0798369016e0c4402382a703c25984428874309a23eb473891512cd24aa21b4cbdf07d903ce022956f016e03ccb304317832e05240f0857f004202641998e9905d608dc4eb819d0c82646c137956f0ec203d426589d910960c5a199c021267609bc15a814130264d149fe81f88293065c74c826f091a160c0f7823713ae067432082ab034203d40a4804532360c6406a80c1013d035606a8b0e863f121c94c87aa86336584166414983de0c640ce8641032e09bc246906f1d320ad4221814904210c660ce8641032e00fc08986fa862f495c9708f7110f64bea170cc6b08621074211846f0fc20812136c12b04da203c9eb9616851340e46fb80fd1ef10a0e7088f91211d09b62fc893682172724150403bad2231b4150803b04da0d2408582b084db399c90a81031e6d00ee01d913084cf18140f0425d86a20724a62802c84234c9470940338066325489582111c4109660f9838107161d12118cddd052e39ea0f7c0ef063107ae93f827a83bb065c01f834483b7267c0f041d78c6654420d1d237092649020c1c5f92772277a0c0c7c113b503e607a828881e708f40bd40b5897e0782051cc6d0529017602e8908810b15c40f04081860e13da03dc2d103d6124c18b4061859e068c170405d82060b6202bc25d05410086030819700ba00fc74c807b01020e6c02b802105d619443ed961104de0d1405a81290952203a010c08100c2065c02e803f004234fc1a282b5025609b2010c0f300f6210402e81970102015c0428061007e3a6411b83532992052c37b857f025204ac07c82b506e628243c2872b0f864e441b48197298e38b406280210272028c5d0874b16e1028e56a8bab01462e9a09cc3ad041a1d2c22740f9b1564dcc99b880e81e701ec420805d032e020402b839b010a0f24030803f033a0d1430d8641002e04a4a6485b50dee312408f937903b608c4296826b31564dcc3d6880f2e1263ea040c08500f60f240cb805d007e08dc040813d004a009c079831f1a7e09a2079c05d010a09bc04b807b00c23a640cb82eb0fb602d44c9818504b2681415a40b5b15602ce15a86ad0281021603d83c9032e017401f8e9900fa021409e817903021b3407980b305d619440ce861d016a03e2059c07b108203cc02e819700c202140c08179079200fc11b819d0c36187439880b50bca61a4254826909025584a6b80b30f5903ce02e819700c2021409e87df0fb20cfc1e54085832e0d4cc71407b879201840cb805d007e08dc85a82b50e1a2bf44fe807b010a34d41cd8266810b01f485a82b515fa08dc38689fd007e04f40bc99712e161b34b7f87fb1afe3244673407b80c201740cb90b5056a2bf411b83c90e1a27f401f807b012e02040ce813d02f20604b8580250d8a115a03dc35300c201740cb90b5056a2bf41e4870d066601ec137872e80ff047c07c807c80c3017421e8197007e0f24153839b0fbe015c1ef93fd00fe02140308025016204a4a60972e80ff0f6c6814061887a0e6c0cb811f094e12dc1a981d711c2067202ece99046e065c08c80610ca60674137861d00ba0f2405880f3054e04f40a181832796262c50c83d52efa076c1ce87d90fba1fc413591ef136201fc4f7807c80ff03d409c858900fe505209cc72b03dd03ce9fe806180ba03cc3278119032e04e41e480b1033a018430e86410c860a9c23594c7070a0e0ca608f3f0a3a17940f0906f01ea60dc40388051d1e65348748e1320ca435c3b885e2827304641e480b101e6193c0cb8061054e0e6c0ce842b06fa0dec3ef86413236531c79f851d0bca201458b8139014903ce0ce864100ba04640cb83c9016203cca6380618232065c09e814307920094030819d0c360a0c22384d3085505263cd82ea80bb0f240a4805c83b7103463682b482930f541e5405d823208dc0cb83c90162017415a83b913be262c202405d87923a6402e819703b6002c0a4826f0e1a2764c0998030e5e6814c888afd05d61f6c40785d10e8a21d498041db879204640588237032e0ee4013812b085505dea9d82ea80bb0e3408c8237032e0f24058805d13be262c0bb84d1087262ac0ed991b03b90176005805f00ba287c98e84d082ef04641e480b1071a))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc2424487940601f2242c07d0132023423a44838ef256e2051c0c1014601fa240d04521c2433c3ca8785036e1a8c86c966321b90dd631e83750cc911ee6e68dfd1bd601f20d1c1a300f90c46188809688ef07ec010442d8ed61eb404b43b58a120eb41e842178c7a085a04fc09f012d0c061c1809684d70ccc135414d8be20c041da9501085a249449683ef2886221cbda96d3029a25ca0ccc61f033111ce9b9976f31565a0a03bc07712c2154c36a892511f6510c24d85c288e3010c1ef421786ea085a236c09b04a90cd62ac95f30e7e25344aa940b26420cd2235c5ef0dc211743e1849d0da60822234d3690bca02841ce44658f4e0c8a223c131088d115e04b83830869113e16e8096888f181c48242c9812e0b24a8b4443857a179221ec09b3471004e0098096886b0f2428483da881f0c4c04b426b85660f6a124c3bd0c0e0254acd4217842e1992092c2af0a12078204bc435182a049413582eb081e092404b8c8b087a2c441d8841302aa2fdc1fc923525460ef4191443d886a3054c798096886b09ac2078249024a321c1d18c8b06962c44b678c8302aa16621a5c3f50fae0e8c2f8953116ca0d2cb13426b812e105c13542fbaa9a28ca139c2fb0ab909ae04b93cb162204946438249032e4fbc1378131182a2e646384249809e025a105c09313d9025e04b840e840314242944097849208041398b63041630549c7809704d503d607a9a50814303d4050443181ea5be2213c0f53185108e07a988a813b03d404e441d81ea1622075c0f501d503b607a80ec865703d492c432381ea0caa091c0f5064501f6091807c8237046c03e411f823e01f21dbc3b700f90eb61d6807c85bb0b7403e4099813201f21f3c3e700f90c462b6807c822b045403e42c98b0201f2089c11300f9045e08b807c811b023403e4281862201f2041c08300f90386070807c81bb037403e4111822201f2027c04f00f907be0f7807c83c70f5427541c78592078a0a4c149038d08ce140823286430f14696423184620c82078c0f104f508561f9821482e701a40b94175903e05d220cc50116dd075e2f481d6840f080c10341cf8386073a062c1c31a0d008e01180c481431234050440d891a11c2202c48d08ed0f7e246847283c313040f043db897207821e8c4bb03c10f3e2ad81e0879315940f043c7895a07821dcc4af03c10ede2b981e0875b159c0f043a9894e07821cec4a303c10e3624f81e087071bdc0f0409981320782049c09303c10df637681e086e711a40f0436988da0782199c6e903c10cc637981e0863312940f04317896a0782181c4b703c10bb625581e085cf12cc0f042bd890a0782159c48303c10abe30181e0850f06fc50d4277803e27da139d9a9049108061378b63049266a4643820b182a01f43288c7104022c44be989252886207420a82e7163e60041598c8284170924cd48b6307e6321c1058b1102aa0852105cb63190e025cb67827b190665141054249824a0922135cb110762053ca3a8bf684930bac6438b63081e322c1fd85f304922c44135859d0c6617a4af38c152b0268043e1895702aa04c41e8842e84d7092458896cf1905092620783fb190e0ec458f97f3122e312c641813107ca19045f1422187d20b3420a930082e305c4740418f896225c410d818e806300c4d08421d8dfa078210bc1e10afa01f2032c06503e9025604a807c81231d2c04840cfa346033a04bc435190e085c494821d00fa09bc04b421d874630542b08bf707ee0bbc64185e90c666514cd94217925208741378216843b09bc638807d190e628449688e928c62fda10bcc8705d624a46388201ad9e025c3ed8201077e3054641820b82a60fcc2f481551ac9080615e96cf0c0e076464189572b0e0fac3e181e12ac6669c9bf4097ad9e181c1d783a3182a065c98f97970262025c5ce8ba32b0e07820d3c1a7211904765a2811d00f907361cf80250231069e70781031d99034e23280d3051609cc78441a39bfa280c0828eba830312f40f08181034e068c72941a7891e12547284181897a06040f040db834e036c6a68f1c834f0cc41818287063906069208e55092248e20bdc6d9057105c6973849325a905260a490ff22e6082c40191468293085c10091b710064682093c11704760c8a090c32303de05ea079c4bd0441038ea6e839e81bf158c0f040db85160a44893404f81b6004c02740db843a013a06acba917e61d0463c40b78492330c67a404f816e07bc0cb80d5008a008424c81e10cfa013c0ce86410c623a6437d80cb083e106c0d381c881ab02dc0f780210932078433e804f033a190474c826f056a1c6c9fe82e1083e106c09383d2816f013c0ce86411d32065c13782eb016e038c3b080d506d2036c1888141056a0ccc35297db0132044c592896909fe4b5206dc0e301963a64175804f033a19040cb80210752044406d82790386275c06f8743277626e206fc2a702e251c206dc021022209bcc0993793171035605b80e30ec23a64175804f032e0674320826f008a03cc94c80d50cc61fb43ff98ab055e0edc061840e81ab06fc0cb804501be02dc079985901b64a641378e9905d603540ce864113ae646c071876105561f0436893fd099626c40e982a681e7065c0df819d0c82275cc8d82ab059a09bc0cb8e9905d602dc06d933b037e03540ce864113ae) (ReplayFast.packedGroup 6 0xfa453c875b01f71b2c05a40f18f0e1ac427a96e481c704643c3851f04de10c2062c0bf0232147c0038021073e03040e89733018a2a6460c40c3817e046460c80c30a3e1e3ca1c80e2818709bc00380bf1832030c3cd811907120e64265805f0716604c0fc40eb82061dc476440c38232017c0108007045a08a400080bf046e0e7c060857b0162074c0e88097004e03b4b1d855f079259540ae8475329a0f54078812e815b030c3d58096800f02fc08c829f0162001c02f963b27fa07e43398c19056a11243cd84550281001e01080072072093460c82d306c603fa003c021049a000408182d91d6a30641b187f91d9d0006000810502320084000829f01620ad46fe80bf2872017c0d3963b27fa252c7058771012e1e6c70940019bfa0b446e6828b017e04640e88001054237ec05680071c1603ac6fc94390452069c5d982bb0ee24bac45a821e800f37346fe82d1051600041508dfb015a06ec0e880bf08ee09041168bb31bf2109415b8c1901f6069c35f870504c622dc42d81e703ca001c1b59323020e381c08487b50f7624cc3508e1082130b4498083571bd9041e27a94e881f71e5c08c851f15321c1c53c8e0510460dbc0e340019c2638341cf8dfd017e0464000878b0f42069c3b68096800338341cf8dfd05a2373414581d103a602fc23b8e0b0eee025c3c780fb034e37e4083859d05820b44145889312621c944a08e0726ea11d4b9084d70002001439041078e020b04168828b112624c420289411c0e4dd4c6d842081d7382c6fe82d11b9a0a2c05f8477054237ec70982b7015a1af41458119046e1e6c04b8771034e147c54c891d04be22dc1b5885b07825c8402680272caa03aa082c021049a37dc60c82d106c6185a07dc11901620b4411b822900be2ecc076963b068211041ea8dfe81e32ecc05f8119056a040c16c8ecb084a03c412a805f004a04ac1a08ebc81e308b43c58eb7178e3b3205fc06b08f6068c084807c807317442f083da80570abc1ed400380d6000c848802b020e3b4201ac54b0aaa11fa015c003004234d413d82ab07fa01f404c826f201a11c41d982430496413c1aa90b2800700e40f780351c26000c768811b00565bf483d80f1015a0a0415280bf209e21dc439965110da43a435293bb20ca62e451280511d2a43cc03fc6c11351000e035803903de025c877877521d200d4709827b1da2065c1fe829709be250c140800310ee4d544f290d7008e204c35490f526fe0d8c8274035807207bc04b866b1a6a09ec0358ed1032e0ff401a90ef12861dd414b84df21d20a0400184a110ee435c9aa869d006e4c4463740359da204447c980ab2ee6413c0f58035053a02fc83d887710e603ec87983632e7243d483282cb040e24bc87481ff0ffa42ca01cc06b01de00e404b81bf0e5a1e643c482a50e563b4487490f3209e065c38981051c2600fcce5807f21660864b3241bf81de00e404b831304f601ac76881970e260414709803f33960154859809d027a00941ac82792fee43d201cc06b037e142c877877521d23b4438981050072384a0dfc06b0aae15442ac866b0a8a09bc632850901de0a9414e8ed1209e41ec0cb83fd0e26041401a85c70a4e384c43b97390072672c450905729ea43a2079c09900f902be1f3931e80ff11d41d9406ba1c201ac82282a306c60d5486f87f9215501ae0189071054601ac13f8ec680d701fc035823b006241c415290db0e063b1c056842126e6433a035c07f054a436c01890710546382407990ab037e4364057822300d643849b98313044e025c82d876900a2437411990c505d506fe03f823d030903ce07980af0396065a079c07f04724dca057d0d91c1203cc867407f890e421c051802103a211dc0df803120e20a8c1158243047e416c86c90ab056e1af41ac83570682437c7e5909b025658541b5825f015202bc01380551f1100c6151803100fe4114870828706c61fe486f4287806201fc8228485054501fe3b3807f05360a84843848721b60084121848280ff10244ec90da80633b1c04b80311f1201fc0f780f71c120a1c14d823b02450a1e76380311f12025c03f81ef01ee3824226829d21c2436c04b844d06263b1c82282a30f461e4486c90dd0e020d8c86f82872df655ac10c834900b207c4855837b21350a1e26b86110143204c0cb4031812e3b1c1518031210e5bf40f790db052e0a6c18990450142437487087a321b20a1cce488a510ca24c2143c0b12ad6017cba193fd2c7502863c890e0806302c404b82a305be0084051848700aa00c405080ed0ea643843c282b5008208fc14386cd21560cf41a0909a81430b7c24380a300420a8c04680a1047e074c855835906820d5c86f909b1f96078cb0a40a185be025c15a878521c100c616f848708ee028c01080b1012e3b1c0e182a321ba10b482282b5006a00c486781b70d46227c46380a106160c34160842520b608d485540a185be00840518487085a02c418b90dd00aa0282216c2a1048610b2050c2df090e11dc05181c3056a02840188480862f0b7c2438245807e065a050d0450546028407a8317016201fc122848586aa42aa18bd0450546070c1b0898b1f9500c603f848700aa411476380a3004211dc3578043090a00c404b872d2d9611d4b3290d88063010c013877121b2092cb6d8317006203d2242c6af0042)) (q (ReplayFast.packedGroup 6 0x4b637c809681f31cac04b40f78f2e025a06dc76705d5006632892668023006400880f4801f47e40078e48817f48fc72d8493249d019e0338ba4815b07240eb817e8143091c06d848f06cd0216157826a80cf2fc46408b5d02fe2c34178851280c74da407a4053803601aa019d82f09f900a609687ed0bc9006e74c800d86a6069c014800d079e078a006c029001a03e400d40298212070c15a80530066006c0d383c7071a0ee4176867300ce1d9c1e480ad0f260c4c3d380852e66060c07b818702e200a40fa93b5037607cc031838f2ec5019e33b819d034e006c08481c3056a0c8c1b48279071a0ee430e8621032e02fc050842b02560f840339300814304240e182790142059a05fc1a706e6006c20e864f0142014c1e383b905da0424058963b00be4ee412989ff017d059e1ea80be814309bc05040bf815a006c05f80f9883a13cc0ce40bf8c9e02b400d80f90646069c1c682ed0212102c17587db069e02fc0cb839b298e031207cc1c301e3042415a40ad80a6006c0d383b902120f2400697330d6602b426c8288815b071c3d3840a810b1d9c07c4053834e0f1c1c682ed021202b400686770d660da4042805301e103e63c987a701f103c632980f081f345ec97a8e870d3e4bda078c85f0e8a102c94980f11a4e1792029c053000e104c9804085834e02b400686b30ce6070c019801b0772042404282b501f21e9c9bc8767209e3b4487798c720c902163398767056a03e43c987a701ee061c01481f504b20702014c0291df63dc474b82d7127100a6c639665238100360d383c9010a1d9c0e1803300360f1c1dc810908f20ad4005800d00521e4c18987a701da059c07b94f5114a237493481e50d321b6c35d92fa83cb1a4c36d8a7d0d7207d48e040ad803602b4137841c815b069c1e780ad03c503de7cb8e2701ee3bb2056c1a70cf60da405685d70b3628640d740ad83ca069c1b486b30772070c00d83c7071a0bb408480ad03ce54fc82841eb9c263e4c55d8ed083cf04240d382ed07720e341e3801b038607943598369015a19ec4868a10815b19ec33b851f143203940568a130646079c2b793010815079e0f5825307260e3c0f341eb86fe0e140f3c00729e107960d383cf078e0e34176810903c619dc33d86b306d2079432987df02c6179463e861d03fa0baa0f2c65303ca0a4c0f583cd0fe2079c2f241eb8b36643c0a5833683cf4a4c0cd41e58ca6187417587db14261794407801d25260cfc42f41e3ac52065a0e5c1c902fe13ec01641c787ba0d8c14141c386a613d4bed819682e73b4470980f71f2500ce00d81a7078e0ee408481fb038e006c0d383c7071a0ee41768109038604240d382ed07720e341e381730212069c1dc83c7194600cc0fd801b071a0bb404b8305039606ea0b9c1fb02e61e9c0198ca3037632ac0e5cd731a76086c650417383f605ca0e3c92b08ca063a0e1c1fb06461e9c0b9c9b912de06ec6dd8c1d196501e68cd81732749006e0d383ad076e0f1c1dc82ed0212013c0cb80471026006c03c8281053e5c3c08c407980f24f5c0cb81f1002a005c13b834480f301e40ce41bb870e609a00dc1a7032e0f1c1c683b9021206cc08a81bb04f2006c0e197a9037f09a44c5401b834e0f1c08483b9037e0edc0cb881303660a04176801a837f04240d383b9078e06cc1db81971026011c16e838d05da0bac26687db101e067430e8641252617920ddc197008e1abc424819c8367094401041b1808e13cc2d683de834f065c023819d09e619041ef41a38212103439582b4830725bc58c8cf282e3339465980f719e1059e7b48fb701ee3a1a0b0c0b100aa03b20acc39704d2078c20a827c825f0cfc166410984de0d4cab741078792025a082c1ef012d00c63d38096800f06cc0838e99020a06c40b08163025217842e893cb009e009413782ab07fa10ac0ee8407008e01141a396150cfe07e40189a23000e0424b7e8021303613c41284109856a0f3418982a6800f19fc33b85e10ba2001c9d781410a4e0c8c211821c80630aac084809702ee147c1e88557006104261fe8109056a00843ca825082131e448cb41078362058c1af41058362058409493cb009e06cc076800d068903c63f480f082070e0c1e4812481ff087405a40f98626074c15a40f18fe21d12075c01f0b2a1f6c0c140a7814e009a071c2b306fa02d2062c417106210540b385e481871d9c19140bf843a296a02ec1590885015e3b380f8800f025c05a8557084605c2000c05d017e11dc0108001000e030c06281a700ae038c84590531a2a345c06081d103a604641cf80b10ece03c460c87a104aa42248fa82d5210603ac1e480ed0fe24ee2075cd151a2e59dc23a84f309da0f5a071c477004203040e8876702063b2c75b8bc705820c7c3d091f51d91017602b80ff017d015e06281a70186001c0108001012e306402b89d901c6040c07582d880af008406280970af6015c05f821d04de108a02bc097018a069c00380210002306402e80eb00ae15ec08282410fea041c84740eb818a069c061800700420004071810301d609043fa8bb306b23b3a083c35917650416081876d1d95038e14a847701c503fe3cd8c1881e300840618c191002201412a40e3a0ce414c7198eba818b001c05f8119018a1ac43c38e190542306407180f1055e2a643c387070a3e) (q (ReplayFast.packedGroup 6 0xabc096801b004e10f400e85d30b3616545b990730169009e00d82af025a00cc2f0815d02ae077405a401d84de00742078237047204b4005842701120abc0198653004e00ec058839f038603e411481830bca3ecc1598194807700cc2078653007609a41cf403b881e08dc157812d0016070c1148183007617947d983a72d21009e137840f046e08e40058427004e03b421f809303065a4200ec26f006608e40058427025a022400e800b01da06ba01dc40f046e0abc096800b056a0a7c07c8229030617947d982b30752071401d4089855e022415e826b001a0782054c351001608e4053882301a1029e05380130559029e04b800b014e004c02598a1125a23a401993cb07de5b3c642873517f5029e01981f31625025e04b8239161d027e0058509055e040c1238043014d025e0098239191200cc11c809731e6304204bc23902d600cc00f82392ada002c18d80c7072a31e2046c26f17d5012e1378c728067027c079826f0096004c019800b01522d545b384333141012e009803301520f945b38b2f04de002c054803316aa628449688e90a9e0bbc17a83f9085e2d741d0804a806702a4009808d06a600ca046c26f0016239c2f99321314231ca019c0a9011a004c0058097006603f460780d9328a61ba07ec00b02a60e8ca3a8bfb04de002caf4814681b309bc009800b181e305c5bc8c092efe0364605809b0205025e1378013001603f4bbf809718d6040653f8bf0812f09bc00582f517d62fbc06c809681fb002c6428bfb328a518a046c26f002602a4b6780fd190a31cc2f4930f2c0224b460b88e9020a0db404687c308ba2ec44ab809b088d03f613780a92d9e002cbbf85f3189617d4ba483a317e24c3c4908925325623ec08080fd17d62fbc5ea846b012d03de2a7806a81e7027c07987c301ee04160ad860704120efc096818b079903de05480f70472004c6448c110fae4c340a983a3146e0d34bde40f784722d7a079c23916be09bc04f80f3002608e4054800b01ee31bc08283e5063609fcbe780970446244477b81fd1901041611c80a90016446c5f940f7802608e464440f3802608e40548b5f1912004c11c8c1318225b3c137800b04721f8c1d193ff147231bc5d48c81138e244416f812d078a3bdc0ef846c815302a4060c239039102a6054828e809708e47428145001a042402540a983220d4c009800b015229fc15640a984de002c635930f00262484be784c4812f181c0838096814709bc31a83d2813f09bc11c800b0026027c19c8189065a0e9453f81f6813f08e45878013045e028c03581072daa24840548ac500d6041c56f85ef001601ac17780cd013e09cc0509090815309bc009800b16122b0cbe78adc814709bc005854f160d028601881bb0016103c00d832b0421027e1fb800b019a01ac47880312ba601a4000409782b614243278301048e04943ef83bf27ae4afc54d408d9782002a03ec0690205008e213806a801f095c127805901e9002e164826f020a008c005800f004201f4041812d012a0d4c04b82e9013e2c3458380d9161d003e08280a2801702840058353001e0c4402780130512008a005c197020a008411b800b002a005c1908344804704140608197004202a40278023033a1904a63812d002605f4215812b2602052c33f808d03f206ca060c0a9009e008c21c8197068a04ac215801302f902fe1558197059a04ac1a240b784de02dc44a40af84de39e2054c0ef020a08dc0108197001e0054190400f820a008474c809500fa00342278119032e04f40a181fb046e262c0e680250152060c07b8167001e3a3cb7a80be8047008c14740a184de041406082952b9e1122011c26f07a6004c0508023032d0286082844f010703cc0104023820a08dc08281ab00fa09bc08280af0c9e06ac3ef82c9009e00fc010812d077a08f404182ab07fa047c80680dd08e2057c01192ef056a02840f78175039102be0d582c9009e041414b843b088a118c20180af0a8e01aa057c463015e1144be9892108ee5e0c9a3813931ea0264065811c852f06ac16481c90a6a01aa0d5c2c90392113c188804f03562484483841b2a3e562c06b84e4852709bc1e9428bab0e04ec1a841598fca05620bac17510b21f2419d82a10f860d6c098895702fd0a2604f822e850f17e4239422f958a2c2c589809115bd07f61df815b0c0e1f7c2ca87c903fa60b4117428384d25e9213fcc79191202445f94247855e115a0b5c26f18dd034e13780d3048e573c0b5402380465e8401340a7814e58ea13ec83301b509de326865101b509ae10e82bd0169068e3b39556819f1d9c067407f8ece01fa04bc1a3012d098e244809684bf1d9c4d442598ece108a12ac7672e7d040e081809684a71d9c20e41778ece05da126c435012d02ce3b380b282831d9c0a0424b8ece0b1209bc137012d0326064809682ab1d9c0aa424388ce025a037c76700dd08f61c880968473554404b4233995a025a116c767234508a65048096844f1d9c5ef4223899e025a10fc7670ebd081e3b384da83ff1d9c26a41fdafc2025a0fac767078507ceb80809683e31d9c9b841ef9172025a0f3c76734090796bf8809683c71d9cc0941d78ece600a0e3c7672665070e39380968383210404b41bb8f4a025a0d3c7a1012d061e3cf809683071e6c04b41718f1e025a0b3c787012d) (ReplayFast.packedGroup 6 0x4c0518169001e0cac74882b10023004400b4025802e002c0398013002b0aa4172828e801f005c005801d00e6004c051800f1d220ac4008c35906ca325a007c40f002209bc00b800b003a01cc11c8013006a17c4051865b124a510c47d8169081615bc0988007007e05bc1bc888d001d0046005801702d20074008802503a2005407a4027802e05a4019800a804b09bc0118017001600740398239002600d40b484271d02009c01291b700670164115823501ea00fc09a402784de002c11c8013006a02f47b2402584de08e4005801d084e07ec011836b002600d400b85f10146196c49288fb1242241c2079249004a501c0134025802e002c039801308b20c2435e871e8047004c149401d803a1f6c0e082af0602202200ec01d0072008c312862904de004c00b800b07a60a3c53f8299055e0c049eb87df0322106c12683bd02c6040c0218468804709bc0058017002605a411c83d3005a153c1578b993096072a00ec02300660074100826f0c32005c2f8800b0026028c32d8921268e032cc39881502d208e4081824700d2010c1e981910a9e06d4277825c803b00cc00980a3004a0072019c1070072004c00b800b051e0a6420d40238066004c0518107003a14c400b85f10cb62484011803980260ab2019c26f002e17c400580130146196c490940b004a11f4262820f003a5f3c100832909160394073873b104a1f3c04f40278026106a012c0f70015008e20f99c708350076137800b00261314261844b041d004e1a9800b004a004c00e8023004e32140808b5c804f09bc012800b0046007400980170be2233c32d8921268e009c1638bfb006664ac01c886a804f00940058023003a004c00b8b67165e00cc14c803916b5008e137801d002e00942f8800b119e196c490934716aa0b1c5f5401d84de004c00e804b18d60094013800a803b09bc0098017004a17c4467865b125a23a40118c8517e20ec400e4023802e0094005854f029a004c0118bb105ea2dc2011c023002e009409683bd00660abca0893d6804709bc00980250016008c6048c0f182e00cc01c8c0b0c122f5201cc26f002e17c4467865b124a510c081806905fd00ce00b832f0015009600980170472002c6448bf3082208e40118c11004a2ea41de801719022fcc1fc8b5f076204ec20980072025009611c801719022fcc1fc800b05de01c41934023802e08e40118c810bda004c6448bf304de0fd411c8c6f002e05441d5800b018e0bbc63c864500fa17da011c26f002e002c2f888cf0cb62494a2180132c3e0d2cc8a401d80160bbca444017803a008c0058025065600cc00f8039048e010c04e8015802a005c130403980720096137803b004600ccab680cb012e5b3c034801d0472002c01281b901a2065a01dc26f006655b406580972d9e008c034801d014e002c012854f18d6009e17a8bea804b09bc00589d1125a221c08682df0041008e00e80a7012e00cc0058023004a55b4b6786071dbe4c7c06580d1004e11dc5b886091741009e13780a71046025c11c800b03720b84aed841f324e106a012c01d004611dc569402384de007404b80330ca6002c16f80250aaa00ec01182a702c61f7c03183a5064a0a2c03a84291c1215d40dd8287004d018e0318ade804709bc04b80250016155411c80330c0e3b7c0688022807700cc271800b004a0b7c00e803b06a2018e04b800b0aaa007405383f903d2631201dcac703ee01d41d78e00804b00cc1578103004a559401ccadf1616029c04b800b0c120d42012c103003a029c04b800b004a00e41928ac70c122b3a01cc26f0016025c00e8103004a00e41d080332ada5b3c9e580cb119e0fbc5d082df014e025c005844b153a10bc106403984de2e5a012c301055e007401980252ada3b7c98f974300f20c04157937331560f6405a80311f6500960818301003a002c091809700660a9c012803926e60a1c14d83d900620324bd38270807300740198027110a0e04003835a804f063c01888d2804b09bc2a785431605007601d801d004e103c09680330ca600e4031829f056a009412280af01250096ab683c5010e023c3ac813d0049018e01c801d004e103c11b812d0066194c084823f00c60214ab68607010e1d6419080b102ae0e6c37580d1073e143411485e4810b08e400e80270066194c0968039081e0424031808880730074013840f046e04b40538823055e02dc01c810903a608fc1ed80850bbe203c054839f2ac208ca054c26f0386573c0ca403980660074013840f016e04b4005829f056a05840548039035d02a613780a8816f09bc1238109056a02a61a99278804f09bc04b800b004e034c2a7855501362c1a013c23b04c6308c013824302f5009e13780970016153c2aa854301362c0c2848d5e803b00ec0548027016e00740c18040804f00c40938026803b02a401d801d020e00cc00580b703060ad411f80d90eb2066407a805b00aa079206cc26f007602a405b8183056a5bdc005801d020e00cc55196c701a2531c07a40d182ae56b417d40a980760074019840f046e02a40ab808f032e56b409e8260815300cc096801d020e00ec20786530036024e03180a88113029c411800b01a20d42031c2370016165474286410bf25b1c9c380630f961fa409b403b801603bc2078000804f061c1f6401d81de09bc11c800b084e)))) (q (q (ReplayFast.packedGroup 6 0x2ac00286d302460a740068037092637f201bc12302160a741d688a31bd200be0108251009e5c3a015c213059e018418e890b01150036091829d021602cc34c810b02460a7400686d3005602ac04581fb0066080c10c83e708020a9c157802f06c60d248ca837b242500be17b82f905b600f41d483868057048c14e800d00560b0c08982da80570034091829d1efa048c14e811306c6491a006c05900560034091829d0e1a042c03c923f224e0c741b18355247a1fe490d402980f20602006c0590056015400680f124750036006802b006e0a6c020805500523d748b38699005e0444b9c8fb1235e02ac101808a805f015429886d3020e39ea014c037050200ac14d804100aa00a477380431bc200bc02680512e6e3be2021c037053600ac0208531008604440ce83fd0c8221240a8820100dd00a601b828100560a6c02080db00aa09d402380ab00921a64b28808b0066080c10c83630692025cb9c839d05ce35848d291bd0052467204bc2190b4239bc9958e62809300dc14d80552091011e01b802b0536010402a85310da601247ca81111c4612540cb819d008e2124092806e809300dc140802b0536010402a82750d320d841b1804902225c442d0808b032e001404b802f1d1501267bb80971f71010602080550a624b6c09d827506c20d8c816809725f100de0068055008200ac01b8ae308a63ae496d4037806e015413a802b0a621b4c09080491eba0a448b3823b0462041e24a83d8809314c408d98d9033d00de015805900aa14c4083923b15c60ad435b8049148a0474006815d013100ae02c80550a6200ac01b811f020e2b8c7d184611e45047e00686d308b614c424783d9006e0264090403780561b4c22d8531091e0f6434b804100aa00dc08f829b1ed63b9cb9c8ef9040606dc45288dd0509047e015805500b21a5c24780371e4500ae247869700b20104091829d006e00ac7924037801a137401b95bc80571b4c22d8531091e02dc0938509005501e6357807881974d1c163407582a6006c28481da801f0fcc1f8800e802b047c00a8089001a01d4018837107e2023203ac0750096047c00a83a3019652d400b4075823e0054044800d07ea0dc401896cf00e9047e74c816a81ff054c0354015802a00440188e9902d663cc00b80ff0046012ca5283fb0da6058c04640ffb1e6005c1df87df1d3205ac0ad986b082a0a341f49831039e02345f683f700eb047c0394015802600540b585f1001a197c49688e9124a510c0ab81530a120ec4bdf801b00ea0d4c0394075855e0bfc12d806901fe01d200ac013002a0042005c27d001505c613b800a82df068c00540cf819e002a033c067001501fe03f800a82cf117c0054163866a002a0afc25f00150576137847482af09bc12c800a82ab002c137825482a7002c137825280ef01dc005415184de0f7a0a6c1770015015e02b800a8187030c005414b84de2aaa059c00b04de02ca0a3c8550015035606a800a8283002c1378140828b09bc125800a827f06a4005413b85fa002a09cc13f001504de0aa800a81030204005406f80de002a09acced001504b65ac800a824f08b4005412384de089c005411f972a002a086c21f0015041e4b2800a820b0c3c00541039a7a002a080d925001503f6472800a81f3608c00540f791ae002a07ac00b04de081a079d5370015039e0ff800a81cb543400540dbae2a002a06cc1f50015034e24b800a81a3002c13781f08197231400540c984de079c00540c7abaa002a060c26f319502f6c0b800a816f002c13781e2815f5f1c00540a984de075c00540a7930a002a051d429001502862bd800a813f002c1379722813b09bcb14409784de204a049c1c70015023eb89800a81130c1c00540878e3a002a042c769001501f63bb800a80f71db4005407984de4e4c005407584de2e7a039c26f18d5018e29b800a80b7152400540598ef6002a02ac775001501063b7800a8077153400540398aa2002a01ac77d001500ce36a800a806309bc583402785e2002a012c2f30015008e06d800a803b1e04005401584de2fac00a93fd002f09bc5aa401580160c1c00681a1019a0fdc112807301be5ccc00a86610339005600a821d0379005600580c31f49004e006806a802309bc604400f84de2caa006c00b04de15442ac85570a620dd4637400b802e003400587c327ca004c1a9817e801b004c060400b802608e40e480170be2002c00980a30cb600740068073124a510ca91802c801b005c005801d00e6004c0118015003a005c0b4800b001a003c013832a801f09bc11c800b0026007401a801702d201ac0508000801b09bc00b81690472002c009801d006a01ac050800104de08e40058013003a00d400b8169001a01ac050800f00e6028c012801104f5009613782390016004c01a801702d201ac213807302e2060c02080f500b601540f282bf0c3e064c18a819a801f09bc11c800b0026007401a801702d201ac1b5807321ea38440188171034e060c195802708ee423c87890e703aa418c35d82c10611003600e8023001e0034137800b0472004c01a806b04de009400b816900160cac2078239084e060c02080f501ce536a006c26f002e002c011801d0026003c0128073047200d40518e09001a069c019801100f500ce00b800b1b460072007c01d0046009400b800b00e6) (q (ReplayFast.packedGroup 6 0x8c3ed82af02e2006c08b8281073600840094029800203bc006806f0036045c14088033052076c15980ce80435d8c0ce85e106ba05bc05a4013854e4c041e5400f855e008c0b8800d0002001c027806b022e03bc0cb813105560ff414083ef001610540ce900d0c3a019cc1382a7298e031418c80430f8662aca7980d4801b003c0068197053e011405f800f001a0004008839f004202a404181130556065c1338dd9027a04ba007c001004204640088098801b0004003800d02160424010800f01320abc10e80e301260282007c04902a600e2006c2b500021c340648021001a058404c400d816206cc006805f01d9001e014803b18f1000600183ad007a001c000800301be004c284802300161f6c157800f07fa14ba007c003035a0e6c0b240078026001c0cb40098012003a00ac077002901ce10a801480e304fc00a4065826e0052031c16d001d018600a80d3001d016e4ce800e80b3561c007405789c2003a02ac45d001d013631a800e8093022400a403f810e003a01dc063001d00ae02d800e805300ec007402787ee005200cc0270029000600a8003075a02248488003075a030c0078003075a00040fd801b00263b4486b90e90176138434b90ef054a0a74827967d29ea229446e801921e6147c04f81af02e619ec10540198d761b72009c00f0002000c06f83ad0a120064011802b007e02dc01482a5053a030c06c801303f602e405d90e9209e41ec87994f5113a22cc02a403f80060eb406f8019004643bc0078ed10056006c024402b801e048c043984c8033000c1d6803d0736000400183ad01be00ac284804d032e00fc157801902520d12026c2af073600640bc8196805300540449090802714c40618029002601a40154013801e0054044801309f2043c5878bf301962202000c04d00060eb41818000809b000c02683ac8093138486b4013802a003c04484f916bd000e01680570026085c00180610c9e016406e819700460abc19880eb00910186016812500af015c009811100b30ff4100402d805a003a02bc00f002600b404140558e0a099201cc0391e3d014607097ee80970764864402f805e5b1a01ec00f024600f2012c00f01ae029a00ac025002a0724cd482ac804b01540cb8025082e001a012c00f0caa015c02c81970262067432080510a120abc01d812d125a249c4438951032205fc14780ad018e03342f48025017a01a42ae84e100961b4c07e4059801e015c32a803b01fd015e00780570076576c4908907009e014403583ad001e064414780af0835015e007804f00a200ec096806b12420eb4483800f033a19040d2846f015e081202ac0150559014600786352fca248c36f819d032e1904098961902fd013610e80c2807b015c07c4039801e5ee492140118022003a018c00f02aa00b602d806a8053099c04d804a802b003c411801500b600e40278e99004600a4018931f02fa00f41e280a5051e064407b802c807b5b3c30385cf031a20349df9921085500e674c800f002a016c4118023006201440ab804d05720eec95796cf340263c200ac823002a023c20f8039042e008c87940399d32208c011803c802b208c00a802300720eb4018805102b65294ac087df06625bfc2834051806207240078635051e00b43eb83ff02065b3c2f4817e806300c41a84039801e208c00a8023006201440928055007200ec1f3833880ab00a4026809b06a10146007821d0666193c15788230046072401d8db700ca013401483b51d024dcc0a480a4809b030c04092488097078400d80b480633a64018403d801e00e4411815301ce023c97640318062013c0e485f1007a00b4082828e807b4ff4018c0310322106c048828e80630644411814f007a005401180030a620eb4157803100d20c0c007802302d207240998635260e1f7ca1240318046384c0388003006200ac10e80a4809302741da403d8c9e3a64007805b1046008c00b802902d201ac15583fd032e3b44018801b21ae084427090ef016e02a4352837713620d0c0af900d32360a040a04031824603d48774017801e016c0ab806a802b037c1ba4011807203fa007c293002a013c74c816b001e005c0a785f10762023409b803c801f01240078017261e248402580f30119003e0078015006200440ad83bf049250840238d3f07d501260268072801f003c0268073261e24b4474804901190136b6780308093009cca340478fb619440cb8143027a181c00f82ab033a187439883e304d2105421b8221274e09b434280a9028a09e414081848087203c40587db00450106054829d044100f61fb8d64806f0d7421b8379260100be35680a932225bfc32080d08057055c03a4009873e0ad408481ed1f0a002409c92df00f64b843c58bd70231002615a810900123e140f6839f00563dbc03e807b1ed23dc43558a2102de0eb422e807f04825eb4531842502fd00ae27090ee805301ac034804f022e00840cb809502623a640ce863106a2064486481c8801b048c085829d005d0016091829d000a042c81c400582460a7475d81230e1a0a74369800d0052003434c810b02460a74369801b0056001434c86d32ca2022c495963506c20d241b18df11c963964095837b274d0016091829d001a006c0558037000a421201bc10b02460a7436981fb043600cc4958de9075a5d0c9fe970e800b) (ReplayFast.packedGroup 4 0x697c08b8e0c801b001400380191d3200940008c790006006c1a98c8100aa434a002c0191d320034001801b000a0004015835319020154031894f003a00cc5d482812109001674c8019001a02dc000802b009a5f9405181011246249c0028951006a1cec007800107fa018c02881f90a1e0a041a98ba4801f0064000802b009a5f944938951006a1cec0038923028e018cc358353190900360188000800f3a64000802b16be0134bf2892712a203bc00780070e3601c45ad40078006193c74c8b5f0002006400d8007158a005458d82810019003e74c800116be001c562801516360a040308b35135e002421f82b50046074c1de8158801b00048428ebb00aa015c5ae802f2115001e00096cf032e2d74098805880033a64000801101de003414081970556003c13383e72d9e050c00f8021000e05c401187db033a0104023861d005201740df4021800201bc04e809f26fe09e4067816f01f5001e0778197001e050cb678001000e0084060814b0036059a014c279006e19dcc14402181de0aac0cb800d00023b4487990d700ae039402090ee801f03bc0068001000e01ac08a81170036003c7688f9321ae07ac02b887321de22cc05b829d234e41ec9de90f28027431c76180572185003e07781970002001c03582ab001e0534014800d021a))) (q (ReplayFast.packedGroup 3 0xe0028bf30006001c027800b000a00040328bef165e016c039873b01ca61ac5ea400d800a2fca005c00517e6002cb6780050002065c098805917e1002e56f8005800a3a640278007802e0002002c0011d32005c0778007004e3a6400c8001000a1c6c1fe800d001e05540088013003a002c028801f00aa015c75d813505021fd4b638066803f1c6c00c908521aa04540428f8721a20b5c20c90588023003c74c800d000a1c6c003802700260044005801da1ae015c7684011803e00040aa819707fa01444c580dd0505003e0168000801b00040158052800b00640008005001a013405186d3003200ac035801b2116) (q (ReplayFast.packedGroup 2 0x65c08b82df001a0134000803f024606740518e0d03626962004c0e9001a0134003804f00160014597800900d2012a004c00500160034003804f165e01940398bd5000200545b8800302aa0024011881d30d610541de82e30eae0f8c19d806d13c5002603280030036001c006804d00020024a94871b0145) (ReplayFast.packedGroup 0 0x74c80050002002c003800d002a0024001828116e1000e00180070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35835 : (runProg 6 (evenMask 217) (s35835,get4 s35835 0) p35835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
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
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h87 h90 h93 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s35835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u124 Z3095 124),Z7234,(R u1 Z3 1)⟩,⟨Z992,Z4588,Z7627,Z992⟩,⟨Z1591,(R (R Z5670 u62 62) u126 126),Z1591,Z1591⟩,⟨(R u107 Z2275 107),(R (R Z6769 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z172,Z3392,(R (R Z7334 u16 16) u80 80),Z172⟩,⟨Z1104,(R Z4816 u87 87),(R Z7722 u64 64),Z1104⟩,⟨(R u107 Z1815 107),(R (R Z5855 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),(R Z6873 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z363,Z3675,Z7406,Z363⟩,⟨Z1218,Z5028,Z1218,Z1218⟩,⟨(R Z1993 u70 70),Z6206,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u49 Z2682 49),(R Z6961 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z606,(R (R Z4042 u62 62) u126 126),(R Z7485 u64 64),Z606⟩,⟨Z1391,Z5375,Z1391,Z1391⟩,⟨Z2095,Z6494,Z2095,Z2095⟩,⟨(R Z2866 u64 64),(R (R Z7058 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 (R u93 Z3151 93) 109),(R Z7271 u64 64),(R u65 Z30 65)⟩,⟨Z1008,(R (R Z4666 u62 62) u126 126),Z7650,Z1008⟩,⟨Z1627,(R (R Z5759 u62 62) u126 126),Z1627,Z1627⟩,⟨(R u109 Z2316 109),Z6788,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z190,Z3491,(R (R Z7351 u16 16) u80 80),Z190⟩,⟨Z1128,Z4875,Z7745,Z1128⟩,⟨Z1866,Z5982,Z1866,Z1866⟩,⟨(R u49 Z2530 49),(R Z6905 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z404 u80 80),Z3758,Z7423,(R Z404 u80 80)⟩,⟨Z1247,(R (R Z5220 u62 62) u126 126),Z1247,Z1247⟩,⟨Z2035,(R (R Z6266 u16 16) u80 80),Z2035,Z2035⟩,⟨Z2757,(R Z6977 u70 70),Z2757,Z2757⟩⟩,⟨⟨Z724,(R Z4200 u87 87),Z7525,Z724⟩,⟨Z1413,(R (R Z5401 u62 62) u126 126),Z1413,Z1413⟩,⟨Z2175,Z6564,Z2175,Z2175⟩,⟨Z2883,Z7110,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3295 124),(R (R Z7299 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1030,(R (R Z4716 u62 62) u126 126),Z7673,Z1030⟩,⟨Z1666,Z5779,Z1666,Z1666⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6811,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3540,(R (R (R Z7369 u16 16) u64 64) u80 80),(R Z269 u14 14)⟩,⟨Z1155,Z4928,(R Z7786 u64 64),Z1155⟩,⟨Z1888,(R Z6046 u70 70),Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R (R (R Z6923 u16 16) u70 70) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3810,(R Z7443 u64 64),(R u78 Z492 78)⟩,⟨(R u26 Z1308 26),(R (R Z5275 u62 62) u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2057,Z6308,Z2057,Z2057⟩,⟨Z2797,(R Z6996 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4312,(R Z7565 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u124 Z1457 124),Z5490,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2222 43),Z6694,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,(R (R Z7175 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3325,(R (R Z7317 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z1064 u29 29),(R Z4785 u87 87),Z7695,(R Z1064 u29 29)⟩,⟨Z1754,(R (R Z5812 u62 62) u126 126),Z1754,Z1754⟩,⟨Z2475,Z6834,Z2475,Z2475⟩⟩,⟨⟨Z333,Z3615,(R (R (R Z7387 u16 16) u64 64) u80 80),Z333⟩,⟨Z1202,(R Z4978 u87 87),(R Z7831 u64 64),Z1202⟩,⟨Z1962,(R Z6086 u70 70),Z1962,Z1962⟩,⟨(R Z2654 u60 60),(R Z6939 u70 70),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u107 Z556 107),Z3880,Z7464,(R u107 Z556 107)⟩,⟨(R u26 Z1324 26),Z5306,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2079,Z6386,Z2079,Z2079⟩,⟨(R Z2837 u87 87),(R Z7022 u70 70),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z941,(R Z4420 u87 87),Z7590,Z941⟩,⟨(R u93 (R Z1518 u77 77) 93),(R (R (R Z5549 u62 62) u87 87) u126 126),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u107 Z2239 107),(R Z6727 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3041 107),Z7198,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3099 124),Z7239,(R u1 Z18 1)⟩,⟨Z996,Z4600,Z7633,Z996⟩,⟨(R u93 Z1601 93),(R (R Z5685 u62 62) u126 126),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2299 45),(R (R Z6773 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z177,Z3401,(R (R Z7338 u16 16) u80 80),Z177⟩,⟨Z1108,(R (R Z4847 u62 62) u126 126),Z7728,Z1108⟩,⟨(R u107 Z1828 107),(R (R Z5868 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),Z6878,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z372,Z3683,(R Z7410 u64 64),Z372⟩,⟨Z1223,Z5035,Z1223,Z1223⟩,⟨Z2006,Z6218,Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z6965 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4068 u87 87),Z7491,(R Z614 u80 80)⟩,⟨Z1395,(R (R Z5380 u62 62) u126 126),Z1395,Z1395⟩,⟨Z2099,Z6512,Z2099,Z2099⟩,⟨Z2870,(R (R Z7062 u16 16) u80 80),Z2870,Z2870⟩⟩⟩,⟨⟨⟨Z35,(R Z3235 u64 64),Z7283,Z35⟩,⟨Z1017,(R (R Z4686 u62 62) u126 126),Z7655,Z1017⟩,⟨(R Z1647 u64 64),Z5764,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2322 109),Z6793,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z194,Z3500,(R (R Z7355 u16 16) u80 80),Z194⟩,⟨Z1139,(R (R Z4881 u62 62) u126 126),(R Z7753 u64 64),Z1139⟩,⟨Z1873,Z5990,Z1873,Z1873⟩,⟨(R u113 Z2551 113),(R Z6910 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,Z7428,(R u65 Z434 65)⟩,⟨(R Z1251 u87 87),(R Z5226 u87 87),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2044,(R (R Z6278 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2772,(R (R Z6981 u64 64) u70 70),Z2772,Z2772⟩⟩,⟨⟨(R Z749 u16 16),Z4220,(R Z7530 u64 64),(R Z749 u16 16)⟩,⟨Z1418,(R (R Z5410 u62 62) u126 126),Z1418,Z1418⟩,⟨Z2195,(R Z6626 u64 64),Z2195,Z2195⟩,⟨Z2887,Z7124,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3300,(R (R Z7303 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z1034,(R Z4737 u87 87),(R Z7677 u64 64),Z1034⟩,⟨(R Z1674 u80 80),Z5789,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6817 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3559,(R (R Z7374 u16 16) u80 80),(R Z273 u14 14)⟩,⟨Z1159,Z4940,Z7792,Z1159⟩,⟨(R u109 Z1918 109),(R Z6058 u70 70),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2612 113),(R (R (R Z6927 u16 16) u70 70) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3817,Z7448,(R u78 Z503 78)⟩,⟨(R u26 Z1312 26),Z5279,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2061,Z6316,Z2061,Z2061⟩,⟨Z2805,(R Z7002 u70 70),Z2805,Z2805⟩⟩,⟨⟨(R u26 Z894 26),(R (R Z4362 u62 62) u126 126),Z7571,(R u26 Z894 26)⟩,⟨(R u93 Z1493 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2226 107),(R Z6712 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 Z2975 124),(R (R Z7179 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨Z141,Z3351,(R (R Z7321 u16 16) u80 80),Z141⟩,⟨(R u93 Z1076 93),Z4791,Z7702,(R u93 Z1076 93)⟩,⟨Z1769,(R (R Z5821 u62 62) u126 126),Z1769,Z1769⟩,⟨(R Z2485 u80 80),Z6839,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z347 u87 87),Z3619,(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z347 u87 87)⟩,⟨Z1206,Z4997,Z7837,Z1206⟩,⟨Z1967,(R (R Z6108 u16 16) u80 80),Z1967,Z1967⟩,⟨(R u124 Z2662 124),(R Z6943 u70 70),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z565,Z3884,(R Z7473 u64 64),Z565⟩,⟨(R u26 Z1329 26),(R (R Z5325 u62 62) u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2083,Z6454,Z2083,Z2083⟩,⟨Z2841,(R (R Z7030 u64 64) u70 70),Z2841,Z2841⟩⟩,⟨⟨Z960,Z4496,Z7595,Z960⟩,⟨(R u93 (R u78 Z1548 78) 93),(R Z5558 u87 87),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u43 Z2243 43),Z6736,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3079 124),Z7215,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3103 124),Z7248,(R u65 Z22 65)⟩,⟨Z1000,(R (R Z4616 u62 62) u126 126),Z7639,Z1000⟩,⟨Z1608,(R (R Z5700 u62 62) u126 126),Z1608,Z1608⟩,⟨(R u45 Z2307 45),(R (R Z6777 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z182,Z3437,(R (R (R Z7342 u16 16) u64 64) u80 80),Z182⟩,⟨Z1112,Z4864,Z7734,Z1112⟩,⟨Z1850,Z5960,Z1850,Z1850⟩,⟨Z2522,(R Z6883 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z385,Z3707,Z7414,Z385⟩,⟨Z1239,(R (R Z5052 u62 62) u126 126),Z1239,Z1239⟩,⟨Z2018,(R (R Z6238 u16 16) u80 80),Z2018,Z2018⟩,⟨(R u113 Z2719 113),(R Z6969 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4092,Z7507,(R u45 Z631 45)⟩,⟨Z1403,Z5385,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6528,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2875,(R (R Z7066 u16 16) u80 80),Z2875,Z2875⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3244,(R Z7289 u64 64),(R u1 Z39 1)⟩,⟨Z1021,(R (R Z4701 u62 62) u126 126),Z7663,Z1021⟩,⟨(R (R Z1651 u16 16) u64 64),Z5769,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2329,Z6797,Z2329,Z2329⟩⟩,⟨⟨(R u65 Z232 65),Z3510,(R (R Z7360 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1145 u70 70),(R (R Z4892 u62 62) u126 126),Z7759,(R Z1145 u70 70)⟩,⟨Z1877,Z6022,Z1877,Z1877⟩,⟨(R u113 Z2555 113),(R Z6915 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3767,(R Z7433 u64 64),Z459⟩,⟨(R u26 Z1257 26),(R Z5234 u87 87),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2049,(R (R Z6288 u16 16) u80 80),Z2049,Z2049⟩,⟨(R Z2782 u126 126),(R Z6987 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4248 u62 62) u126 126),Z7552,(R (R Z773 u77 77) u80 80)⟩,⟨(R u26 Z1425 26),(R (R Z5417 u62 62) u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨Z2202,(R Z6650 u64 64),Z2202,Z2202⟩,⟨Z2891,Z7154,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3310,(R (R Z7307 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1038,Z4750,Z7682,Z1038⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5794 u62 62) u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6822,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z310,Z3575,(R (R Z7378 u16 16) u80 80),Z310⟩,⟨Z1163,Z4946,(R Z7816 u64 64),Z1163⟩,⟨(R u109 Z1931 109),(R Z6068 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2626,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u43 Z522 43),Z3829,(R Z7452 u64 64),(R u43 Z522 43)⟩,⟨(R u26 Z1316 26),Z5284,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2065,Z6332,Z2065,Z2065⟩,⟨Z2818,(R Z7007 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z921,(R Z4376 u87 87),Z7576,Z921⟩,⟨(R u93 Z1499 93),(R Z5523 u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u107 Z2230 107),(R Z6717 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3011 43),(R (R Z7186 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z158,Z3359,(R (R Z7326 u16 16) u80 80),Z158⟩,⟨Z1096,Z4795,(R Z7711 u64 64),Z1096⟩,⟨Z1778,(R (R Z5833 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R Z6847 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3635,(R (R Z7395 u16 16) u80 80),(R Z351 u87 87)⟩,⟨Z1210,Z5014,Z7843,Z1210⟩,⟨Z1975,(R Z6166 u64 64),Z1975,Z1975⟩,⟨Z2666,(R Z6947 u70 70),Z2666,Z2666⟩⟩,⟨⟨(R Z588 u16 16),(R Z3918 u87 87),Z7477,(R Z588 u16 16)⟩,⟨Z1381,(R (R (R Z5338 u62 62) u87 87) u126 126),Z1381,Z1381⟩,⟨Z2087,Z6464,Z2087,Z2087⟩,⟨Z2847,(R (R Z7035 u64 64) u70 70),Z2847,Z2847⟩⟩,⟨⟨(R Z983 u87 87),Z4556,Z7608,(R Z983 u87 87)⟩,⟨Z1577,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1577,Z1577⟩,⟨(R u43 Z2249 43),Z6752,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3085 124),Z7222,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3143 109),(R Z7256 u64 64),(R u65 Z26 65)⟩,⟨Z1004,Z4636,Z7644,Z1004⟩,⟨Z1617,Z5753,Z1617,Z1617⟩,⟨(R u45 Z2311 45),Z6782,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z186,Z3465,(R (R Z7346 u16 16) u80 80),Z186⟩,⟨Z1117,Z4870,Z7739,Z1117⟩,⟨Z1859,(R (R Z5968 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u49 Z2526 49),(R (R (R Z6901 u16 16) u70 70) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3719,Z7419,(R (R Z400 u70 70) u80 80)⟩,⟨Z1243,Z5201,Z1243,Z1243⟩,⟨Z2025,(R (R Z6250 u16 16) u80 80),Z2025,Z2025⟩,⟨Z2731,(R Z6973 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R Z4116 u62 62) u126 126),Z7512,(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨Z1409,Z5391,Z1409,Z1409⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6548,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,Z7087,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3260,(R (R Z7295 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1026,Z4708,Z7668,Z1026⟩,⟨Z1658,Z5774,Z1658,Z1658⟩,⟨(R u109 Z2356 109),(R Z6805 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z251,Z3522,(R (R Z7364 u16 16) u80 80),Z251⟩,⟨Z1150,(R (R Z4899 u62 62) u126 126),(R Z7768 u64 64),Z1150⟩,⟨Z1884,(R (R (R Z6038 u16 16) u70 70) u80 80),Z1884,Z1884⟩,⟨Z2575,(R (R (R Z6919 u16 16) u70 70) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u26 Z473 26),Z3793,Z7439,(R u26 Z473 26)⟩,⟨(R u93 Z1292 93),Z5268,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2053,Z6296,Z2053,Z2053⟩,⟨(R Z2786 u126 126),(R Z6992 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4284,Z7558,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u124 Z1446 124),(R (R Z5471 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2212 43),Z6674,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),Z7168,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3321,(R (R Z7313 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1042,Z4775,Z7688,Z1042⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5800 u62 62) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2457 u16 16),Z6827,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z323,Z3609,(R (R Z7383 u16 16) u80 80),Z323⟩,⟨Z1170,(R Z4969 u87 87),(R Z7826 u64 64),Z1170⟩,⟨Z1949,(R Z6076 u70 70),Z1949,Z1949⟩,⟨(R Z2650 u60 60),(R Z6935 u70 70),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u107 Z547 107),Z3861,Z7457,(R u107 Z547 107)⟩,⟨(R u26 Z1320 26),Z5294,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2069,Z6344,Z2069,Z2069⟩,⟨Z2830,(R Z7016 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z932,(R Z4404 u87 87),Z7583,Z932⟩,⟨(R u93 (R Z1513 u77 77) 93),(R Z5543 u87 87),(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u107 Z2235 107),(R Z6721 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7191,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩,⟨⟨⟨Z164,Z3378,(R (R Z7330 u16 16) u80 80),Z164⟩,⟨Z1100,Z4809,Z7716,Z1100⟩,⟨Z1782,(R (R Z5845 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z6863,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z356,Z3652,Z7400,Z356⟩,⟨Z1214,Z5020,Z7849,Z1214⟩,⟨Z1986,Z6174,Z1986,Z1986⟩,⟨(R u124 Z2672 124),(R Z6955 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z593,Z4020,Z7481,Z593⟩,⟨Z1387,(R (R Z5361 u62 62) u126 126),Z1387,Z1387⟩,⟨Z2091,Z6482,Z2091,Z2091⟩,⟨Z2856,(R (R Z7053 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R Z988 u87 87),Z4572,(R Z7617 u64 64),(R Z988 u87 87)⟩,⟨Z1581,(R Z5583 u87 87),Z1581,Z1581⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6765 u16 16) u80 80),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3091 124),Z7227,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 Z3096 124),Z7236,(R u1 Z4 1)⟩,⟨Z993,Z4590,Z7628,Z993⟩,⟨Z1592,Z5671,Z1592,Z1592⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6770 u16 16) u80 80),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨Z173,Z3395,(R (R Z7335 u16 16) u80 80),Z173⟩,⟨Z1105,(R Z4822 u87 87),Z7723,Z1105⟩,⟨(R u107 Z1818 107),(R (R Z5858 u62 62) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),Z6874,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z365,Z3677,Z7407,Z365⟩,⟨Z1219,Z5029,Z1219,Z1219⟩,⟨(R Z1994 u70 70),Z6208,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u49 Z2688 49),(R Z6962 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z607,(R (R Z4044 u62 62) u126 126),(R Z7487 u64 64),Z607⟩,⟨Z1392,Z5376,Z1392,Z1392⟩,⟨Z2096,Z6496,Z2096,Z2096⟩,⟨Z2867,(R (R Z7059 u16 16) u80 80),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,Z7274,(R u65 Z31 65)⟩,⟨Z1009,(R (R Z4668 u62 62) u126 126),(R Z7651 u64 64),Z1009⟩,⟨Z1630,Z5760,Z1630,Z1630⟩,⟨(R u109 Z2318 109),Z6789,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z191,Z3495,(R (R (R Z7352 u16 16) u64 64) u80 80),Z191⟩,⟨Z1132,Z4876,(R Z7747 u64 64),Z1132⟩,⟨Z1867,Z5984,Z1867,Z1867⟩,⟨(R u49 Z2532 49),(R Z6906 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3759,Z7424,(R (R Z405 u70 70) u80 80)⟩,⟨(R Z1248 u87 87),Z5221,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2038,(R (R Z6270 u16 16) u80 80),Z2038,Z2038⟩,⟨(R Z2759 u62 62),(R Z6978 u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4206,Z7526,(R Z746 u16 16)⟩,⟨(R u26 Z1414 26),Z5404,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2176,Z6596,Z2176,Z2176⟩,⟨Z2884,Z7114,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3296 124),(R (R Z7300 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1031,Z4720,Z7674,Z1031⟩,⟨Z1669,(R (R Z5781 u62 62) u126 126),Z1669,Z1669⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6812,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z270,Z3543,(R (R Z7370 u16 16) u80 80),Z270⟩,⟨Z1156,Z4929,Z7787,Z1156⟩,⟨Z1889,(R Z6048 u70 70),Z1889,Z1889⟩,⟨(R u113 Z2603 113),(R (R (R Z6924 u16 16) u70 70) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3811,Z7444,(R u78 Z496 78)⟩,⟨(R u26 Z1309 26),Z5276,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2058,Z6310,Z2058,Z2058⟩,⟨Z2801,(R Z6997 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4344,Z7567,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u124 Z1458 124),(R (R Z5492 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2223 43),(R Z6698 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,(R (R Z7176 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3327,(R (R Z7318 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1065,Z4787,(R Z7696 u64 64),Z1065⟩,⟨Z1755,(R (R Z5816 u62 62) u126 126),Z1755,Z1755⟩,⟨Z2482,Z6835,Z2482,Z2482⟩⟩,⟨⟨Z335,Z3616,(R (R Z7388 u16 16) u80 80),Z335⟩,⟨Z1203,Z4992,Z7833,Z1203⟩,⟨Z1964,(R Z6094 u70 70),Z1964,Z1964⟩,⟨(R u124 Z2659 124),(R Z6940 u70 70),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u107 Z557 107),Z3881,(R Z7467 u64 64),(R u107 Z557 107)⟩,⟨(R u26 Z1325 26),(R (R Z5308 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2080,(R Z6398 u64 64),Z2080,Z2080⟩,⟨(R Z2838 u87 87),(R Z7023 u70 70),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z957,Z4476,Z7591,Z957⟩,⟨Z1519,(R Z5550 u87 87),Z1519,Z1519⟩,⟨(R u107 Z2240 107),(R Z6728 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3042 107),Z7200,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u124 Z3100 124),Z7244,(R u65 Z19 65)⟩,⟨Z997,Z4604,Z7634,Z997⟩,⟨(R u93 Z1602 93),(R (R Z5691 u62 62) u126 126),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2300 45),(R (R Z6774 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z178,Z3432,(R (R Z7339 u16 16) u80 80),Z178⟩,⟨Z1109,Z4848,(R Z7729 u64 64),Z1109⟩,⟨Z1833,(R (R Z5871 u62 62) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2518 113),Z6879,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3684,Z7411,(R Z377 u16 16)⟩,⟨Z1224,(R (R Z5040 u62 62) u126 126),Z1224,Z1224⟩,⟨Z2012,(R Z6232 u64 64),Z2012,Z2012⟩,⟨(R u113 Z2713 113),(R Z6966 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z615,Z4076,Z7495,Z615⟩,⟨Z1397,Z5381,Z1397,Z1397⟩,⟨Z2100,Z6514,Z2100,Z2100⟩,⟨Z2872,(R (R Z7063 u16 16) u80 80),Z2872,Z2872⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3236 u64 64),(R Z7286 u64 64),(R u1 Z36 1)⟩,⟨Z1018,(R (R Z4688 u62 62) u126 126),Z7656,Z1018⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5766 u62 62) u126 126),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),Z6794,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3501,(R (R Z7356 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R Z1142 u70 70),Z4884,Z7754,(R Z1142 u70 70)⟩,⟨Z1874,Z6010,Z1874,Z1874⟩,⟨(R u113 Z2552 113),(R Z6912 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3763,Z7429,(R u65 Z440 65)⟩,⟨(R Z1252 u87 87),(R Z5227 u87 87),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2046,(R (R Z6280 u16 16) u80 80),Z2046,Z2046⟩,⟨Z2773,(R Z6982 u70 70),Z2773,Z2773⟩⟩,⟨⟨Z750,Z4224,Z7534,Z750⟩,⟨Z1419,Z5411,Z1419,Z1419⟩,⟨Z2196,(R Z6628 u64 64),Z2196,Z2196⟩,⟨Z2888,Z7133,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R u124 Z3307 124),(R (R Z7304 u16 16) u80 80),(R Z87 u70 70)⟩,⟨Z1035,Z4741,Z7678,Z1035⟩,⟨(R Z1675 u80 80),Z5790,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6818,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z300,Z3564,(R (R Z7375 u16 16) u80 80),Z300⟩,⟨Z1160,Z4942,(R Z7793 u64 64),Z1160⟩,⟨(R u109 Z1924 109),(R Z6062 u70 70),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),(R (R (R Z6928 u16 16) u70 70) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z509 u90 90),Z3823,Z7449,(R Z509 u90 90)⟩,⟨(R u26 Z1313 26),Z5280,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2062,Z6326,Z2062,Z2062⟩,⟨Z2807,(R Z7003 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u26 Z900 26),(R (R Z4363 u62 62) u126 126),Z7572,(R u26 Z900 26)⟩,⟨(R u93 Z1494 93),Z5505,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u107 Z2227 107),(R Z6714 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 Z2986 124),(R (R Z7182 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨Z146,Z3352,(R (R Z7322 u16 16) u80 80),Z146⟩,⟨(R u93 Z1077 93),Z4792,Z7703,(R u93 Z1077 93)⟩,⟨Z1772,(R (R Z5826 u62 62) u126 126),Z1772,Z1772⟩,⟨(R Z2486 u80 80),Z6842,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z348,Z3620,(R (R Z7392 u16 16) u80 80),Z348⟩,⟨Z1207,(R (R Z5000 u62 62) u126 126),(R Z7839 u64 64),Z1207⟩,⟨Z1969,Z6110,Z1969,Z1969⟩,⟨(R u124 Z2663 124),(R Z6944 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z579,Z3885,Z7474,Z579⟩,⟨Z1360,(R Z5328 u87 87),Z1360,Z1360⟩,⟨Z2084,Z6458,Z2084,Z2084⟩,⟨Z2843,(R Z7031 u70 70),Z2843,Z2843⟩⟩,⟨⟨Z970,(R (R Z4506 u62 62) u126 126),(R Z7596 u64 64),Z970⟩,⟨(R u93 (R u78 Z1553 78) 93),(R (R (R Z5564 u62 62) u87 87) u126 126),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u43 Z2244 43),Z6739,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3080 124),Z7216,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3104 124),Z7249,(R u65 Z23 65)⟩,⟨Z1001,Z4620,Z7641,Z1001⟩,⟨(R u93 Z1610 93),Z5701,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 Z2308 45),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z183,Z3460,(R (R Z7343 u16 16) u80 80),Z183⟩,⟨Z1113,(R (R Z4866 u62 62) u126 126),Z7736,Z1113⟩,⟨Z1853,Z5962,Z1853,Z1853⟩,⟨(R u49 Z2523 49),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z386,Z3708,Z7415,Z386⟩,⟨Z1240,(R (R Z5056 u62 62) u126 126),Z1240,Z1240⟩,⟨Z2020,(R (R Z6242 u16 16) u80 80),Z2020,Z2020⟩,⟨(R u113 Z2720 113),(R (R Z6970 u64 64) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4104,Z7508,(R u45 Z633 45)⟩,⟨Z1404,(R (R Z5388 u62 62) u126 126),Z1404,Z1404⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6530 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2876,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2876,Z2876⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3246,(R Z7292 u64 64),(R u1 Z40 1)⟩,⟨Z1022,(R (R Z4702 u62 62) u126 126),Z7664,Z1022⟩,⟨Z1653,Z5770,Z1653,Z1653⟩,⟨(R u45 Z2330 45),Z6801,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,(R (R (R Z7361 u16 16) u64 64) u80 80),(R u65 Z233 65)⟩,⟨(R Z1146 u70 70),Z4894,(R Z7762 u64 64),(R Z1146 u70 70)⟩,⟨Z1878,(R Z6026 u64 64),Z1878,Z1878⟩,⟨(R u113 Z2556 113),(R (R Z6916 u64 64) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u26 Z462 26),Z3769,Z7434,(R u26 Z462 26)⟩,⟨(R u26 Z1258 26),Z5248,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2050,(R (R (R Z6290 u16 16) u64 64) u80 80),Z2050,Z2050⟩,⟨Z2783,(R Z6988 u70 70),Z2783,Z2783⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4252,Z7553,(R (R Z774 u77 77) u80 80)⟩,⟨(R u26 Z1427 26),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨Z2203,(R Z6652 u64 64),Z2203,Z2203⟩,⟨Z2892,Z7160,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3314 u126 126),(R (R Z7308 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1039,Z4768,Z7683,Z1039⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5795,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6823,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z315,Z3577,(R (R Z7379 u16 16) u80 80),Z315⟩,⟨Z1164,(R (R Z4950 u62 62) u126 126),Z7819,Z1164⟩,⟨(R u109 Z1936 109),(R Z6070 u70 70),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2628,(R Z6932 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R u43 Z531 43),Z3830,Z7454,(R u43 Z531 43)⟩,⟨(R u26 Z1317 26),Z5287,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2066,Z6334,Z2066,Z2066⟩,⟨Z2819,(R (R Z7008 u64 64) u70 70),Z2819,Z2819⟩⟩,⟨⟨Z922,(R Z4384 u87 87),(R Z7577 u64 64),Z922⟩,⟨(R u93 Z1501 93),(R Z5527 u87 87),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2232 107),(R Z6718 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3015 43),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨Z159,Z3372,(R (R Z7327 u16 16) u80 80),Z159⟩,⟨Z1097,(R (R Z4797 u62 62) u126 126),Z7712,Z1097⟩,⟨Z1779,(R (R Z5837 u62 62) u126 126),Z1779,Z1779⟩,⟨(R u113 Z2506 113),Z6849,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3639,(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z352 u87 87)⟩,⟨Z1211,Z5015,Z7844,Z1211⟩,⟨Z1980,(R Z6168 u64 64),Z1980,Z1980⟩,⟨(R u124 Z2668 124),(R Z6949 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z589,(R Z3996 u87 87),(R Z7478 u64 64),Z589⟩,⟨Z1382,(R Z5339 u87 87),Z1382,Z1382⟩,⟨Z2088,Z6474,Z2088,Z2088⟩,⟨Z2850,(R (R Z7036 u64 64) u70 70),Z2850,Z2850⟩⟩,⟨⟨(R Z984 u87 87),Z4558,(R Z7611 u64 64),(R Z984 u87 87)⟩,⟨Z1578,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1578,Z1578⟩,⟨(R u43 Z2251 43),Z6760,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3087 124),Z7223,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3145 109),Z7263,(R u65 Z27 65)⟩,⟨Z1005,(R (R Z4642 u62 62) u126 126),Z7645,Z1005⟩,⟨(R Z1623 u87 87),Z5754,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2313 109),Z6783,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z187,Z3467,(R (R Z7347 u16 16) u80 80),Z187⟩,⟨Z1122,Z4871,(R Z7740 u64 64),Z1122⟩,⟨Z1862,Z5970,Z1862,Z1862⟩,⟨(R u49 Z2527 49),(R Z6902 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3721,Z7420,(R (R Z401 u70 70) u80 80)⟩,⟨Z1244,(R (R Z5206 u62 62) u126 126),Z1244,Z1244⟩,⟨Z2026,(R (R Z6252 u16 16) u80 80),Z2026,Z2026⟩,⟨Z2734,(R Z6974 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4120,Z7517,(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨Z1410,Z5392,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6550,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2880,Z7097,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3261,(R (R Z7296 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z1027,(R (R Z4713 u62 62) u126 126),Z7669,Z1027⟩,⟨Z1660,Z5775,Z1660,Z1660⟩,⟨(R u109 Z2357 109),Z6806,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z260,Z3524,(R (R Z7365 u16 16) u80 80),Z260⟩,⟨Z1152,Z4900,Z7780,Z1152⟩,⟨Z1885,(R (R (R Z6040 u16 16) u70 70) u80 80),Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R (R (R Z6920 u16 16) u70 70) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u26 Z475 26),Z3794,Z7440,(R u26 Z475 26)⟩,⟨(R u93 Z1293 93),Z5269,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2054,Z6302,Z2054,Z2054⟩,⟨Z2787,(R Z6993 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4296,(R Z7560 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1447,Z5473,Z1447,Z1447⟩,⟨(R u43 Z2213 43),(R Z6686 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R Z7169 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3322,(R (R Z7314 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1045,Z4779,Z7691,Z1045⟩,⟨Z1731,(R (R Z5805 u62 62) u126 126),Z1731,Z1731⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6828 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z328,Z3610,(R (R Z7384 u16 16) u80 80),Z328⟩,⟨Z1172,(R Z4970 u87 87),Z7827,Z1172⟩,⟨Z1955,(R Z6078 u70 70),Z1955,Z1955⟩,⟨Z2651,(R Z6936 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u107 Z548 107),Z3866,Z7458,(R u107 Z548 107)⟩,⟨(R u26 Z1321 26),(R (R Z5296 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2076,(R Z6346 u64 64),Z2076,Z2076⟩,⟨Z2834,(R Z7017 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R Z933 u90 90),(R Z4408 u87 87),Z7584,(R Z933 u90 90)⟩,⟨(R u93 (R Z1515 u77 77) 93),(R Z5544 u87 87),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u107 Z2236 107),(R Z6722 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7192,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩⟩,⟨⟨⟨Z165,Z3380,(R (R (R Z7331 u16 16) u64 64) u80 80),Z165⟩,⟨Z1101,(R (R Z4811 u62 62) u126 126),(R Z7717 u64 64),Z1101⟩,⟨Z1784,(R (R Z5848 u62 62) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2510 113),Z6865,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z357,Z3654,Z7401,Z357⟩,⟨Z1215,Z5021,(R Z7850 u64 64),Z1215⟩,⟨Z1990,Z6178,Z1990,Z1990⟩,⟨Z2673,(R (R Z6958 u64 64) u70 70),Z2673,Z2673⟩⟩,⟨⟨Z594,Z4032,(R Z7482 u64 64),Z594⟩,⟨Z1388,Z5362,Z1388,Z1388⟩,⟨Z2092,Z6484,Z2092,Z2092⟩,⟨Z2859,(R (R Z7054 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z989,Z4576,Z7618,Z989⟩,⟨Z1582,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1582,Z1582⟩,⟨(R u107 Z2272 107),(R (R Z6766 u16 16) u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3092 124),Z7228,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u124 Z3097 124),(R Z7237 u64 64),(R u1 Z8 1)⟩,⟨Z994,Z4592,(R Z7629 u64 64),Z994⟩,⟨(R Z1594 u29 29),Z5672,(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨(R u107 Z2277 107),(R (R Z6771 u16 16) u80 80),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z174,Z3397,(R (R Z7336 u16 16) u80 80),Z174⟩,⟨Z1106,(R (R (R Z4824 u62 62) u87 87) u126 126),(R Z7726 u64 64),Z1106⟩,⟨(R u107 Z1819 107),(R (R Z5862 u62 62) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),Z6875,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z366,Z3679,Z7408,Z366⟩,⟨Z1220,Z5030,Z1220,Z1220⟩,⟨(R Z1995 u70 70),Z6214,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u49 Z2694 49),(R Z6963 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z612 u80 80),Z4048,(R Z7488 u64 64),(R Z612 u80 80)⟩,⟨Z1393,Z5377,Z1393,Z1393⟩,⟨Z2097,Z6500,Z2097,Z2097⟩,⟨Z2868,(R (R Z7060 u16 16) u80 80),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3232 u64 64),(R Z7277 u64 64),(R u65 Z32 65)⟩,⟨Z1010,Z4676,Z7653,Z1010⟩,⟨Z1636,Z5761,Z1636,Z1636⟩,⟨(R u109 Z2319 109),Z6790,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z192,Z3496,(R (R Z7353 u16 16) u80 80),Z192⟩,⟨Z1134,Z4878,Z7750,Z1134⟩,⟨Z1869,Z5986,Z1869,Z1869⟩,⟨(R u113 Z2549 113),(R Z6907 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3760,Z7425,(R u1 Z414 1)⟩,⟨(R Z1249 u87 87),(R Z5223 u87 87),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2041,(R (R Z6272 u16 16) u80 80),Z2041,Z2041⟩,⟨(R Z2760 u62 62),(R Z6979 u70 70),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R Z747 u16 16),Z4208,Z7527,(R Z747 u16 16)⟩,⟨(R u26 Z1415 26),(R (R Z5406 u62 62) u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2177,(R Z6600 u64 64),Z2177,Z2177⟩,⟨Z2885,(R Z7117 u64 64),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u124 Z3297 124),(R (R Z7301 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1032,(R (R Z4730 u62 62) u126 126),Z7675,Z1032⟩,⟨(R Z1672 u80 80),(R (R Z5784 u62 62) u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6813,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z271 u14 14),Z3545,(R (R Z7371 u16 16) u80 80),(R Z271 u14 14)⟩,⟨Z1157,(R (R Z4935 u62 62) u126 126),(R Z7790 u64 64),Z1157⟩,⟨Z1890,(R Z6054 u70 70),Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R (R (R Z6925 u16 16) u70 70) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3813,Z7445,(R u78 Z498 78)⟩,⟨(R u26 Z1310 26),Z5277,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2059,Z6312,Z2059,Z2059⟩,⟨Z2802,(R Z6999 u70 70),Z2802,Z2802⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4356,Z7568,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u124 Z1459 124),(R (R Z5497 u62 62) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2224 43),(R Z6700 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u26 Z2956 26),(R (R Z7177 u16 16) u80 80),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3328,(R (R (R Z7319 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨(R Z1067 u29 29),Z4789,Z7699,(R Z1067 u29 29)⟩,⟨Z1756,Z5818,Z1756,Z1756⟩,⟨(R Z2483 u80 80),Z6836,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z341,Z3617,(R (R Z7389 u16 16) u80 80),Z341⟩,⟨Z1204,Z4993,Z7834,Z1204⟩,⟨Z1965,(R (R Z6098 u64 64) u70 70),Z1965,Z1965⟩,⟨Z2660,(R Z6941 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u107 Z558 107),Z3882,Z7468,(R u107 Z558 107)⟩,⟨(R u26 Z1326 26),Z5309,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2081,(R Z6448 u64 64),Z2081,Z2081⟩,⟨(R Z2839 u87 87),(R (R Z7026 u64 64) u70 70),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z958,Z4480,Z7592,Z958⟩,⟨(R u26 Z1530 26),(R Z5551 u87 87),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u107 Z2241 107),(R (R Z6730 u64 64) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3044 107),(R Z7201 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3101 124),Z7246,(R u65 Z20 65)⟩,⟨Z998,Z4608,Z7636,Z998⟩,⟨Z1604,Z5693,Z1604,Z1604⟩,⟨(R u45 Z2301 45),(R (R Z6775 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z179,Z3433,(R (R Z7340 u16 16) u80 80),Z179⟩,⟨Z1110,Z4859,(R Z7731 u64 64),Z1110⟩,⟨Z1837,(R Z5954 u70 70),Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R Z6880 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3686,Z7412,(R Z378 u16 16)⟩,⟨Z1227,(R (R Z5045 u62 62) u126 126),Z1227,Z1227⟩,⟨Z2015,(R (R Z6234 u16 16) u80 80),Z2015,Z2015⟩,⟨(R u113 Z2714 113),(R Z6967 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4084,Z7502,(R Z616 u80 80)⟩,⟨Z1400,Z5382,Z1400,Z1400⟩,⟨Z2101,Z6518,Z2101,Z2101⟩,⟨Z2873,(R (R Z7064 u16 16) u80 80),Z2873,Z2873⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3237,Z7287,(R u1 Z37 1)⟩,⟨Z1019,Z4692,(R Z7659 u64 64),Z1019⟩,⟨(R (R Z1649 u16 16) u64 64),Z5767,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2325 109),Z6795,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3505,(R (R Z7357 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1143,Z4885,Z7757,Z1143⟩,⟨Z1875,Z6012,Z1875,Z1875⟩,⟨(R u113 Z2553 113),(R Z6913 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3764,Z7430,(R u65 Z446 65)⟩,⟨Z1253,(R Z5230 u87 87),Z1253,Z1253⟩,⟨Z2047,(R (R Z6282 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2776,(R Z6985 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z767,Z4240,Z7543,Z767⟩,⟨Z1421,(R (R Z5413 u62 62) u126 126),Z1421,Z1421⟩,⟨Z2199,Z6630,Z2199,Z2199⟩,⟨Z2889,(R Z7136 u64 64),Z2889,Z2889⟩⟩⟩,⟨⟨⟨Z88,(R u124 Z3308 124),(R (R Z7305 u16 16) u80 80),Z88⟩,⟨Z1036,Z4745,Z7679,Z1036⟩,⟨(R Z1677 u80 80),Z5791,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6819,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z308,Z3572,(R (R (R Z7376 u16 16) u64 64) u80 80),Z308⟩,⟨Z1161,Z4944,Z7797,Z1161⟩,⟨(R u109 Z1925 109),(R Z6064 u70 70),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),(R (R (R Z6929 u16 16) u70 70) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z512,Z3826,Z7450,Z512⟩,⟨(R u26 Z1314 26),Z5281,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2063,Z6328,Z2063,Z2063⟩,⟨Z2815,(R Z7004 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u26 Z901 26),(R (R Z4364 u62 62) u126 126),Z7573,(R u26 Z901 26)⟩,⟨(R u93 Z1496 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u107 Z2228 107),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (R Z7183 u16 16) u80 80),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z149,Z3353,(R (R Z7323 u16 16) u80 80),Z149⟩,⟨(R Z1091 u87 87),Z4793,(R Z7704 u64 64),(R Z1091 u87 87)⟩,⟨Z1773,Z5828,Z1773,Z1773⟩,⟨(R u49 Z2490 49),Z6843,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3632,(R (R Z7393 u16 16) u80 80),(R Z349 u87 87)⟩,⟨Z1208,Z5012,(R Z7841 u64 64),Z1208⟩,⟨Z1970,Z6122,Z1970,Z1970⟩,⟨Z2664,(R (R Z6945 u64 64) u70 70),Z2664,Z2664⟩⟩,⟨⟨(R Z586 u16 16),Z3886,Z7475,(R Z586 u16 16)⟩,⟨Z1362,(R Z5330 u87 87),Z1362,Z1362⟩,⟨Z2085,Z6460,Z2085,Z2085⟩,⟨Z2844,(R Z7032 u70 70),Z2844,Z2844⟩⟩,⟨⟨Z971,(R (R Z4508 u62 62) u126 126),Z7599,Z971⟩,⟨(R u78 Z1559 78),(R Z5565 u87 87),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2246 43),(R (R Z6748 u16 16) u80 80),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3082 124),Z7217,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3105,Z7253,(R u65 Z24 65)⟩,⟨Z1002,Z4624,(R Z7642 u64 64),Z1002⟩,⟨(R u93 Z1611 93),(R (R Z5703 u62 62) u126 126),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 Z2309 45),Z6779,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z184,Z3463,(R (R Z7344 u16 16) u80 80),Z184⟩,⟨Z1114,Z4867,Z7737,Z1114⟩,⟨Z1856,Z5964,Z1856,Z1856⟩,⟨(R u49 Z2524 49),(R Z6892 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z389,Z3712,Z7417,Z389⟩,⟨Z1241,(R Z5194 u87 87),Z1241,Z1241⟩,⟨Z2021,(R (R Z6246 u16 16) u80 80),Z2021,Z2021⟩,⟨(R u113 Z2725 113),(R Z6971 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z716 78),Z4108,Z7510,(R u78 Z716 78)⟩,⟨Z1407,Z5389,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6532 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2877,Z7078,Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3255,(R (R Z7293 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z4703 u62 62) u126 126),(R Z7666 u64 64),Z1023⟩,⟨Z1655,(R (R Z5772 u62 62) u126 126),Z1655,Z1655⟩,⟨(R u45 Z2331 45),Z6802,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3519,(R (R Z7362 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R Z1147 u70 70),(R (R Z4896 u62 62) u126 126),Z7764,(R Z1147 u70 70)⟩,⟨Z1879,(R Z6028 u64 64),Z1879,Z1879⟩,⟨(R u113 Z2557 113),(R (R (R Z6917 u16 16) u70 70) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z463,Z3773,Z7435,Z463⟩,⟨Z1270,(R (R Z5256 u62 62) u126 126),Z1270,Z1270⟩,⟨Z2051,(R (R (R Z6292 u16 16) u64 64) u80 80),Z2051,Z2051⟩,⟨(R Z2784 u126 126),(R Z6990 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z776 u77 77),(R Z4260 u87 87),Z7555,(R Z776 u77 77)⟩,⟨Z1430,(R Z5430 u87 87),Z1430,Z1430⟩,⟨Z2204,Z6658,Z2204,Z2204⟩,⟨Z2893,Z7164,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3317,(R (R Z7309 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1040,(R Z4770 u87 87),(R Z7684 u64 64),Z1040⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5797,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2435,Z6824,Z2435,Z2435⟩⟩,⟨⟨Z318,Z3578,(R (R Z7380 u16 16) u80 80),Z318⟩,⟨Z1166,Z4951,(R Z7822 u64 64),Z1166⟩,⟨Z1939,(R Z6072 u70 70),Z1939,Z1939⟩,⟨Z2647,(R Z6933 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R u107 Z542 107),Z3831,Z7455,(R u107 Z542 107)⟩,⟨(R u26 Z1318 26),(R (R Z5290 u62 62) u126 126),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2067,Z6338,Z2067,Z2067⟩,⟨Z2821,(R Z7012 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R Z930 u90 90),(R Z4388 u87 87),Z7578,(R Z930 u90 90)⟩,⟨(R u93 Z1503 93),(R (R (R Z5530 u62 62) u87 87) u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 Z2233 107),(R Z6719 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3016 43),Z7189,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨Z160,Z3373,(R (R Z7328 u16 16) u80 80),Z160⟩,⟨Z1098,Z4798,Z7713,Z1098⟩,⟨Z1780,(R (R Z5841 u62 62) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2507 113),Z6851,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z353,Z3641,(R (R (R Z7397 u16 16) u64 64) u80 80),Z353⟩,⟨Z1212,Z5016,(R Z7845 u64 64),Z1212⟩,⟨Z1981,(R (R Z6170 u16 16) u80 80),Z1981,Z1981⟩,⟨(R u124 Z2669 124),(R Z6953 u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4012,Z7479,(R Z590 u16 16)⟩,⟨Z1383,Z5353,Z1383,Z1383⟩,⟨Z2089,Z6476,Z2089,Z2089⟩,⟨Z2852,(R (R Z7037 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R Z985 u87 87),Z4560,Z7612,(R Z985 u87 87)⟩,⟨Z1579,(R Z5580 u87 87),Z1579,Z1579⟩,⟨(R u107 Z2269 107),(R Z6763 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z3089 124),Z7225,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u109 (R u93 Z3147 93) 109),(R Z7264 u64 64),(R u65 Z28 65)⟩,⟨Z1006,(R (R Z4644 u62 62) u126 126),Z7647,Z1006⟩,⟨Z1625,Z5756,Z1625,Z1625⟩,⟨(R u109 Z2314 109),Z6784,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z188,Z3488,(R (R Z7348 u16 16) u80 80),Z188⟩,⟨Z1125,Z4872,Z7743,Z1125⟩,⟨Z1863,Z5972,Z1863,Z1863⟩,⟨(R u49 Z2528 49),(R Z6903 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3722,Z7421,(R Z402 u70 70)⟩,⟨Z1245,Z5207,Z1245,Z1245⟩,⟨Z2029,(R (R Z6256 u16 16) u80 80),Z2029,Z2029⟩,⟨Z2750,(R Z6975 u70 70),Z2750,Z2750⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),Z4192,Z7518,(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨Z1411,Z5393,Z1411,Z1411⟩,⟨Z2155,Z6554,Z2155,Z2155⟩,⟨Z2881,Z7099,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3262,(R (R Z7297 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1028,(R (R Z4714 u62 62) u126 126),Z7671,Z1028⟩,⟨Z1662,(R (R Z5777 u62 62) u126 126),Z1662,Z1662⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6807,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z263,Z3528,(R (R Z7366 u16 16) u80 80),Z263⟩,⟨Z1153,(R (R Z4903 u62 62) u126 126),(R Z7781 u64 64),Z1153⟩,⟨Z1886,(R Z6042 u70 70),Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R (R (R Z6921 u16 16) u70 70) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3799,Z7441,(R u78 Z486 78)⟩,⟨(R u93 Z1299 93),Z5270,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2055,Z6304,Z2055,Z2055⟩,⟨Z2795,(R Z6994 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4306 u62 62) u126 126),Z7562,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u124 Z1448 124),(R (R Z5479 u62 62) u126 126),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2214 43),(R Z6688 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3323,(R (R Z7315 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1046,(R (R Z4782 u62 62) u126 126),Z7693,Z1046⟩,⟨Z1742,Z5807,Z1742,Z1742⟩,⟨(R (R Z2459 u16 16) u64 64),Z6829,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z330,Z3613,(R (R Z7385 u16 16) u80 80),Z330⟩,⟨Z1173,(R Z4971 u87 87),Z7828,Z1173⟩,⟨Z1956,(R Z6082 u70 70),Z1956,Z1956⟩,⟨(R Z2652 u60 60),(R Z6937 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u107 Z551 107),Z3868,Z7459,(R u107 Z551 107)⟩,⟨(R u26 Z1322 26),(R (R Z5301 u62 62) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2077,(R Z6348 u64 64),Z2077,Z2077⟩,⟨(R Z2835 u87 87),(R Z7018 u70 70),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4414 u62 62) u87 87) u126 126),Z7586,(R Z934 u90 90)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5545 u87 87),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u107 Z2237 107),(R Z6724 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7193,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩,⟨⟨⟨Z166,Z3384,(R (R Z7332 u16 16) u80 80),Z166⟩,⟨Z1102,Z4812,Z7718,Z1102⟩,⟨(R u43 Z1789 43),Z5849,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),(R Z6868 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z359,Z3671,Z7402,Z359⟩,⟨Z1216,Z5023,(R Z7851 u64 64),Z1216⟩,⟨(R Z1991 u70 70),Z6186,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u124 Z2674 124),(R Z6959 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z599,Z4036,Z7483,Z599⟩,⟨Z1389,Z5373,Z1389,Z1389⟩,⟨Z2093,Z6486,Z2093,Z2093⟩,⟨(R Z2864 u64 64),(R (R Z7056 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z990,(R (R Z4582 u62 62) u126 126),Z7619,Z990⟩,⟨Z1589,Z5664,Z1589,Z1589⟩,⟨(R u107 Z2273 107),(R (R Z6767 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3093 124),Z7231,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3098 124),Z7238,(R u1 Z11 1)⟩,⟨Z995,Z4596,(R Z7631 u64 64),Z995⟩,⟨(R u93 Z1599 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R (R Z6772 u16 16) u80 80),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨Z175,Z3399,(R (R Z7337 u16 16) u80 80),Z175⟩,⟨Z1107,(R Z4825 u87 87),Z7727,Z1107⟩,⟨(R u107 Z1827 107),(R (R Z5864 u62 62) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),(R Z6877 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z369,Z3680,Z7409,Z369⟩,⟨Z1221,(R (R Z5034 u62 62) u126 126),Z1221,Z1221⟩,⟨Z1996,Z6216,Z1996,Z1996⟩,⟨(R u113 Z2708 113),(R Z6964 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4056,Z7489,(R Z613 u80 80)⟩,⟨Z1394,Z5378,Z1394,Z1394⟩,⟨Z2098,Z6506,Z2098,Z2098⟩,⟨Z2869,(R (R Z7061 u16 16) u80 80),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3234 u64 64),(R Z7282 u64 64),(R u65 Z34 65)⟩,⟨Z1016,Z4680,Z7654,Z1016⟩,⟨(R Z1646 u16 16),Z5763,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2320 109),(R Z6792 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z193,Z3498,(R (R Z7354 u16 16) u80 80),Z193⟩,⟨Z1136,Z4879,Z7752,Z1136⟩,⟨Z1870,Z5988,Z1870,Z1870⟩,⟨(R u113 Z2550 113),(R Z6909 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z429,Z3761,Z7427,Z429⟩,⟨(R Z1250 u87 87),(R Z5225 u87 87),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2043,(R (R Z6274 u16 16) u80 80),Z2043,Z2043⟩,⟨Z2764,(R Z6980 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R Z748 u16 16),Z4216,Z7528,(R Z748 u16 16)⟩,⟨(R u26 Z1416 26),Z5407,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2178,Z6614,Z2178,Z2178⟩,⟨Z2886,Z7123,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3299,(R (R Z7302 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1033,(R (R Z4732 u62 62) u126 126),Z7676,Z1033⟩,⟨Z1673,(R (R Z5788 u62 62) u126 126),Z1673,Z1673⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6815,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3546,(R (R Z7373 u16 16) u80 80),(R Z272 u14 14)⟩,⟨Z1158,(R Z4938 u87 87),Z7791,Z1158⟩,⟨(R u45 Z1892 45),(R Z6056 u70 70),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R (R (R Z6926 u16 16) u70 70) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z500,Z3816,Z7447,Z500⟩,⟨(R u26 Z1311 26),Z5278,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2060,Z6314,Z2060,Z2060⟩,⟨Z2804,(R (R Z7000 u64 64) u70 70),Z2804,Z2804⟩⟩,⟨⟨Z883,(R (R Z4361 u62 62) u126 126),Z7569,Z883⟩,⟨(R Z1460 u90 90),(R (R Z5501 u62 62) u126 126),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2225 43),(R Z6710 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u26 Z2966 26),(R (R Z7178 u16 16) u80 80),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩⟩,⟨⟨⟨Z139,Z3337,(R (R Z7320 u16 16) u80 80),Z139⟩,⟨(R Z1068 u29 29),Z4790,Z7701,(R Z1068 u29 29)⟩,⟨Z1768,Z5819,Z1768,Z1768⟩,⟨(R Z2484 u80 80),(R Z6838 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z344,Z3618,(R (R Z7390 u16 16) u80 80),Z344⟩,⟨Z1205,Z4994,(R Z7836 u64 64),Z1205⟩,⟨Z1966,(R (R Z6100 u64 64) u70 70),Z1966,Z1966⟩,⟨Z2661,(R Z6942 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z559,Z3883,Z7470,Z559⟩,⟨(R u26 Z1327 26),(R (R Z5312 u62 62) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2082,Z6450,Z2082,Z2082⟩,⟨Z2840,(R Z7027 u70 70),Z2840,Z2840⟩⟩,⟨⟨Z959,Z4484,Z7593,Z959⟩,⟨(R u93 Z1547 93),(R (R (R Z5557 u62 62) u87 87) u126 126),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨Z2242,(R (R Z6732 u16 16) u80 80),Z2242,Z2242⟩,⟨(R u107 Z3045 107),Z7211,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3102 124),(R Z7247 u64 64),(R u65 Z21 65)⟩,⟨Z999,(R (R Z4614 u62 62) u126 126),Z7638,Z999⟩,⟨Z1605,(R (R Z5696 u62 62) u126 126),Z1605,Z1605⟩,⟨(R u45 Z2305 45),(R (R Z6776 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z181,Z3434,(R (R Z7341 u16 16) u80 80),Z181⟩,⟨Z1111,Z4863,(R Z7732 u64 64),Z1111⟩,⟨Z1849,(R Z5956 u70 70),Z1849,Z1849⟩,⟨(R u113 Z2521 113),(R Z6882 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3688,Z7413,(R Z379 u16 16)⟩,⟨Z1238,(R (R Z5049 u62 62) u126 126),Z1238,Z1238⟩,⟨Z2017,(R (R Z6236 u16 16) u80 80),Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R Z6968 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4088,Z7503,(R Z617 u80 80)⟩,⟨Z1401,Z5384,Z1401,Z1401⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6526,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2874,(R (R Z7065 u16 16) u80 80),Z2874,Z2874⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3239,Z7288,(R u1 Z38 1)⟩,⟨Z1020,Z4696,Z7661,Z1020⟩,⟨(R (R Z1650 u16 16) u64 64),Z5768,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6796,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3506,(R (R Z7358 u16 16) u80 80),(R u1 Z206 1)⟩,⟨(R Z1144 u70 70),(R (R Z4887 u62 62) u126 126),(R Z7758 u64 64),(R Z1144 u70 70)⟩,⟨Z1876,Z6014,Z1876,Z1876⟩,⟨(R u113 Z2554 113),(R Z6914 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3765,Z7432,(R Z455 u77 77)⟩,⟨Z1254,(R (R (R Z5233 u62 62) u87 87) u126 126),Z1254,Z1254⟩,⟨Z2048,(R (R Z6286 u16 16) u80 80),Z2048,Z2048⟩,⟨(R Z2781 u126 126),(R Z6986 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R (R Z4246 u62 62) u126 126),Z7548,(R (R Z772 u77 77) u80 80)⟩,⟨(R u26 Z1424 26),Z5414,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨Z2201,Z6638,Z2201,Z2201⟩,⟨Z2890,Z7149,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u124 Z3309 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z89 1)⟩,⟨Z1037,(R (R Z4749 u62 62) u126 126),(R Z7681 u64 64),Z1037⟩,⟨Z1678,Z5792,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6820,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z309,Z3574,(R (R Z7377 u16 16) u80 80),Z309⟩,⟨Z1162,Z4945,Z7813,Z1162⟩,⟨(R u109 Z1930 109),(R Z6066 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R (R (R Z6930 u16 16) u70 70) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3827,Z7451,(R u43 Z519 43)⟩,⟨(R u26 Z1315 26),(R (R Z5283 u62 62) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2064,Z6330,Z2064,Z2064⟩,⟨Z2816,(R Z7005 u70 70),Z2816,Z2816⟩⟩,⟨⟨Z906,Z4368,Z7574,Z906⟩,⟨(R u93 Z1497 93),(R Z5522 u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u107 Z2229 107),(R Z6716 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R (R Z7184 u16 16) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z156,Z3357,(R (R Z7325 u16 16) u80 80),Z156⟩,⟨Z1095,Z4794,Z7708,Z1095⟩,⟨Z1774,(R (R Z5830 u62 62) u126 126),Z1774,Z1774⟩,⟨(R u49 Z2495 49),Z6844,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3633,(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z350 u87 87)⟩,⟨Z1209,Z5013,(R Z7842 u64 64),Z1209⟩,⟨Z1972,Z6148,Z1972,Z1972⟩,⟨(R u124 Z2665 124),(R Z6946 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z587 u16 16),Z3910,Z7476,(R Z587 u16 16)⟩,⟨Z1365,(R Z5333 u87 87),Z1365,Z1365⟩,⟨Z2086,Z6462,Z2086,Z2086⟩,⟨Z2846,(R (R Z7033 u64 64) u70 70),Z2846,Z2846⟩⟩,⟨⟨Z982,Z4512,Z7601,Z982⟩,⟨Z1572,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1572,Z1572⟩,⟨(R u43 Z2247 43),Z6751,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3083 124),Z7220,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u45 Z3119 45),Z7255,(R u65 Z25 65)⟩,⟨Z1003,Z4632,Z7643,Z1003⟩,⟨(R u93 Z1614 93),(R (R Z5707 u62 62) u126 126),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 Z2310 45),Z6781,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z185,Z3464,(R (R Z7345 u16 16) u80 80),Z185⟩,⟨Z1115,Z4868,Z7738,Z1115⟩,⟨Z1858,(R (R Z5966 u16 16) u80 80),Z1858,Z1858⟩,⟨(R u49 Z2525 49),(R (R Z6900 u64 64) u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z398,Z3716,Z7418,Z398⟩,⟨Z1242,Z5196,Z1242,Z1242⟩,⟨Z2022,(R (R Z6248 u16 16) u80 80),Z2022,Z2022⟩,⟨(R u113 Z2726 113),(R Z6972 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R Z4114 u62 62) u126 126),(R Z7511 u64 64),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨Z1408,Z5390,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6542,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,(R Z7081 u64 64),Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3258,(R (R Z7294 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z1025,(R (R Z4704 u62 62) u126 126),Z7667,Z1025⟩,⟨Z1656,Z5773,Z1656,Z1656⟩,⟨(R u45 Z2334 45),Z6803,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3521,(R (R Z7363 u16 16) u80 80),(R (R Z244 u70 70) u77 77)⟩,⟨Z1149,Z4897,(R Z7765 u64 64),Z1149⟩,⟨Z1882,(R Z6034 u70 70),Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R (R (R Z6918 u16 16) u70 70) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u26 Z469 26),Z3774,Z7438,(R u26 Z469 26)⟩,⟨(R Z1280 u29 29),Z5257,(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2052,Z6294,Z2052,Z2052⟩,⟨(R Z2785 u126 126),(R (R Z6991 u64 64) u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4280,(R Z7556 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1445,(R (R Z5452 u62 62) u126 126),Z1445,Z1445⟩,⟨Z2206,(R Z6670 u64 64),Z2206,Z2206⟩,⟨(R u49 Z2902 49),(R Z7166 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3319,(R (R Z7310 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1041,Z4772,(R Z7686 u64 64),Z1041⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5798,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2456 u64 64),Z6825,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z320,Z3579,(R (R (R Z7382 u16 16) u64 64) u80 80),Z320⟩,⟨Z1167,(R (R Z4964 u62 62) u126 126),Z7823,Z1167⟩,⟨Z1943,(R Z6074 u70 70),Z1943,Z1943⟩,⟨(R Z2649 u60 60),(R Z6934 u70 70),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),Z3854,Z7456,(R u107 Z545 107)⟩,⟨(R u26 Z1319 26),Z5293,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2068,Z6342,Z2068,Z2068⟩,⟨Z2827,(R (R Z7015 u64 64) u70 70),Z2827,Z2827⟩⟩,⟨⟨(R Z931 u90 90),(R Z4392 u87 87),Z7581,(R Z931 u90 90)⟩,⟨(R u93 Z1507 93),(R Z5542 u87 87),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u107 Z2234 107),(R Z6720 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3018 43),Z7190,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z161,Z3375,(R (R Z7329 u16 16) u80 80),Z161⟩,⟨Z1099,Z4805,Z7714,Z1099⟩,⟨Z1781,Z5843,Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R Z6855 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z354,Z3649,Z7399,Z354⟩,⟨Z1213,(R (R Z5019 u62 62) u126 126),(R Z7847 u64 64),Z1213⟩,⟨Z1983,(R (R Z6172 u16 16) u80 80),Z1983,Z1983⟩,⟨(R u124 Z2671 124),(R Z6954 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4016,Z7480,(R Z591 u16 16)⟩,⟨Z1385,Z5358,Z1385,Z1385⟩,⟨Z2090,Z6478,Z2090,Z2090⟩,⟨Z2853,Z7049,Z2853,Z2853⟩⟩,⟨⟨Z986,Z4568,Z7614,Z986⟩,⟨Z1580,(R (R (R Z5582 u62 62) u87 87) u126 126),Z1580,Z1580⟩,⟨(R u107 Z2270 107),(R (R Z6764 u16 16) u80 80),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3090 124),(R Z7226 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u109 (R u93 Z3150 93) 109),Z7268,(R u65 Z29 65)⟩,⟨Z1007,Z4648,Z7648,Z1007⟩,⟨Z1626,Z5757,Z1626,Z1626⟩,⟨(R u109 Z2315 109),Z6786,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z189,Z3489,(R (R Z7349 u16 16) u80 80),Z189⟩,⟨Z1126,(R (R Z4874 u62 62) u126 126),Z7744,Z1126⟩,⟨Z1864,Z5976,Z1864,Z1864⟩,⟨(R u49 Z2529 49),(R Z6904 u70 70),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3756,(R Z7422 u64 64),(R (R Z403 u70 70) u80 80)⟩,⟨Z1246,(R Z5208 u87 87),Z1246,Z1246⟩,⟨Z2032,(R (R Z6262 u16 16) u80 80),Z2032,Z2032⟩,⟨(R Z2756 u62 62),(R Z6976 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4196,Z7522,(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1412,(R (R Z5395 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2172,Z6562,Z2172,Z2172⟩,⟨Z2882,Z7109,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3263,(R (R Z7298 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1029,(R (R Z4715 u62 62) u126 126),(R Z7672 u64 64),Z1029⟩,⟨Z1664,Z5778,Z1664,Z1664⟩,⟨(R u109 Z2360 109),Z6808,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3536,(R (R Z7368 u16 16) u80 80),(R Z268 u14 14)⟩,⟨Z1154,Z4927,Z7783,Z1154⟩,⟨Z1887,(R Z6044 u70 70),Z1887,Z1887⟩,⟨(R u49 Z2588 49),(R (R (R Z6922 u16 16) u70 70) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z489,Z3800,Z7442,Z489⟩,⟨(R Z1304 u90 90),Z5271,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2056,Z6306,Z2056,Z2056⟩,⟨Z2796,(R Z6995 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4308 u62 62) u126 126),(R Z7563 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u124 Z1449 124),(R (R Z5486 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2221 43),Z6690,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2937 113),(R (R Z7174 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3324,(R (R Z7316 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z1063 u29 29),Z4783,Z7694,(R Z1063 u29 29)⟩,⟨Z1743,(R (R Z5809 u62 62) u126 126),Z1743,Z1743⟩,⟨(R (R Z2460 u16 16) u64 64),Z6832,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z331,Z3614,(R (R Z7386 u16 16) u80 80),Z331⟩,⟨Z1201,(R (R (R Z4977 u62 62) u87 87) u126 126),(R Z7829 u64 64),Z1201⟩,⟨Z1959,(R Z6084 u70 70),Z1959,Z1959⟩,⟨(R Z2653 u60 60),(R Z6938 u70 70),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u107 Z554 107),Z3875,(R Z7460 u64 64),(R u107 Z554 107)⟩,⟨(R u26 Z1323 26),(R (R Z5305 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2078,Z6384,Z2078,Z2078⟩,⟨(R Z2836 u87 87),(R (R Z7021 u64 64) u70 70),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z936,(R (R (R Z4416 u62 62) u87 87) u126 126),Z7588,Z936⟩,⟨(R u93 (R Z1517 u77 77) 93),(R Z5547 u87 87),(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u107 Z2238 107),(R Z6726 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7195,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩,⟨⟨⟨Z167,Z3388,(R (R Z7333 u16 16) u80 80),Z167⟩,⟨Z1103,(R Z4814 u87 87),Z7719,Z1103⟩,⟨Z1807,(R (R Z5852 u62 62) u126 126),Z1807,Z1807⟩,⟨(R u113 Z2512 113),Z6869,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z360,Z3672,Z7405,Z360⟩,⟨Z1217,(R (R Z5027 u62 62) u126 126),Z1217,Z1217⟩,⟨(R Z1992 u70 70),Z6194,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2677,(R Z6960 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z605,(R (R Z4041 u62 62) u126 126),Z7484,Z605⟩,⟨Z1390,Z5374,Z1390,Z1390⟩,⟨Z2094,(R Z6492 u64 64),Z2094,Z2094⟩,⟨(R Z2865 u64 64),(R (R Z7057 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z991,(R (R Z4584 u62 62) u126 126),(R Z7626 u64 64),Z991⟩,⟨Z1590,Z5666,Z1590,Z1590⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z6768 u16 16) u80 80),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3094 124),Z7233,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35835 ok35835)
