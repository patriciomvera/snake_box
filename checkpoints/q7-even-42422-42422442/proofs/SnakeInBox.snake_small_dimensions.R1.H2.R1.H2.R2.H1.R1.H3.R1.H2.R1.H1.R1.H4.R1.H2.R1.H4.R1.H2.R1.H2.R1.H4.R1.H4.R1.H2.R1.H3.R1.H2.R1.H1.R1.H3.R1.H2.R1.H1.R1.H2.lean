import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s20841 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335324) (lf 57349) (lf 57349)) (node (lf 10773096719422698307588) (lf 9371954895824997842998) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 106115624304800) (lf 855774099891798052) (lf 106115624304800) (lf 106115624304800)) (lf 7449960491)) (node (node (lf 84122371432583) (lf 17047249022) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 1062972117136277518) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929432590) (lf 7010528450110397169700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16779018428)) (node (node (lf 26939175837705) (lf 3087368220) (lf 26939175837705) (lf 26939175837705)) (node (lf 63225610002451) (lf 765699906710355976) (lf 63225610002451) (lf 63225610002451)) (lf 1826967) (lf 3162411)) (node (node (lf 31337759301641) (lf 116559507521576) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064438813) (lf 7231889365801174908940) (lf 33539064438813) (lf 33539064438813)) (lf 1013431976714764448) (lf 3473761))) (node (node (node (lf 1335443) (lf 139648916504620) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 12885524544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670170696942895236) (lf 1071947981517602854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13503584176538181550126)) (node (node (lf 5033271307) (lf 102264245534736) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416781) (lf 122606552809508) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388905489) (lf 7010555472807673069606) (lf 44535388905489) (lf 44535388905489)) (lf 3187075)) (node (node (lf 97317584773263) (lf 13422362652) (lf 97317584773263) (lf 97317584773263)) (node (lf 12617924772) (lf 7674611221371986198536) (lf 12617924772) (lf 12617924772)) (lf 15101272265) (lf 3506491)) (node (node (lf 3959660571) (lf 12482723884) (lf 3959660571) (lf 3959660571)) (node (lf 35738356211743) (lf 7231979437793722482700) (lf 35738356211743) (lf 35738356211743)) (lf 1892547) (lf 3277173))) (node (node (node (lf 11074084997) (lf 878307492936286266) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 123159127523406) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 882802294725836848) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8523800691)) (node (node (lf 80999653353768227677749252) (lf 92369177608216) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 950367284923760682) (lf 25841409253391) (lf 25841409253391)) (node (lf 1745107) (lf 8781496949281563050026) (lf 1745107) (lf 1745107)) (lf 3522833)) (node (node (lf 3422773267) (lf 7822239229252087496734) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220161190) (lf 8781587002582412951560) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1810587) (lf 3293509)) (node (node (lf 10551960982613777367054) (lf 17046683692) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691405471) (lf 6936741461720796839950) (lf 106115691405471) (lf 106115691405471)) (lf 7852564517) (lf 107212047745040))) (node (node (node (lf 11208351879) (lf 123158389325900) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 950352989259120652) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535388921869) (lf 882808891795603516) (lf 44535388921869) (lf 44535388921869)) (lf 1900760)) (node (node (lf 113809185431691) (lf 105563317338136) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605737) (lf 127558314950712) (lf 35737416605737) (lf 35737416605737)) (node (lf 974937) (lf 1044938474622779448) (lf 974937) (lf 974937)) (lf 3408159)) (node (node (lf 1677910035) (lf 113260301500446) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 846764700271607820) (lf 67623924949035) (lf 67623924949035)) (lf 15101305045) (lf 3473749)) (node (node (lf 123708011454617) (lf 17046683694) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356260921) (lf 87970862792724) (lf 35738356260921) (lf 35738356260921)) (lf 16040911015) (lf 1008913529116033048)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212987269150) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369314469) (lf 9371810782835944980538) (lf 15369314469) (lf 15369314469)) (node (lf 581699) (lf 1062939682751217700) (lf 581699) (lf 581699)) (lf 15906726059)) (node (node (lf 110511187435657) (lf 9663905808) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416811) (lf 90170691674148) (lf 59926672416811) (lf 59926672416811)) (node (lf 8191291231262545068174) (lf 8707655926492527198244) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2089087)) (node (node (lf 10035244958226898321416) (lf 102258474074140) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11289920815357025861650) (lf 846764700003172360) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 9076798002143725928598) (lf 3178801)) (node (node (lf 10330573011789929414664) (lf 100059182383148) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1423172670715281436) (lf 6936768482219049484300) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 876647) (lf 3162467))) (node (node (node (lf 872488965) (lf 1597486) (lf 872488965) (lf 872488965)) (node (lf 31338833174565) (lf 139650862661696) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217785703672605851654) (lf 93469226237994) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139654017663206)) (node (node (lf 11476770955) (lf 105562780467216) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723149) (lf 1044957720103157796) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912858284177) (lf 7674692302657953431590) (lf 114912858284177) (lf 114912858284177)) (lf 3285391)) (node (node (lf 114908697043081) (lf 14227767324) (lf 114908697043081) (lf 114908697043081)) (node (lf 1499191) (lf 7674638242969750470664) (lf 1499191) (lf 1499191)) (lf 14564270233) (lf 3350935)) (node (node (lf 12550660251) (lf 13422362668) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956063) (lf 720657313769357326) (lf 69823350956063) (lf 69823350956063)) (lf 1990851) (lf 3187075))) (node (node (node (lf 13221601413) (lf 12483584058) (lf 13221601413) (lf 13221601413)) (node (lf 57728186064937) (lf 139652204838996) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 96767761612848) (lf 128106595131529) (lf 128106595131529)) (lf 2089207)) (node (node (lf 79174300680324) (lf 10200907800) (lf 79174300680324) (lf 79174300680324)) (node (lf 61026049810447) (lf 1071972721200316458) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 6936777509209513541680) (lf 1744981) (lf 1744981)) (lf 3277077)) (node (node (lf 12013707411) (lf 7822257243650597011486) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558569) (lf 720657313635139596) (lf 35737953558569) (lf 35737953558569)) (lf 2056403) (lf 3424585)) (node (node (lf 8191210140627843104918) (lf 12482723886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 7010564466812788293646) (lf 140200686117023) (lf 140200686117023)) (lf 15638241445) (lf 107212048007184))) (node (node (node (lf 13745036271623) (lf 13826023502) (lf 13745036271623) (lf 13745036271623)) (node (lf 1044931881915941000) (lf 950362884863918092) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 44535388872717) (lf 1071960076145508412) (lf 44535388872717) (lf 44535388872717)) (lf 2089211)) (node (node (lf 7600770206283894702214) (lf 113259898847256) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91880723694654925561987088) (lf 720652915320127496) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 581655) (lf 7674728343549600366652) (lf 581655) (lf 581655)) (lf 3522847)) (node (node (lf 2080563219) (lf 92364077367336) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124558541550600218) (lf 1062937482385784844) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 778319) (lf 3473751)) (node (node (lf 1008911880453079192) (lf 7379562420672666271798) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362592305) (lf 1044923084413141012) (lf 4362592305) (lf 4362592305)) (lf 1621353597059760168) (lf 107212987154460)))) (node (node (node (node (lf 1335429) (lf 954870333990141982) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 8265096210403906191418) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 792724804620124198) (lf 1613893) (lf 1613893)) (lf 1941613)) (node (node (lf 7379382255801213173892) (lf 79167924568080) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124898317) (lf 14966587448) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 8560136017098110894116) (lf 1712209) (lf 1712209)) (lf 140204310388927)) (node (node (lf 10035389090457605734408) (lf 864791188308672540) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 16308986035) (lf 87970057977864) (lf 16308986035) (lf 16308986035)) (lf 5973385241) (lf 3195187)) (node (node (lf 88520954912905) (lf 113254932529196) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548475) (lf 792710508016173068) (lf 1548475) (lf 1548475)) (lf 106994141370981130044981282) (lf 3342697))) (node (node (node (lf 1409392645) (lf 954870335600754742) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 123158724870216) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 936842191719497770) (lf 40136939708425) (lf 40136939708425)) (lf 1144045712696983758)) (node (node (lf 11476885643) (lf 116557896908816) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060971) (lf 122606687027238) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912791167120) (lf 8781587019075087368230) (lf 114912791167120) (lf 114912791167120)) (lf 3178761)) (node (node (lf 97317584773257) (lf 10603560990) (lf 97317584773257) (lf 97317584773257)) (node (lf 34638441930791) (lf 936823494652919816) (lf 34638441930791) (lf 34638441930791)) (lf 778267) (lf 3473729)) (node (node (lf 10478164980977407000588) (lf 139646433067052) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638576082975) (lf 792721504877281294) (lf 34638576082975) (lf 34638576082975)) (lf 7315726437) (lf 3383707))) (node (node (node (lf 1105927) (lf 954870336271843392) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 950352988990685192) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 936846589766008882) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16577880247)) (node (node (lf 9664831620) (lf 7822239225953552613400) (lf 9664831620) (lf 9664831620)) (node (lf 91277957943850287122169894) (lf 950362887279837232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632900) (lf 7674692308155511570480) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3424537)) (node (node (lf 10182981044251920580612) (lf 864777994974527518) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11511056563710617518104) (lf 7010429357724455305228) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 2056347) (lf 3457357)) (node (node (lf 88521357598865) (lf 109956263641134) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200551833759) (lf 7674692289463813898254) (lf 140200551833759) (lf 140200551833759)) (lf 7449944167) (lf 878288798956634136))) (node (node (node (lf 40134926016521) (lf 1144030866671910996) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 122606285078542) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827885064449117683724) (lf 1044942876427747396) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 17114816755)) (node (node (lf 927828394254614662) (lf 9371954879332323426328) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106114751733905) (lf 7674476113383164837896) (lf 106114751733905) (lf 106114751733905)) (lf 1827033) (lf 3309861)) (node (node (lf 10268893319) (lf 1008898681950552104) (lf 10268893319) (lf 10268893319)) (node (lf 105015911276715) (lf 6936714439023520940044) (lf 105015911276715) (lf 105015911276715)) (lf 1827023) (lf 3440987)) (node (node (lf 319523) (lf 105565330604086) (lf 319523) (lf 319523)) (node (lf 4362543153) (lf 6936741465019331723284) (lf 4362543153) (lf 4362543153)) (lf 1621353596925313064) (lf 107214597963804)))) (node (node (node (node (lf 1597575) (lf 1144021518340046878) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 139650460008506) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 855775199403425830) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 69826438094895)) (node (node (lf 1138699) (lf 1143993478645383184) (lf 1138699) (lf 1138699)) (node (lf 26941055082509) (lf 1004393987374891044) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 6494019617145101828134) (lf 53331750412361) (lf 53331750412361)) (lf 1148553160883421374)) (node (node (lf 114908697059469) (lf 12482723868) (lf 114908697059469) (lf 114908697059469)) (node (lf 12685041813) (lf 7674593206973476683784) (lf 12685041813) (lf 12685041813)) (lf 15101272277) (lf 3178809)) (node (node (lf 972865490711134344) (lf 1008906378532012076) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356244527) (lf 7674692288364302270476) (lf 35738356244527) (lf 35738356244527)) (lf 1876163) (lf 3482023))) (node (node (node (lf 4630683653) (lf 12214362166) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 15033172044) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166948361) (lf 93469226729514) (lf 48933166948361) (lf 48933166948361)) (lf 1675403390463279188)) (node (node (lf 24740957921293) (lf 86871619387416) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637904994319) (lf 116009885696042) (lf 34637904994319) (lf 34637904994319)) (node (lf 1728595) (lf 792727000690589738) (lf 1728595) (lf 1728595)) (lf 3293453)) (node (node (lf 7674638247921714299016) (lf 10603577374) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730989123407855638) (lf 8781505937789120135176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827037) (lf 3178821)) (node (node (lf 1302559) (lf 14227767340) (lf 1302559) (lf 1302559)) (node (lf 69823216672815) (lf 87970460631054) (lf 69823216672815) (lf 69823216672815)) (lf 7852630117) (lf 3244417))) (node (node (node (lf 4764803079) (lf 1008916280780783688) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 950373879711924232) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 107762877497400) (lf 5302231115) (lf 5302231115)) (lf 2015464)) (node (node (lf 43432789811215) (lf 102264782405656) (lf 43432789811215) (lf 43432789811215)) (node (lf 26941189365777) (lf 1062972119417978928) (lf 26941189365777) (lf 26941189365777)) (node (lf 990910679573217428) (lf 846773494754017328) (lf 990910679573217428) (lf 990910679573217428)) (lf 3473693)) (node (node (lf 117108257235077) (lf 7822320294045380313118) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638710399027) (lf 765699906978791436) (lf 34638710399027) (lf 34638710399027)) (lf 6510321693) (lf 3539279)) (node (node (lf 123705863954577) (lf 954876376337989678) (lf 123705863954577) (lf 123705863954577)) (node (lf 1144019871287689374) (lf 738678309751390228) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 6912794663) (lf 878304192119652376))) (node (node (node (lf 79791760605864921497911300) (lf 15033983072) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102266058326154) (lf 1004399483456716814) (lf 102266058326154) (lf 102266058326154)) (node (lf 61028331806791) (lf 127554087190632) (lf 61028331806791) (lf 61028331806791)) (lf 16846250171)) (node (node (lf 44531361898509) (lf 864783491727163420) (lf 44531361898509) (lf 44531361898509)) (node (lf 12886352016) (lf 720657313366704136) (lf 12886352016) (lf 12886352016)) (lf 1728711) (lf 3227943)) (node (node (lf 12282224791) (lf 7600923341861002149928) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150619963546) (lf 6936723446222775697420) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 12986944728738600517712) (lf 3318163)) (node (node (lf 1368227) (lf 12214435894) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 792723705108496420) (lf 106115691323553) (lf 106115691323553)) (lf 15638012073) (lf 116559171977244))))) (node (node (node (node (node (lf 90119) (lf 548892) (lf 90119) (lf 90119)) (node (lf 10773348923201055662114) (lf 139650191573046) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 106115624206496) (lf 882795697656070180) (lf 106115624206496) (lf 106115624206496)) (lf 16040960235)) (node (node (lf 110511187370119) (lf 83572547584016) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055131685) (lf 950352989795991572) (lf 26941055131685) (lf 26941055131685)) (node (lf 100949364644899552838074382) (lf 7674611236765148987428) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 137454792966332)) (node (node (lf 44531361882121) (lf 5100634140) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289668611578869858322) (lf 792721504474628104) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 2023623) (lf 3195179)) (node (node (lf 31337759285257) (lf 123156577386536) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738221912093) (lf 7674611223571009454092) (lf 35738221912093) (lf 35738221912093)) (lf 1013431976714698912) (lf 3490145))) (node (node (node (lf 1597587) (lf 107214866432046) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 113262583201856) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276495052932) (lf 91270203473958) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203773485263)) (node (node (lf 2885804043) (lf 7379562399781945344016) (lf 2885804043) (lf 2885804043)) (node (lf 33538124849165) (lf 950362886474530852) (lf 33538124849165) (lf 33538124849165)) (node (lf 53331750395921) (lf 846767993437749286) (lf 53331750395921) (lf 53331750395921)) (lf 3195139)) (node (node (lf 114909770817679) (lf 116553870311452) (lf 114909770817679) (lf 114909770817679)) (node (lf 12617924756) (lf 8781415865796572561416) (lf 12617924756) (lf 12617924756)) (lf 1843417) (lf 3178813)) (node (node (lf 3959676955) (lf 1144016568389681196) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956087) (lf 8707718963693170966540) (lf 69823350956087) (lf 69823350956087)) (lf 1990891) (lf 3309941))) (node (node (node (lf 13221568645) (lf 107214866579514) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 139651802185806) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 936845490254381104) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7986896951)) (node (node (lf 81000834017446539126980612) (lf 819738698689380376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049810471) (lf 950373881993625642) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728707) (lf 846770196219133994) (lf 1728707) (lf 1728707)) (lf 3358995)) (node (node (lf 82814444134824463330082835) (lf 100066161770526) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1107989974220161174) (lf 936823497069035528) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 2056415) (lf 3342661)) (node (node (lf 86441664369572064459407374) (lf 837769590141796398) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117051) (lf 8781415869095107444750) (lf 140200686117051) (lf 140200686117051)) (lf 6778560549) (lf 878301992559493136))) (node (node (node (lf 11208417415) (lf 1335372) (lf 11208417415) (lf 11208417415)) (node (lf 792726454291169416) (lf 1004396184787566604) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 59928551710789) (lf 936852087324147772) (lf 59928551710789) (lf 59928551710789)) (lf 2056315)) (node (node (lf 87420906365063) (lf 109961363914776) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 1004407183125233724) (lf 26941055115281) (lf 26941055115281)) (node (lf 729111) (lf 1071960072789655608) (lf 729111) (lf 729111)) (lf 3440927)) (node (node (lf 2080579607) (lf 116558836432926) (lf 2080579607) (lf 2080579607)) (node (lf 94902964506261946789871642) (lf 882793497290637324) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1843421) (lf 3539285)) (node (node (lf 123708011454609) (lf 7084387493895012302902) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592317) (lf 846764700808478740) (lf 4362592317) (lf 4362592317)) (lf 16577781927) (lf 10939990040)))) (node (node (node (node (lf 1106053) (lf 878304192522305566) (lf 1106053) (lf 1106053)) (node (lf 1026913085091496068) (lf 109963645616186) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1614019) (lf 1071946882005975076) (lf 1614019) (lf 1614019)) (lf 16846282987)) (node (node (lf 110512261177481) (lf 86871082516496) (lf 110512261177481) (lf 110512261177481)) (node (lf 33538124898341) (lf 122606553661476) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297806) (lf 846766893926121508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523833455)) (node (node (lf 10035389073414974177288) (lf 105557411610652) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12550856883) (lf 882793497022201864) (lf 12550856883) (lf 12550856883)) (lf 1777753) (lf 3211569)) (node (node (lf 10330573028832560988180) (lf 102258474074156) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1423172670715166748) (lf 7010555458514021908492) (lf 1423172670715166748) (lf 1423172670715166748)) (lf 942183) (lf 3178857))) (node (node (node (lf 1409359877) (lf 139648916504622) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 13422395464) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 846770199171924010) (lf 13893181639) (lf 13893181639)) (lf 131407344877774)) (node (node (lf 13624254603) (lf 109960827043856) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 1062972118612672548) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573265) (lf 8560136018197622521894) (lf 123709085573265) (lf 123709085573265)) (lf 3293443)) (node (node (lf 97317584773261) (lf 15033171996) (lf 97317584773261) (lf 97317584773261)) (node (lf 34638441930803) (lf 8781442887394336833544) (lf 34638441930803) (lf 34638441930803)) (lf 1777817) (lf 3375425)) (node (node (lf 837756402512576650) (lf 1144024264971190316) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148527) (lf 738678309348737038) (lf 34638576148527) (lf 34638576148527)) (lf 1597603) (lf 3219847))) (node (node (node (lf 11074183301) (lf 12482797626) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 139653010145376) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 97867272749106) (lf 128107132035209) (lf 128107132035209)) (lf 2023655)) (node (node (lf 79174300680324) (lf 1143997876691894296) (lf 79174300680324) (lf 79174300680324)) (node (lf 34637770711055) (lf 116009886187562) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972254741) (lf 846773490995888176) (lf 48933972254741) (lf 48933972254741)) (lf 3293461)) (node (node (lf 1220629) (lf 102265185058846) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 6272559594774731063308) (lf 35737953558553) (lf 35737953558553)) (lf 1728667) (lf 3457353)) (node (node (lf 8191210140627843104910) (lf 1144016568389681198) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 105015911309471) (lf 8781451897892126474254) (lf 105015911309471) (lf 105015911309471)) (lf 15906676933) (lf 1008913528579162128))) (node (node (node (lf 13745036271621) (lf 1008922877850550356) (lf 13745036271621) (lf 13745036271621)) (node (lf 1400875) (lf 1004406080392364044) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 103364831379516) (lf 59928551661581) (lf 59928551661581)) (lf 2056435)) (node (node (lf 927820697673220230) (lf 8265096191712208519192) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11215908654132681343016) (lf 6493884492663606050824) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 974871) (lf 8781587031169715273788) (lf 974871) (lf 974871)) (lf 3178789)) (node (node (lf 3691241495) (lf 954855485616783400) (lf 3691241495) (lf 3691241495)) (node (lf 105016045559987) (lf 87970326413324) (lf 105016045559987) (lf 105016045559987)) (lf 1040479) (lf 3539287)) (node (node (lf 1008911880453079184) (lf 864791189114060854) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738222010417) (lf 1062937482922655764) (lf 35738222010417) (lf 35738222010417)) (lf 13282128667113555558440) (lf 10939105308)))) (node (node (node (node (lf 1597573) (lf 1008913529518686238) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 116560715481146) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 801732003874881574) (lf 46734412161093) (lf 46734412161093)) (lf 1639370194860933196)) (node (node (lf 7379454313395251101828) (lf 864770297587662864) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59927477723179) (lf 122608164274236) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535523156041) (lf 8707709969688055742500) (lf 44535523156041) (lf 44535523156041)) (lf 1148555360443678942)) (node (node (lf 79724190736521) (lf 12214255644) (lf 79724190736521) (lf 79724190736521)) (node (lf 133603213631667) (lf 6936714436824497684488) (lf 133603213631667) (lf 133603213631667)) (lf 6510288969) (lf 3227955)) (node (node (lf 720660063086346376) (lf 376876) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581245) (lf 855760899175546892) (lf 1581245) (lf 1581245)) (lf 1892581) (lf 3178861))) (node (node (node (lf 2483134469) (lf 1008913531129298998) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 139651399532616) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120453641) (lf 1044928582776586282) (lf 44535120453641) (lf 44535120453641)) (lf 7852679219)) (node (node (lf 1155085) (lf 123154966773776) (lf 1155085) (lf 1155085)) (node (lf 34637904994343) (lf 950356289807319082) (lf 34637904994343) (lf 34637904994343)) (node (lf 123159329751184) (lf 6936768498711723900970) (lf 123159329751184) (lf 123159329751184)) (lf 3211529)) (node (node (lf 114909770817673) (lf 1144001175226777630) (lf 114909770817673) (lf 114909770817673)) (node (lf 65424633258023) (lf 7674692286165279014920) (lf 65424633258023) (lf 65424633258023)) (lf 614427) (lf 3506497)) (node (node (lf 10478164998020038606868) (lf 13825065004) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 69823216705583) (lf 846764700405825550) (lf 69823216705583) (lf 69823216705583)) (lf 7852597349) (lf 3473791))) (node (node (node (lf 1006706695) (lf 12886237248) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 1004399483054063624) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 1044932980823097394) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17114783975)) (node (node (lf 1171471) (lf 8264961083723387158552) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 1004406082808283184) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 8560136023695180660784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3375389)) (node (node (lf 10182981046450943836164) (lf 7822284265248361283614) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405158271937331240) (lf 7674512144379207122956) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 9224371956932425629850) (lf 3359055)) (node (node (lf 106113677910169) (lf 954873077803057198) (lf 106113677910169) (lf 106113677910169)) (node (lf 864796144299327646) (lf 8781496933888400261134) (lf 864796144299327646) (lf 864796144299327646)) (lf 7047274535) (lf 89620398571544))) (node (node (node (lf 40134926082057) (lf 15033172003) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532267570048622626) (lf 1004392886386851854) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100344827939109294114947084) (lf 1062957274937262148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114816747)) (node (node (lf 1187857) (lf 139648178307096) (lf 1187857) (lf 1187857)) (node (lf 105564995911824) (lf 720654014831771656) (lf 105564995911824) (lf 105564995911824)) (lf 1777863) (lf 3326245)) (node (node (lf 12282175639) (lf 11274666024) (lf 12282175639) (lf 12282175639)) (node (lf 7010609527555859234970) (lf 7010501415318493364236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 2089183) (lf 3473755)) (node (node (lf 352291) (lf 9371810780636921724982) (lf 352291) (lf 352291)) (node (lf 11806208975238779568176) (lf 6936768486617095995412) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15638257865) (lf 107214866432028)))) (node (node (node (node (lf 1204363) (lf 1144006675268616232) (lf 1204363) (lf 1204363)) (node (lf 819747502366670982) (lf 900825483691229248) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1026937276696404162) (lf 882796797167697958) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 13503584176538450182222)) (node (node (lf 1006739467) (lf 9664053264) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416805) (lf 950352990869733412) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523123217) (lf 6936741474914936373286) (lf 44535523123217) (lf 44535523123217)) (lf 8523620417)) (node (node (lf 88520417992841) (lf 1144016568389681180) (lf 88520417992841) (lf 88520417992841)) (node (lf 12013838485) (lf 6494019600652427411464) (lf 12013838485) (lf 12013838485)) (lf 14564368585) (lf 3277113)) (node (node (lf 972865490711117960) (lf 12214255660) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738356244511) (lf 8707709956493916209164) (lf 35738356244511) (lf 35738356244511)) (lf 1876131) (lf 3178869))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061861) (lf 1144037459110920268) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259970569) (lf 801737501433020464) (lf 57729259970569) (lf 57729259970569)) (lf 1675403390463279188)) (node (node (lf 42333143965709) (lf 7379454317788934766616) (lf 42333143965709) (lf 42333143965709)) (node (lf 61027123601455) (lf 950362886877184042) (lf 61027123601455) (lf 61027123601455)) (node (lf 696403) (lf 7010609518202224869418) (lf 696403) (lf 696403)) (lf 3375377)) (node (node (lf 7674638256168252850312) (lf 1144001175226794014) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104730989123407757334) (lf 7674728314962298044424) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1810643) (lf 3195205)) (node (node (lf 10551960965571011592206) (lf 1144030862041055276) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216672799) (lf 6936723447322287325198) (lf 69823216672799) (lf 69823216672799)) (lf 7315693637) (lf 878285499884830736))) (node (node (node (lf 2617368583) (lf 13423370312) (lf 2617368583) (lf 2617368583)) (node (lf 97318121808009) (lf 1004417075240370184) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302214667) (lf 114359947362360) (lf 5302214667) (lf 5302214667)) (lf 2015448)) (node (node (lf 43433863553039) (lf 9371783742546483036184) (lf 43433863553039) (lf 43433863553039)) (node (lf 35737416622121) (lf 116011093688376) (lf 35737416622121) (lf 35737416622121)) (node (lf 972894631594852500) (lf 8781587024572645507120) (lf 972894631594852500) (lf 972894631594852500)) (lf 3490077)) (node (node (lf 14295441557) (lf 109961766567966) (lf 14295441557) (lf 14295441557)) (node (lf 34638710399019) (lf 792721504743063564) (lf 34638710399019) (lf 34638710399019)) (lf 6241820749) (lf 3375445)) (node (node (lf 123708011454623) (lf 1008922871206674478) (lf 123708011454623) (lf 123708011454623)) (node (lf 1144019871287656606) (lf 765699907515662356) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16040927463) (lf 900827138058944536))) (node (node (node (lf 79791760605869319544422404) (lf 1144037461594194016) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128655344099490) (lf 122605076414478) (lf 128655344099490) (lf 128655344099490)) (node (lf 100949364644900102929465414) (lf 6936723459416915230756) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846266557)) (node (node (lf 26939175854089) (lf 1008898681950502940) (lf 26939175854089) (lf 26939175854089)) (node (lf 105564995911824) (lf 7674512142180183867400) (lf 105564995911824) (lf 105564995911824)) (lf 2023635) (lf 3260711)) (node (node (lf 6715326495144419672198) (lf 105564391079976) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224218816401005428890) (lf 6494019602851450667020) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123709890896033) (lf 3375457)) (node (node (lf 1400995) (lf 113261912113206) (lf 1400995) (lf 1400995)) (node (lf 106115557105825) (lf 801730904363253796) (lf 106115557105825) (lf 106115557105825)) (lf 1049465172316979368) (lf 116561319460892))))) (node (node (node (node (node (lf 155655) (lf 1597468) (lf 155655) (lf 155655)) (node (lf 10773348921001831055364) (lf 864793388137316410) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 106115489988768) (lf 936838893184614436) (lf 106115489988768) (lf 106115489988768)) (lf 16846266603)) (node (node (lf 84122371432581) (lf 837748699420655632) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350187) (lf 90170691575844) (lf 33538393350187) (lf 33538393350187)) (node (lf 131405666967695) (lf 6936768495413189017636) (lf 131405666967695) (lf 131405666967695)) (lf 137454792966332)) (node (node (lf 44533509398541) (lf 360476) (lf 44533509398541) (lf 44533509398541)) (node (lf 11289920815357227327522) (lf 801728703729385480) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1630359) (lf 3244331)) (node (node (lf 48932092846101) (lf 9371954888128416448552) (lf 48932092846101) (lf 48932092846101)) (node (lf 11658630518499585654812) (lf 765688910251900940) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 1013431976446263456) (lf 3514795))) (node (node (node (lf 7158066364012550996100) (lf 123158389325870) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 792727003643379754) (lf 1630279) (lf 1630279)) (lf 140203773452495)) (node (node (lf 9597722763) (lf 864770298393133072) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723173) (lf 1004406082002976804) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750363153) (lf 855775192826708006) (lf 53331750363153) (lf 53331750363153)) (lf 3219847)) (node (node (lf 88520417976457) (lf 622620) (lf 88520417976457) (lf 88520417976457)) (node (lf 11946721428) (lf 6936768480020026228744) (lf 11946721428) (lf 11946721428)) (lf 15101272217) (lf 3244349)) (node (node (lf 10671579283) (lf 12885426220) (lf 10671579283) (lf 10671579283)) (node (lf 35738356146207) (lf 855760902799474700) (lf 35738356146207) (lf 35738356146207)) (lf 1925315) (lf 3252619))) (node (node (node (lf 10000375941) (lf 954870335869190202) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 123159530176596) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 1044931881311469616) (lf 128107132035269) (lf 128107132035269)) (lf 8523800631)) (node (node (lf 81000834017453136398098436) (lf 954846689523761176) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637770743823) (lf 1044951123436044330) (lf 34637770743823) (lf 34637770743823)) (node (lf 1990867) (lf 8707718980185845383210) (lf 1990867) (lf 1990867)) (lf 3391763)) (node (node (lf 10134659219) (lf 9371765731446508404766) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 6493893502061884063756) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1826971) (lf 3293511)) (node (node (lf 105014166282383) (lf 12214255662) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691372703) (lf 6936768483318561112078) (lf 106115691372703) (lf 106115691372703)) (lf 15906709733) (lf 878304191582781456))) (node (node (node (lf 13356032135) (lf 1597516) (lf 13356032135) (lf 13356032135)) (node (lf 1044931881915957412) (lf 1004399483322499084) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 42336231399437) (lf 1044938478381236284) (lf 42336231399437) (lf 42336231399437)) (lf 8523833451)) (node (node (lf 113810124972175) (lf 927825091357147160) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 122608298131518) (lf 35737416605713) (lf 35737416605713)) (node (lf 680007) (lf 1071971067906097208) (lf 680007) (lf 680007)) (lf 3473695)) (node (node (lf 1677910023) (lf 123155906297886) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665770) (lf 936836692819181580) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1810645) (lf 3359063)) (node (node (lf 864779649745617040) (lf 102266795671606) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356228145) (lf 882793497827508244) (lf 35738356228145) (lf 35738356228145)) (lf 15503777959) (lf 13087473688)))) (node (node (node (node (lf 1138821) (lf 878307491057238046) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 12482871354) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 90170691846180) (lf 1630403) (lf 1630403)) (lf 16040943787)) (node (node (lf 110512261243017) (lf 7379454313390888255504) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741897609229) (lf 116009886548010) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125265038) (lf 7010609514903689986084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523735103)) (node (node (lf 10035389090457605750796) (lf 376860) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16308953267) (lf 936836692550746120) (lf 16308953267) (lf 16308953267)) (lf 6510288981) (lf 3244337)) (node (node (lf 10330573028832560988168) (lf 105557411610668) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559227) (lf 7231916387398939181068) (lf 12953559227) (lf 12953559227)) (lf 942187) (lf 3211625))) (node (node (node (lf 2483101701) (lf 878307492667850806) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 113263120072776) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 855777398426681386) (lf 13893165191) (lf 13893165191)) (lf 139654017663182)) (node (node (lf 10403045515) (lf 9664299024) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994347) (lf 950352991003951142) (lf 34637904994347) (lf 34637904994347)) (node (lf 123709085524113) (lf 8781496947082539794470) (lf 123709085524113) (lf 123709085524113)) (lf 3318163)) (node (node (lf 114909770817677) (lf 17046683676) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339772796967) (lf 7674647250169005228040) (lf 31339772796967) (lf 31339772796967)) (lf 761931) (lf 3408193)) (node (node (lf 33537050976269) (lf 123151745384492) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148511) (lf 747685508603494414) (lf 34638576148511) (lf 34638576148511)) (lf 8929278100447367282850) (lf 3416479))) (node (node (node (lf 13221666949) (lf 13087752250) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 116009886015530) (lf 57728185999369) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 846774597218435122) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2023607)) (node (node (lf 9664831626) (lf 10200924184) (lf 9664831626) (lf 9664831626)) (node (lf 61027123585063) (lf 116010288349232) (lf 61027123585063) (lf 61027123585063)) (node (lf 64327672045637) (lf 855780690384846896) (lf 64327672045637) (lf 64327672045637)) (lf 3375385)) (node (node (lf 46730922074131) (lf 9371783745845017919518) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339772715033) (lf 6493920523659648335884) (lf 31339772715033) (lf 31339772715033)) (lf 2056395) (lf 3375437)) (node (node (lf 8191210140627843072142) (lf 12885426222) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 140200551866551) (lf 855761998687174670) (lf 140200551866551) (lf 140200551866551)) (lf 15906676901) (lf 13087408144))) (node (node (node (lf 22541666230281) (lf 14228414548) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747504683) (lf 1004407179904008204) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114947140) (lf 1071961175657136190) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056427)) (node (node (lf 927828394321764490) (lf 116558433779736) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11215841098488869093392) (lf 6936606350433440595976) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 103367511432038938879508502) (lf 3195173)) (node (node (lf 10268893331) (lf 11274649640) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 6272631652368769122316) (lf 105016045559979) (lf 105016045559979)) (lf 778271) (lf 3359067)) (node (node (lf 1008911880453030032) (lf 7600923349557583544374) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362575929) (lf 87970863284244) (lf 4362575929) (lf 4362575929)) (lf 13282128667113555558440) (lf 13086588956)))) (node (node (node (node (lf 1138823) (lf 10940039198) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 123157785346106) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 97926681079912863791333380) (lf 91270202982438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906717924)) (node (node (lf 7379454317793767399558) (lf 927820693310373904) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403964941) (lf 122608298491966) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412365) (lf 8781496945983028166692) (lf 53331750412365) (lf 53331750412365)) (lf 1148555360443547838)) (node (node (lf 88520417992845) (lf 1144014369366392860) (lf 88520417992845) (lf 88520417992845)) (node (lf 8929061901273685835922) (lf 7674584199774221926408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 6510288921) (lf 3359031)) (node (node (lf 972865490711134356) (lf 900819985864507436) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564735) (lf 7010609501709550452748) (lf 1564735) (lf 1564735)) (lf 1925349) (lf 3162479))) (node (node (node (lf 4630618117) (lf 12214255651) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174537) (lf 13825065036) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874309) (lf 1062942981286101034) (lf 57729796874309) (lf 57729796874309)) (lf 1126035163082014898)) (node (node (lf 15944059559947) (lf 139647641436176) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189316623) (lf 1004399485335765034) (lf 26941189316623) (lf 26941189316623)) (node (lf 1008921229322158224) (lf 7010555475006696325162) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3293449)) (node (node (lf 114910844559497) (lf 819741997224280094) (lf 114910844559497) (lf 114910844559497)) (node (lf 93694038668630720082395158) (lf 8560136001704948105224) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1007643) (lf 3522881)) (node (node (lf 10478164998020038606860) (lf 1144027563506122796) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 69823216705567) (lf 936836692953399310) (lf 69823216705567) (lf 69823216705567)) (lf 7047258181) (lf 3506559))) (node (node (node (lf 1543577607) (lf 13087801408) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824393) (lf 122604673761288) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443753096) (lf 103364830920760) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17114783927)) (node (node (lf 43431850270731) (lf 100065759117336) (lf 43431850270731) (lf 43431850270731)) (node (lf 26941189365801) (lf 1004407182319927344) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400632852) (lf 8707709976285125509168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3391773)) (node (node (lf 10182981046451145187332) (lf 105563719991326) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1405154423445192728) (lf 738678309214519308) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 6510321749) (lf 3440975)) (node (node (lf 123705863954585) (lf 13422362670) (lf 123705863954585) (lf 123705863954585)) (node (lf 1144019871287689398) (lf 8781505941087655018510) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7449927719) (lf 107212584615960))) (node (node (node (lf 79790579942186610048679940) (lf 15033720928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 90068884478223274941366282) (lf 950352989393338382) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114897932) (lf 107762877890628) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114816699)) (node (node (lf 9346855575561) (lf 954849988058529820) (lf 9346855575561) (lf 9346855575561)) (node (lf 12886352040) (lf 6936615357632695353352) (lf 12886352040) (lf 12886352040)) (lf 2023641) (lf 3162407)) (node (node (lf 10671546515) (lf 8264961092519480180776) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150620029098) (lf 7674584201973245181964) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1826975) (lf 3490139)) (node (node (lf 417827) (lf 7822320307239519846454) (lf 417827) (lf 417827)) (node (lf 106115691421873) (lf 747687708834709540) (lf 106115691421873) (lf 106115691421873)) (lf 15638257833) (lf 107215269134364)))) (node (node (node (node (lf 1335435) (lf 1335340) (lf 1335435) (lf 1335435)) (node (lf 1035927981128999074) (lf 109964048269376) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 954873085387358340) (lf 936839992696242214) (lf 954873085387358340) (lf 954873085387358340)) (lf 13503584176538450182190)) (node (node (lf 1812045835) (lf 100065222246416) (lf 1812045835) (lf 1812045835)) (node (lf 33538393350157) (lf 1004396186398179364) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412305) (lf 792724797640802342) (lf 53331750412305) (lf 53331750412305)) (lf 25770836032)) (node (node (lf 97316511015049) (lf 12885426204) (lf 97316511015049) (lf 97316511015049)) (node (lf 12684927125) (lf 6936741458422261956616) (lf 12684927125) (lf 12684927125)) (lf 1777877) (lf 3359035)) (node (node (lf 1269787) (lf 1144014369366392876) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 8781496932788888633356) (lf 69823350956091) (lf 69823350956091)) (lf 1925351) (lf 3195253))) (node (node (node (lf 9463472261) (lf 1144014371850010678) (lf 9463472261) (lf 9463472261)) (node (lf 26940786647049) (lf 17046683724) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874249) (lf 96767761121328) (lf 57729796874249) (lf 57729796874249)) (lf 204517015322708)) (node (node (lf 42334217707533) (lf 7822176175558769311768) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060943) (lf 1004406082405629994) (lf 61026184060943) (lf 61026184060943)) (node (lf 942163) (lf 7231970447087142141994) (lf 942163) (lf 942163)) (lf 3408145)) (node (node (lf 1204243) (lf 6863008537417445982238) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 8560226073697495678984) (lf 105015642841255) (lf 105015642841255)) (lf 1810635) (lf 3227973)) (node (node (lf 10551960982613777399830) (lf 15033172012) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823216607263) (lf 7010510423617259749390) (lf 69823216607263) (lf 69823216607263)) (lf 7315693605) (lf 878288798419763216))) (node (node (node (lf 9597689991) (lf 116559171977292) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289445) (lf 1004380791624548364) (lf 128104984289445) (lf 128104984289445)) (node (lf 15772278987) (lf 127554087092280) (lf 15772278987) (lf 15772278987)) (lf 16510681304)) (node (node (lf 43433863667727) (lf 864774696439644184) (lf 43433863667727) (lf 43433863667727)) (node (lf 26941189333009) (lf 122608163455032) (lf 26941189333009) (lf 26941189333009)) (node (lf 990909030104334484) (lf 855787287454646328) (lf 990909030104334484) (lf 990909030104334484)) (lf 3522845)) (node (node (lf 954846693886673028) (lf 10603823134) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33539064487979) (lf 801728703997820940) (lf 33539064487979) (lf 33539064487979)) (lf 6241820701) (lf 3391829)) (node (node (lf 106113677861009) (lf 14227767342) (lf 106113677861009) (lf 106113677861009)) (node (lf 1144019321196298398) (lf 792721505279934484) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 16577798375) (lf 107212584878104))) (node (node (node (lf 79791760605869320014209030) (lf 1144037463741677664) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 128654337392778) (lf 1004406080526581774) (lf 128654337392778) (lf 128654337392778)) (node (lf 100948774286038799349235726) (lf 6494019616045590200356) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906611389)) (node (node (lf 44531361898505) (lf 11274616860) (lf 44531361898505) (lf 44531361898505)) (node (lf 105564995911824) (lf 738678308946083848) (lf 105564995911824) (lf 105564995911824)) (lf 1728663) (lf 3309863)) (node (node (lf 1253401) (lf 900812289551695912) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 6936741460621285212172) (lf 1548349) (lf 1548349)) (lf 1013431976714764496) (lf 3408225)) (node (node (lf 1466531) (lf 116560447045686) (lf 1466531) (lf 1466531)) (node (lf 869299194305052832) (lf 90170691354660) (lf 869299194305052832) (lf 869299194305052832)) (lf 7315742763) (lf 123158389325852))))) (node (node (node (node (node (lf 155659) (lf 139651063988252) (lf 155659) (lf 155659)) (node (lf 11342749829) (lf 105565599039546) (lf 11342749829) (lf 11342749829)) (node (lf 565315) (lf 1044925284241702948) (lf 565315) (lf 565315)) (lf 15906726091)) (node (node (lf 92919001391241) (lf 900799095143366672) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131661) (lf 116009483894820) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 7010555471708161441828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 15839494332)) (node (node (lf 44533509398537) (lf 100059182383132) (lf 44533509398537) (lf 44533509398537)) (node (lf 11289920813158002606098) (lf 87970057486344) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 2023575) (lf 3359023)) (node (node (lf 10330428896601853558792) (lf 139649252048936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1423172670715281452) (lf 792710503989641228) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 843877) (lf 3539297))) (node (node (node (lf 1089541) (lf 1335342) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 123158187999296) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 801734202898137130) (lf 5302198343) (lf 5302198343)) (lf 1144045712696983758)) (node (node (lf 10403029131) (lf 7600923328666862616592) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 1004407181514620964) (lf 59926403915789) (lf 59926403915789)) (node (lf 123709085573321) (lf 7010609516003201613862) (lf 123709085573321) (lf 123709085573321)) (lf 3252619)) (node (node (lf 97316510998665) (lf 13825064988) (lf 97316510998665) (lf 97316510998665)) (node (lf 12617810068) (lf 7010555456314998652936) (lf 12617810068) (lf 12617810068)) (lf 1777865) (lf 3277117)) (node (node (lf 10671579275) (lf 1008916274136809516) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956079) (lf 936825696092291084) (lf 69823350956079) (lf 69823350956079)) (lf 1925283) (lf 3449251))) (node (node (node (lf 11074117765) (lf 12482723875) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 9371954912317672259668) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455598217) (lf 1062946279820984368) (lf 114912455598217) (lf 114912455598217)) (lf 2023667)) (node (node (lf 79174300680324) (lf 1008889885857513496) (lf 79174300680324) (lf 79174300680324)) (node (lf 61027123585067) (lf 1062965521945559082) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728659) (lf 8781505956480817807402) (lf 1728659) (lf 1728659)) (lf 3178773)) (node (node (lf 10403094675) (lf 7084387480700872769566) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220062870) (lf 6936615359831718608908) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1728715) (lf 3408201)) (node (node (lf 8191075032088930599054) (lf 1144014369366392878) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117047) (lf 8781442890692871716878) (lf 140200686117047) (lf 140200686117047)) (lf 15638241477) (lf 878307490117713936))) (node (node (node (lf 1122313) (lf 139651063988300) (lf 1122313) (lf 1122313)) (node (lf 1044931881915957384) (lf 122604942196748) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 59928820162629) (lf 1062952876890751036) (lf 59928820162629) (lf 59928820162629)) (lf 8523833403)) (node (node (lf 711647915559436422) (lf 10201169944) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737416572945) (lf 122608700784708) (lf 35737416572945) (lf 35737416572945)) (node (lf 974931) (lf 8781505966376422457404) (lf 974931) (lf 974931)) (lf 3490079)) (node (node (lf 3691192343) (lf 139648580960286) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 1044923083876270092) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 794719) (lf 3424599)) (node (node (lf 1008894837821472912) (lf 9371783759039157452854) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4362592313) (lf 936836693356052500) (lf 4362592313) (lf 4362592313)) (lf 1908841) (lf 1144021517937393688)))) (node (node (node (node (lf 1204357) (lf 107212987531294) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 113262180548666) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 765703206855852070) (lf 1663171) (lf 1663171)) (lf 16846250155)) (node (node (lf 6198790635083801870468) (lf 92368640737296) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964965) (lf 122607358967856) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092016033906830) (lf 7674692301558441803812) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 115457101795695841518534718)) (node (node (lf 10035389090457605750792) (lf 837769590141796380) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12550824083) (lf 1044923083607834632) (lf 12550824083) (lf 12550824083)) (lf 5973385289) (lf 3162419)) (node (node (lf 10330573028832560971784) (lf 5100650540) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12953559227) (lf 8707655913298387664908) (lf 12953559227) (lf 12953559227)) (lf 942115) (lf 3309929))) (node (node (node (lf 4630585349) (lf 107214598144054) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061863) (lf 116561655005256) (lf 31339370061863) (lf 31339370061863)) (node (lf 1646665) (lf 882798996190953514) (lf 1646665) (lf 1646665)) (lf 139654017630414)) (node (node (lf 11476787339) (lf 113259361976336) (lf 11476787339) (lf 11476787339)) (node (lf 26941189349391) (lf 1004399485067329574) (lf 26941189349391) (lf 26941189349391)) (node (lf 123159329751240) (lf 8781505954281794551846) (lf 123159329751240) (lf 123159329751240)) (lf 3326211)) (node (node (lf 114910844559501) (lf 92369580261406) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424767508531) (lf 846751500763332616) (lf 65424767508531) (lf 65424767508531)) (lf 761883) (lf 3440961)) (node (node (lf 10478020865789331144716) (lf 622636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705591) (lf 765699907113009166) (lf 69823216705591) (lf 69823216705591)) (lf 1876069) (lf 3359103))) (node (node (node (lf 13221798021) (lf 107215269232704) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 1004392885984198664) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560226109437932765320) (lf 882803394237464626) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114783987)) (node (node (lf 9463480452) (lf 7084369463003828371480) (lf 9463480452) (lf 9463480452)) (node (lf 61026049777679) (lf 122607358115888) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 7231970450385677025328) (lf 64327135043605) (lf 64327135043605)) (lf 3408153)) (node (node (lf 46731190542357) (lf 7379562407478526738462) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 6936642381429482881036) (lf 35737953443865) (lf 35737953443865)) (lf 1663131) (lf 3391821)) (node (node (lf 8191210140077751713934) (lf 1144019866924613678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200551866527) (lf 7231970431693979353102) (lf 140200551866527) (lf 140200551866527)) (lf 15369543845) (lf 1144021517400522768))) (node (node (node (lf 40133852274697) (lf 14228676692) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841543503883) (lf 1062972117002059788) (lf 25841543503883) (lf 25841543503883)) (node (lf 100344237589254090412032012) (lf 936856485370658884) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2056379)) (node (node (lf 927828394321764486) (lf 123155503644696) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11215908654132681310224) (lf 7010393326728413020168) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1777875) (lf 3260709)) (node (node (lf 10671562903) (lf 864783491727212584) (lf 10671562903) (lf 10671562903)) (node (lf 103916399648939) (lf 6493992581253686394892) (lf 103916399648939) (lf 103916399648939)) (lf 1843423) (lf 3391835)) (node (node (lf 303139) (lf 7822284278442500816950) (lf 303139) (lf 303139)) (node (lf 4362575921) (lf 6494019607249497178132) (lf 4362575921) (lf 4362575921)) (lf 1621353597059530792) (lf 100066497314844)))) (node (node (node (node (lf 1204359) (lf 13087522846) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 9371954898024021098554) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 846768000148668454) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999)) (node (node (lf 7379454317793767399556) (lf 9664036880) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538393350181) (lf 130852622024787) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535523155985) (lf 8707718976887310499876) (lf 44535523155985) (lf 44535523155985)) (lf 1148555359906676926)) (node (node (lf 97316511015053) (lf 864793387331960860) (lf 97316511015053) (lf 97316511015053)) (node (lf 12685041829) (lf 6936723444023752441864) (lf 12685041829) (lf 12685041829)) (lf 5973286937) (lf 3424567)) (node (node (lf 972861642219094152) (lf 100060658843692) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244535) (lf 7231970430594467725324) (lf 35738356244535) (lf 35738356244535)) (lf 1990885) (lf 3285391))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999399) (lf 14227767372) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120437257) (lf 1071950180540858410) (lf 44535120437257) (lf 44535120437257)) (lf 204517015437412)) (node (node (lf 15944059559941) (lf 10200776728) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026184060967) (lf 950357389318963242) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329702032) (lf 7231916403891613597738) (lf 123159329702032) (lf 123159329702032)) (lf 3326217)) (node (node (lf 114910844690577) (lf 837756396002197534) (lf 114910844690577) (lf 114910844690577)) (node (lf 93696104730989123407855654) (lf 7674701293364533772296) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 104576584825608356753915930) (lf 3547567)) (node (node (lf 10478164998020038557708) (lf 1008922871206674476) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 34638307647519) (lf 1071944681774759950) (lf 34638307647519) (lf 34638307647519)) (lf 7047258149) (lf 3178881))) (node (node (node (lf 2617319431) (lf 954873085252239432) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289447) (lf 1004407179635572744) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663051) (lf 104464342564920) (lf 1663051) (lf 1663051)) (lf 16510681304)) (node (node (lf 25840603766799) (lf 7084387477402337886232) (lf 25840603766799) (lf 25840603766799)) (node (lf 35737416622125) (lf 1044957720908464176) (lf 35737416622125) (lf 35737416622125)) (node (lf 990910679573217476) (lf 8781496952580097933360) (lf 990910679573217476) (lf 990910679573217476)) (lf 3440925)) (node (node (lf 10268876947) (lf 9371810767442782191646) (lf 10268876947) (lf 10268876947)) (node (lf 1531963) (lf 747685508469276684) (lf 1531963) (lf 1531963)) (lf 6510321741) (lf 3457359)) (node (node (lf 106113677910161) (lf 622638) (lf 106113677910161) (lf 106113677910161)) (node (lf 9371810785588751548574) (lf 8781587005880947834894) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7986798631) (lf 878301993096364056))) (node (node (node (lf 79791760533807327459983364) (lf 15033172035) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90068884532266470469812234) (lf 1004396184921784334) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 114359947657296) (lf 1695823) (lf 1695823)) (lf 16846315707)) (node (node (lf 26939175854093) (lf 10603446300) (lf 26939175854093) (lf 26939175854093)) (node (lf 11879645328) (lf 7674485120582419595272) (lf 11879645328) (lf 11879645328)) (lf 1777815) (lf 3211559)) (node (node (lf 10671546503) (lf 100066832859176) (lf 10671546503) (lf 10671546503)) (node (lf 9224227824150620029082) (lf 8707601870102859120652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1843297) (lf 3539291)) (node (node (lf 1351843) (lf 109963377180726) (lf 1351843) (lf 1351843)) (node (lf 106115691421857) (lf 765702107344224292) (lf 106115691421857) (lf 106115691421857)) (lf 15638241449) (lf 13086851100)))) (node (node (node (node (lf 1597579) (lf 1597484) (lf 1597579) (lf 1597579)) (node (lf 1035920284480454790) (lf 9371846814931498893376) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1026930679425286276) (lf 1044926383753330726) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13503584176538449985582)) (node (node (lf 2885787659) (lf 7084387473004291375120) (lf 2885787659) (lf 2885787659)) (node (lf 59927477755949) (lf 1004399484933111844) (lf 59927477755949) (lf 59927477755949)) (node (lf 53331750395977) (lf 6936768496512700645414) (lf 53331750395977) (lf 53331750395977)) (lf 3162371)) (node (node (lf 114908697059465) (lf 1144019866924613660) (lf 114908697059465) (lf 114908697059465)) (node (lf 103366039732372) (lf 7010528434717234380808) (lf 103366039732372) (lf 103366039732372)) (lf 14564368537) (lf 3391803)) (node (node (lf 2080612379) (lf 1008908577555300396) (lf 2080612379) (lf 2080612379)) (node (lf 35738356211759) (lf 846753703544717324) (lf 35738356211759) (lf 35738356211759)) (lf 1990887) (lf 3228021))) (node (node (node (lf 10000343173) (lf 1144021519950659638) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128485) (lf 116562057658446) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 846773497706807344) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2023543)) (node (node (lf 42334217805837) (lf 8264898033328603856920) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637770743847) (lf 950363986388828202) (lf 34637770743847) (lf 34637770743847)) (node (lf 679955) (lf 7674692304856976687146) (lf 679955) (lf 679955)) (lf 3457297)) (node (node (lf 3422724115) (lf 7084369466302363254814) (lf 3422724115) (lf 3422724115)) (node (lf 855784546461073558) (lf 8707800026287440527368) (lf 855784546461073558) (lf 855784546461073558)) (lf 2056413) (lf 3260741)) (node (node (lf 10551960982613777399822) (lf 1144037459110920236) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691405495) (lf 8781397854696597929998) (lf 106115691405495) (lf 106115691405495)) (lf 7852564549) (lf 89619861700624))) (node (node (node (lf 11208302727) (lf 116561319460940) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 1004392886252634124) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 10738368568) (lf 13893197963) (lf 13893197963)) (lf 16510681304)) (node (node (lf 87420906365067) (lf 7600923333064909127704) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416622097) (lf 122608297689144) (lf 35737416622097) (lf 35737416622097)) (node (lf 729159) (lf 936852081955274808) (lf 729159) (lf 729159)) (lf 3359007)) (node (node (lf 1237015) (lf 7822347315643144585246) (lf 1237015) (lf 1237015)) (node (lf 34638576115755) (lf 87970325921804) (lf 34638576115755) (lf 34638576115755)) (lf 6241755165) (lf 3424597)) (node (node (lf 123705863905425) (lf 15033172014) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581121) (lf 801728704534691860) (lf 1581121) (lf 1581121)) (lf 15638257831) (lf 954870333587488792))) (node (node (node (lf 79791760605869320014209028) (lf 17046986878) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1053944578863022218) (lf 1004407180038225934) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 100949364644900102929465358) (lf 6936741473815424745508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16779149500)) (node (node (lf 44533509398543) (lf 1144006672784883740) (lf 44533509398543) (lf 44533509398543)) (node (lf 32439284424723) (lf 747685508200841224) (lf 32439284424723) (lf 32439284424723)) (lf 2023647) (lf 3326247)) (node (node (lf 31337759301653) (lf 11274911784) (lf 31337759301653) (lf 31337759301653)) (node (lf 35738222026781) (lf 7010528436916257636364) (lf 35738222026781) (lf 35738222026781)) (lf 8302034753247350751392) (lf 3440993)) (node (node (lf 1351717) (lf 123157516910646) (lf 1351717) (lf 1351717)) (node (lf 106115624304816) (lf 846766900637040676) (lf 106115624304816) (lf 106115624304816)) (lf 7449960523) (lf 286748))))))
set_option maxRecDepth 524288 in
private def p20841 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab609f8633080e16fc2678d2b083202fc356428180a22ca41438b2103ee0034027828104fe2cec5968357080e16fc26781f50c6604fc184870f0d421b1c39c8153017e1062365c051165207dc3658d35041600340238af1050e0a8414e8b21167e2ccc304898e9a6b1b2c0288b291a67173459ecb3f05420a245788b21008e1c9605480ce8df31ea438746cb8d962cc2356c63b02a61a1e35687a28cff19fc29f86868d972d0c36585bf16562cea365c6f9167a2bc40288b290d962ccc1f58b43009e012c59d8afb035a133c392838a9a631cfc3d0c7970f412cf602386f892d7102c21146f980a22ca40fb820b0b922cf4124896c8d972d0c0288b2903ee296418e8afb16621be4023820b1656172459d8b3d099e0924365896a8df30c5c596831d15f62d0c0fb8af100622cac59d84070b7e133c69584190df211ac59f85cd0c12082c006898f872209fa37ccaf116562cec5a185bf063a2bec2678317165a18cc0fb8b210df2263c2e6820b001634c404f831d15f60c5c596813f168618cc0fa8b3103ee1c043878275060e18041968b411632178410f4d2b8c661aa639f86a90f4218e24c7cb3b15e22cfc235898e9207018410f46f9964201445948d11055e1be40308af6870b0fbc1c246f99642014459481f71a220ac410f85e1168111563d486f487131a9c37c436f8c0a181c2a9435f85d61bd43d487088503011c578800d00a22ca40fb829d05422ccc59f836f050109de3d5870280a309dc57d81f708aa093c5958b3b1a720d7c59b80510416002c10f821b0bbe0ca419e8b3d165a16d409f8b43099e18cc699830686bf115469c835f0711014613b8afb168611541278b2b0b92113c69585af0b2634645908d39167600e420381f7043a087c028806115ee028c69a835b166e0cf4596813f0c66002431c89030d3d34d6194827715f62d0c22a824f165617242278d2b0b5e34e41c48b37067a34d268cc24f03ee34dc10585930b2a346269cc24f03ee07cc0fa8b21165a34dc10585930b2a0874185827a9a6f002c006821f0b3a09f21afc24f03ee0d5c1ad8b2104f609e42ca800d04150d6e1ad835f1a6d0e2622a824f03ee0e2400680150416164c10f4d37965a1e7e18b8b3287130e24023879e92071ea43cd479f961a04ac064438984ee11541278b2b166207dc1c4832906562cb418b8b3312061734105800b04350e26578827715f611541278b2b16762d0c26785bf166234dc18b8b3307c206b41c487258e4a1a9c3cf863c9a6f2bec5a184cf0b7e34d659686331a4e34ce3878d318d421e6c31c4d2f8c1209f222ac4551685349e09f83029a4709f43068b40870b06b404f8291070a09c46918722963f1c3c3d4871888ab2c6413b8afb03ee115459683171666349c59e825d0b922cac1058b3b008e133c57881ad163d349e59885b3046e174c69385e89a5b102c02785cf083d34ae26484cf167634a6205804f0b9e1082693c5b304ee2bec3c686a50f3a18f426484cf16763496205804f0b9e108a365c51d09b51ab635686ca92072bc457d81ad12062cea691c7a90e012c7e59985bf163e18f43cf86a70e4a0e2c1548291167e2c84690c6090c29240e59f846b0552240a22ac1f104ee2bec598813f0c660cb4183870f0d421e6c22a8b2b167616fc267863888ab2cc419681f10c6609dc57d813f060e1c4435286f70e1e1a8438c822504ba2cf422a835300b62c341ef8af712d3048417c427783ee012c13b8b3f0b9a082c12e831b167a2cb45a185b312d1347e37b8d1d8f561c4213bc04b166207dc13b8af1063a0c6c5998b2d168607d431985b912d2082c2c985950b922cf431b879b0d421bd43878d1b16323474182835706ba2c84054827e9a3b0ca410e4d1b83ea08dc1968d1a92d318cc0fa8d1d166109de13b8b2100962cc418e831b16662cb45a182a903ea18cc2dc896916563476112824f04ba2c6459e832d0c6e1e6c35086f50e1e346e22a8997800a0c1a4b4cb2d166207dc59d846b12d2082c127825d16320cb44cb864d068a13dc32e4969966207dc2c985950b92082459e8969046e2c6468cc21f1a2f005413e4277813e0a5413b831d16651ae63bc86b89673146c3d2c56509b109de2fe81f306362cb45a1835d0b7218cc13b87010d421e6c31b473d8f4a1cf2595c1f7009e173c1054b27865a2cc2591c1f300b60b0410b47678f621b7a077c4ed0dc61e9c3b340ed81da0054077449b9646126c4568493115d2c8e4558a2b092e28b258fcb3307da2cc224dc4a1093628d258dc0570ba6085a156cb1b055a2c9c1638b2a855b0ac41568b3896372c6c59182bb163d345605782818c120a02689c28506ba262a3a5c7990e95344658c8b2905562c82687c2df119934362b785230b0112362b8848c9a17168c13d4d098c1e09f233cc37b0cf219dc2d64d07834e009222ac5d30431113e22a84f3089d341629481969a0714a40cc4d018efa17c63d6875c8bdf17c42c385ee99ff157426981b119fb1d7c3d386d699f715640d8857919f31b543d6877c99ef11642374cf58bb618a2246c42b091933ce21587b58ade129c244462f8c1a0a02316c62f0b3a18b2373c6df0f621b321bac52b0331066e37387850f69064e0cd84f703250dce1ba855106e533c62b6819f19d933be0d481c899db0e84055c16b0379029e05380ab0aa5) (ReplayFast.packedGroup 6 0x2060428081004935162b986690caa0f1c34a4d438a52065238fc7ad0e3d134625d841309a11c563d887149a8314942c047658f621d9427647358e6e1cd23d9c7b30eaf1e643ab4d3f829e062a3cfc56f0f3d34f61c984049a77056c26c4d398bbe17ea69bc64d0cb534461c78d1099df15d46774d358a2612942bc4cef878233ba391c4c10e451636260858c8dd31cdc3744d338aa21a0238bc7a70e2d348e3bf8d1f8f4e1b4268bc6571a27192c32385ac9a2319bc3404d0b8ae60f240e485510d29296e2b381a30af21dec3d881630762296a578caf10dbd2d0633986710b592cfe26286710c692cf61648cd6967703942444b378982136226bc4c109ad1e0e3c287829663180c3804b2d83420dfc0d94b2991261b3a393c19f02c61c9c0de4b278dce062a04bc1630eb9025604a800b012d2c862ed85c50bf510fe037843e963319242b986690d292bee185837695ef14ac0ca4af18f621dea52dc6df037929660d380df038d263628884bb1319265e3c187850e651ebe3d887ae931f03d40d8470986160d0a1e6c3cd0e1126262b789888ebb15b41cd81a30379110e221875d0f5a1d1a3afc7a70ebd263626a818b13171d743d686ce878719d4324857307861a524c4c5230f3d24062ed869291271eb436a479f8ac616023a0c19f19e21c9e0d987258dbe1ec436947238aca147426c47138c921c4628e865a8bcb14542bc45e38bca178c284470f8c1a18a2384c6750e0b195434a4703808a033a380c5c50c291876346861c8deb045c06340518bbe0142365c5e10c51034609580cd819a003406846a78a4e1422352c52b032d1a8e2f0860d1a2e088a350c60904f51a7e2ef8257120519863cb87268cb307141e9458d8ac2136220cc527071717e432e4385815e09f21afc5650d010bae203846b08310ba600580e685771de43a042b988aa1baa139c5d30bd9099e20384cf082d00c63658031040f094c04cc65909ea1982028c061044500c615c80511a222c6459081f300621b2c1128b3105760264596832d042a1bdc35287030e22081c599835d0cf61634139420785722c840f9831d15f604fc1838633168502660288b31165202641f5879e81330aec04c82b900a2344458c8b2100621b2c1128b29062e2ccc103831b15f6099c59f85fd070a1a84384872305d21a7c1c542678d96014413385c907ca2d040288b290572344459886cb06be00c41128b2116320aec30082eb070b07cc37a8701042e000c13a435f80a20fc459442bb8d96081c2c586cb00a20ae46888b19164207cc112838506be2ccc18b831d165a2bec15d813f00061a8a1afc3850d96014458c858916620ae46888b2103e600c41128b2907d61a9c13a800306be084a175c6a10e120baa353c05116522cc41f583850d96089438086a10e320d4a1c2c2b900a23444598858916320cb4596831716662ca41f58099164207cc01883850d421c0413a809f01462bc457b898d080a0454065438580a22ca459886cb16320cb4596831716660fac3878afb01320ae46888031044a1c2439182e9070a1a7e07981ad018e2bc21c2c05116520fac018838a85770ae40288d1116322c840f980310d9608942c4858b04ea1c0c38286a50d4e2cc437b8713065a265c10942718b4618a204cc099057201446888b19164207cc0188b2905760d5c13887010e0a1a8435387230e260e142c58b310cf62cb418b8b3307d60e1a1c2c09905722c840f9803100a2344415d835704e21c0c35286f716321b2c112821516462bdc052870f15f60e1459983170d3d1c3e18d869f964e2cb21c2caf105722c840f98051070a2ca215dc03105720144688809916322c840f986cb044a2ca459882bb168218042ea82750e021c0c35086a50e461bdc10a8b23065a2bdc59680a506360c5c5788afb166606b41f5838a85771b2c02882b91a222cc458c8b2103e6089415d8af700b61a7c599831d062e2bec5a18b2d027e18cc19686a3860e347c109469f8d9608241be867f07cb180c30a435b8d3e002215dcb3105722c84018898b06b62cdc0288b29014a2bc41f8898d05762ccc6898b2d06362bec0d6890085770fdc58642b99662014459482b907ca2cdc1f58b3306da00c40fb8279015202bc578813915ee03dc44b42b98062014459481f705722cdc15d8b190d46005405480af15e204e457b80f71122224c15e8b410c1a178413d83bf04451a8e15c8b3705762c640188051165207dc13c827d0c1a2d044d28993077e0af43518af685770ae459b8b3103ee0aec1968b2d06e209e415c8b3716620aec1968b2d06e20ca40fb801b1a160c5215dc03100a22ca415d80a9015e2bc409c8af701ee0ad444842bb85722cdc0188051165207dc13c827d0c1a2d0415b898d077e262215cc2bb015202bc15c42bb8062014459481f70576264a351c06104fa167411142b995e200c40288b2902722bdc07b82b911210aee15d8d228cf707c4196830485031a8c004403180a22ca46998051165207dc0188b33053a0a1414f8af116422cfc0548d2e80630144594831d15f60a04013803115e219ec59f82890e4a2c82140c05116522cf41408af10cf7011c52c8a5b019e19f433d80a68d5b1e743d5878c8847101c2df84cf08310a0618e8afb1686014459482871642182452c814b05020c5c59686ad1676102c2118b391a59)) (q (ReplayFast.packedGroup 6 0x11443d4c5030cb91e762e3841a8f330d3452c47978ad23532393c56d0e4d1e5625d8cfe8f23159c67d47898c8a353a3c2c51514b518762e8861c8ef30b846b247778ace34d2350c1f90d411dd60fd86a085d716ec17546a383f61a8a0fac1f51a4d1dce11c8b1a837f15b40df421383e2084a183c1f5060d0c160fa8304861307d4184430383ea0c0a10bc1f1042d08560f8821484eb07cc13a4415880e105220bc407082d080e0f7820288fb15a423e44d5897613520e1c56d038506ee2b681ba838315b40e0468f8ad61a3a241c569090512062b4848088f715a423d447f8ad211fa102c1ef040908060f782008ed31e143b446db8f0a1b6a140c7ab05011dc63d5879c8e771eac39d46ed8f561bb23a8c7990ea11afe3cc86be8d8b1eb436246af8f5a1aba3a7c7ad0e9d1d163d8874482871ec40a1471d8f621c72383c7b10e0d1ca639487908e871ca43a144298ef210a235ac7790d691c6e3cb871a8d931e5c36445918f5216421adc7a906b51dbe3d487948b231e242c845378eee14da3b6c7730a6d1dae3b885368ed31dd429b47458eda14da362c76f0a6d13b63b484ec8d871dac27644298e8a10a20a1c6c302851abe362814280131abc0044d818ba608660f882189af305ac0dec56d0379359e28a85798ace15e26abc16f039133b62b68cec920315cc4804b3b8a562cea211c039084501460fc8050870b07ec1c2490383f2240a68ac1fb1a2934260fd8d088c5f07ec317441b8816106a210c40b084118d62628634841707dc105422183f20882111c1f9044509e60fd82788b0715bc2c145818ade16022bfc56f0afd15f62b7857c843f07e410f421d83f2087210dc1f90435137626084dc89b7130426d441d8816107220fc40b083d12262b884888b0b15bc2c2427b83f609ea13fc1fb04fd09f60fd827c891715c424544878ae2121a247c571091d1a4e2b986928d2f15cc34b4b1580622c5218ac1fd062935260b98374839b15d40e641c78aea071a0e4c5750391072e2ba81ca8d2b15cc34a46998ae61a6259fc3cb1a91193e3278b3e8d3f07e434f4d558bce02620e7c575039d354e0d183950f4935360dd853308f9333621584a908a529660b385e58a2a159c0c68d230bc9023e01e808e9203194c48049a78cd21c124cfc571085614223d3c71f0dc11b9e2ba8a588da305cc0cb40df81be038c01244d992da13644d287a70da21b9c28e85230a4e267a3d2c56d02c606f236ac55d029e2cb2368c7a70da2269426c896d0daa147429389a10f4a0d3c46447a5919226e46a689a88dab19a46ab83950ab2354c4d0837f1aaa0fcc39687ad0daa2cb40a587a5119723240a789b88f4f14ac373cd770da3269426c896d134e1b4428e85230a4e232c4cf46d192da26944d38d53134a269c4b684d91342268c4e0839d137a158c2b7857d0f3e0dfc46486e71aca225c1f9806d0e5e1d743d389b90da21e940a581868dcf076425689310dce26a24d3c52b134a25b44d383491a6e266a4d3c9c112da26944d384d913420e744de879f1a82077c6b282fd1a6e0f5c66649bb8cda19ac2d649a7934a268e34d89c08e931e9c3a444d38976053c5968cfd09a5267e4d3899f136e231c039834f0eb9232e4d1834f0d36232a4d1c9a30d3626ea6b0c3f31ace06326a9c349069e34dc46149a38d36268a39bc82107e51b7639b86dc9377232c4d589bb1a9b01cc3aec55d029e061c5948b2c8dcf145c0398163031a1b9c3ae4d3f8692358269dc6491af92cee326865e937f15d421584a91675147e28f8d3a8e0b15d41e88704935b12ec2694999817606d226ccd6d09b126360a7898c80e301c4088482191261cb236fc7530d750d062af834089b3354c0cf866f12da26946bc8821118e0d3c0b189990dbe1ec436686d31a7e142c28889b7098226b42af84d89333067c2b68cf1037a26641d483cd137d34fe69f818b136e26560a58722904335e4410850d0a2a26744624821934a26541e6869b10420e4418583210646012c10585cd0cfd26564d2869b132a35346bfcd770a3a26e26a6c9bb133b15946b549959aa626946bc869b033e25b42b6866f133a355c1ca8d770a4e26541a48ced02d61b7c3d886cd1a7e23224cac56d132a230c039834f02c635340c6499d833e15b4465899d069e058c0a78b2719d935e66bc89bc9afb14ac32d4d799af226926bdc1f7064135e6295869b0cb619244e04d778c92196a6b9c3211ae60c8a355c0090ef21aaa6bac899017626c226cc5650d0213641be814b036502ae2b683bb01550f362b983cc9ae7012c1054d718ada0edc0554d6f91261af26a9cd6d1aa51b0639b86c09adb158c6b547538f621d4a6b5c66f07221a026b4c66f07222bea697c0bb135d063e0fd8d2e830f063c27181869a9f0ee46a74d418ac615bc0ea8d409acf347c3974d6585ce0b6c44847a589821e92270c4e309c20cea6b1c0bb092e04326b0c2db073e0fca6afc4f71abb141c32d4d539aa635644984d5b8cde355a6acc66f079e355e2b986490d292ce62608b389aa727046a989a49aab0b6c4c94d538d3626f26a8c5111a7d34ee26085651a75055e0b7857503a2071c0cc819501be055c0404d4f841e0cea6a6c6e70379352e0a781b29a9315d40bc81a9039d0d0605d81b0867f0cfc28383409a8f15bc6a040ed890a03b2042c0891a05) (q (ReplayFast.packedGroup 6 0x18062f08902870b15c42ba80af00c203c219ac33515c22b3c11f8aa0866f14ac32f4335866a2b5c1218a9e866b08ec1248aa885db0cdc275833484eb18241c2409f813e09d213bc4471a5909d630082b105da09dc13a485f80f21d0c35b485d90be21740124e2782263692712ce251456126451a4e25892a127c5164e238a3a159426b4e218c2e123a224c4490b8e010c2104e1f89aa33f41a04e1d8b8a1972056c147015a0092578c4df09d215e457881bc99ab2e2464282a719a9107e02185c70892107a70dc6090b9a1852652c20f0772329270cc3930801385e2b2896a997f004400e80c69907172c33f42e985d203225bacb75191e0a345cc4b7585220a2c5ba4b83997e2e0c1518c829c2b0c9c709c149062938461c9867e9c1f003400d815c802f002c00b815c9c1b08b41198c849c1717341054e09906221146da88109c0f1b043c34e0583a607223ccc50d0f31380e05d81109c0307843cf4dff96b20a2c5aa489991321b826b7ccf903692fae1478bea8c1b06d46b7810c8a5f083c60a41b78c1a09ea0d7c1af0a5e06da6fec8830946239a6fdc47f1beb14b42bc4def875630b20bac06f02e936be3c785ea9b47012c26e4d07893233ea4d8c9b10ef914fe6d786e082ef14fc2a0837882eb02ec250810a81bf05d406f8175039a072c0bb8d069af302940754d239a4635426bac5eb0e521bca6b4c3c103520dda6a6c1a9039534be27b850508a105d60d281750391342e28685590dc21d9c44985f10ef606c44d684690af102de286855d094602ec2bc87910efa14cc3a78d8508e502d605b80b499731ad43c74c7f81762d22593c14f0a22067c5934c7d8956160a2c0cc7d0b0213d427b8d0a98fb150429f83c91b460f2434a45858a4212b42c2498d8aba059c4c64b7b833e1e922d1c5a30c292c9e0b58b271af11d56213875496db2db463f8c7d19660a8c5bd4c7f85060a6414b8b7c98fb0a2c1468b8896db2db46428b6f052231f25b6ccb916da0a7463f4cb9850e0a145b84b3f99b22e441488cb8936b058c59387a48eab01bc3aa49b18e9e11ca0c5c16703151c2e20989ac84fb003413e427784ee1c2a312c9b90c4a232244cc893036918964d28625120a053c0ed81e30aba225c498819f0ac634444d08899118e1b844498d2f0361189631288c8935715041df8d68931f1b6c390479995e237a23a4c4a301761e42312c98f120a18944d289bd0e92266c6f889bd0e92266c0a7855d03ce24c40b1864d0132196c27b852713522cfc4d088c70dc21b8c3b38dee8e93053c2ae89ab1bc224c40eb88970e9226a404c85f912da01b43cc84a3135d26ae0b3814f0aba1b8437187670be2347c3bd89ad1aa206242bc834d086e02644b685f91351263e4d28df513811d260378777094a1d223b1c5231a6d1d6e0b1819f0a22053c2ae8d4d09aa1d6c3b187670dba263c0dd49338e8a1b4a236c50f08d922660ed88991bf224ca44cc89902c6067c288814f0ac615740f18d8d1bea35d44d881b10f2a104c36989ab0ece129c4da81ba9133078c44c8df98a4635da05ac0bb016a1054004c743001137de2e2867e9beb2c641fb8df3813219fc2e2867f0cd219241f286929be305e432683c5068e026432d85270726177c33f83ff0b8a095c2fd4d0985e20ffa59fc38f077e19fc1ff83470b8a0bc469c438d87922c621b9c3c5071a06a459f830b06e60ddc0578d088e931d243bf4def8be2347c3bd8189135a10dc6f4408f80be023a6f6c40f0aa537ae06e81ba9bcf0ef46f34de98aaa15e21dbc3b71bcf035c0e0470989ee13d41df87089bcb0ec40df4da9835235a24dac0d9136926de06c81ba878f0f1c5a08694918f068c6d446258c4a231428a89b68c4b144428688c68c47189431185ac9bc7172c20f4de1833e02aa6efc19f0379377636987670ea636de6db81ba9bb705c40494dd981b22ed26ebc4a90856121a6eac19f036518d632386349ba7012420e4dd18a0e06526e7c0d9037d3736213847a8d0b19bc1c886849b971e2c2f44dc995e215e26e3c6691b8b19243494313862618d26e1c5f70b5937062e7896a9b7f128c2bc4dbd8a0e06626ddc16f033136e64d685f10efa15e26dbc4e908f936d61d681a31af136ce21584b29b63158c6d04daf912606c2691cd2319f5366e05d8d9a9b5b019c0844dab87a20722221c4130ab6110c4d64da9876a1e926d3c049083d1d560b180d90312347c3aa4da5814a032a6d1c507039135366a684d49b4314842c04d9f813217e42fb841e8ceb0f3c33a86949b3b1d5c3724d9b8abe224c3a781b10a6611ba6ccc045018d365e4c58186861b194418686348f2f06a40e747558dc61d543cb4091807a032c00a80909b2b10ac2444d9393761a026c8c0430839363e05280ce9b1b148c2be4ccd82c6067c0dd47618e4a06ea045c08b0a4e17e4666446d882626b423687510ec1362e28c879e9b13051c0e347b19636159452d47498e92347c0c484e90f61361e299847c9b0b184433f46978cd21a5a52cc55f029e35442098a589b07158c6b2c5210af935562e3841e9a9f146c59b4d4d9316062269ac5610a3215f2693c6690d2511ee22c847a99ff0c6c129834499f715646b3433f86160cfa52dc51d0132135c59b85f714b52c6e2fc809894b7013420f4a59931626b23d8cd5508811eb629385f90f57) (ReplayFast.packedGroup 6 0x8fc10149998abe2662221c50f0885251e09a8e4a8d5f0e8c4a343b782d60eda25fc5591ba910a625f86ae828712fc0a14409881210a24d8c5731361023e12a808e94df05bc7024a6b815e09e2533c1791b550f2e1e58da885d700d41754a658a1a15546dc4a5382de294a52ec5251c0116060ed858094af158c6c6464f8622193a52ac1e11b15294e0e98cee8f03128c23a878115c11b9e0d481c6810307440b781990dce02024d8c4c3081a14ac3248508895f123c2574991810e17ea4abc5190ac2135a4a6c629091d24ee12d820a91ff2dd45c145458caa151244ac3b51b9d22466678bcf055e32f241fc557092a11644d88ae08f031d443c0479988161034044852908991dce2aa8d6f15c1182e41f85f58a5634da2edc25d1ae516be12e83e68ae314ac261840d0c9a15160b9850888bf05bc57b43658f3206f2070c0e108be12221b1c3650a6a0d8a2a1c5f51b8514e62ed860b0b591406280899101ae2252280c0dd01b2224227fc0490b9625aa1f4c06702210f8e1468a6a870b177c12785c90416002c10f415b84ba082a08dc15b02362a4a054c0a9031d046e0ad811a83f707f40fd837a82b70e440ad41f183e21dca1bbc30b07b5023e093808e82b715d42b983df07b2056a08dc8ff07be046c0958e4282b7056c1f1436d808e382a0adc11b07be24ec1f4817d070a0c740ad853915be2a9c1bb836d09fe03cc54a8125022a295c2808a7e8a7315d42b983df07b114060168a6689ff16bc2e185c115ce01244b543e992760f7c2b7857503d238f454a436d9c760db21f3c5c9008e082a1b6caa715aa09041b68a56870b15bc280857509e2255c0ca437787be39221b6c3df15f5046e29c836d14de0db452a83e907be2b942a285430ae615d44a6837702360e1471443778ade14042ba84f1063a07a471f81ea86db295429c83df0ade15d41b68a5314b90db652a83df0ade15d45298a5507d214e41ef8a7b06da0f9c53f436d86da0ddc53943e98a720fa42b88a71152a2a4427f83f1151d13fe1ef84ff0ae614042ba8e3d07b60c2c1a2869f1ca515c61ef856f0aea29942b88a53824207aa2b8c57107d214e41ef8a5314fd29962b883e914c929be53d83f114f129961ef8a6514a62b52532c3df14a62b3a527c26312d915c61f4853907be2994537811b1c5235d42a285430ae615d42b88385863638f41bd838515620f6a2b8c11b149e25b42b88ad694df29ec53e83eb14f129961ef8e430a72048453d83ed14f90fa629c8aa107d215bc2ba83df03d604841f38a7a86db0a8c153828d14fa2a041b68a7694c7177c10e4a5f8c660c224a6ca5f129a298c54f82a1050e2aac1b68a9c94c70a9c14c828d15b20db455a4a5f94ca297c14b829b050629ac5378a6306db18241b6827a929b253454f829d1549253614c82a315a514e61ef8a55129a294c29c4a6795c6081229cc5430a721a021bbc5450a86299c72181311c520c6c71e837b1a320dda533c56f0a0215d4278831d14cd38de0d187a494db17245364e298ade14042ba84f11c5129b612f80410415299e0f48e37032d25364a68a6d07ce299a4a6c94d15cb0fa456a8acf87e22b7a1f4c3e907ce2b3a571c05315bb2b74378494d87be390c1ef856f0a0215d427880f302620f8c72d803315c638a41f183df09fe140418c834307222532571c3e31cb60f7c2b7857515be295c120805315ca170410281e90de205f456ec6b500e90f8e1f18ae307da2b7a1f1c3e307ce2b7272dc3df09fe15bc280857509e20e440f48197063a0c645538343129939662ce8614813f0a1c04f4e5389fe13c432f4e4b84c20bf252aca9314aa2a54550c3e7152129561ef8a53872238f2527ca55149e2a7c1208a52949f091c11d8a4e94ab2b3c550823d14a9391622580929c772b7c11d8aa68237046c72148ff9c8a23fa71ac34d164d255e0f58125032d253e4a98413129d25362b98575129a38d44a38e3b12ad38d64a685730aea24fc4f989e3876a278a57dce3715292ac627f8501068e0d147258ad6955f178410e493b9c6a15cc2ba893b13960ea449b493b8ae615d41cd839d12752a662a2854315f50cd619a8a9915622b3c1148241155d2a6619a8225153e2a8411782471532394c5274ab1844a089c11d823d1562394c52a4aaf844a0cd45578e5314a5395e02f821e9cab017c10d4e5380be39462ef821e9c9f014c03c4571815e15c2726c0f500a601d2554c19b0d1d15c62b88575070a098c08d8aa885730ae47184e4b8ae615d41b883d89c93390c54a4e478c6618da4a6c575129a0ea41d1839d127925362b98575129a279c1cd8944929b15cc2ba8397074225326bacd7515a939161f683ef159d390e2b7857503d52a4e54983ed15210dde2a2854309fe15cc280857506ee0d141ed4e41843e00642d648ff95ba0fc456948fb91f61a6c47f4e3f8236065a4a3c3bb075e251a71ec5730aea0f62717c0571c5d38ee1d68a089c73178410f4e378ade15d409881ea9c6b15cc2ba83a7074a0e644a64e3380ae08626bac3ef15c512d622584b4840716dc2e88d75040538c602d82cf1c5d2b5e2b9857515ae0f6a717c5d5042d2b5e56b83d89c5b04941314e2b833e15640d84e29832e07a26f4c77b15c12b5e2a2854315ad2b862868de895af0c2c1bd497d88ce25f237fc5eb0e521bfa554c05d01d1)))) (q (q (ReplayFast.packedGroup 6 0x27ec74585791d1b12544fc4e8b83522794489877b0efa1ebc4498b2d13e20e344e28a0307661864333868e9c030ef44e24465912606840d8838d13f2280c2328e009ccb149c22945b58b6a3992744c00700060cb41838e878b16086271ec49f15c1270e1c9856512ae19fc34085cb0cda185249ec0f5031124de71e89c48ef31de44d2897b05c622a249ac9c3126e24f41cc8934926f0e5c1cf89369d0b1d0c35b80768a8b15cc2a249c38736270a6bac5c11ae93a0e2b1857c8dbb1b743614d478ac6351a13dc3cd04f606dc34946a78bf61934353412b8256045c0e34d898a3a15940b8411d82de0664040811d1b113a0600783149cff0f041e283149cfb090411a8c7a9cf732a41148c8e9cf309742fd4b1f84ea19fa4cfc9bf0a8e267a188c3110c690d561aa8b1f1bb539de01585b30876133c20b8df59bea17b20e6c5230ac60e4c7088e7502e102b605681cc9a07076c4c44a9183420e0454845dd80ca087a0b8c6810132196c2ee89ba810705c40418d029ceb171404c4ddd86fe3772739c5bf0c7910862e384209ce3119c737c437082934c6222841a8c7b133c1338d310c791aa626786a904cd0b165d58c01058a2fda736c12f01990ae615c82049cd72d2431d8b5c9cd3123c2584e67802a00340494e07987e089c60b4ddb8c660c1a6dbc5b7040928b61968a2c9b2f08a41024d6587521c9a0c5c34b031533562568d649927077c6a34c898aae128c6b3411f82de0664040811f034a071a5cdcd970e152e3e3a98767033e36da241c4ab09051a1e0ca8ddb032518ee09f84cf0c660544343863a80b3016403d4451971e114425b4b8f8a4e148c25b445d88ba123a5bbc1f703f2098a5b8c62b0d251d860cf87611c552dbe703810c945b115437c8e330b160c1a056c52b0332065402e803f0159100e1e284028387068c0b583ad03851ece029802901ea01e22bfc5b10ba610f42f545358afe14d236fc49d14591816304860506f110b6243848b085a039a307c09b0185085e02d82b5042d15fe2bf860f052e0a645cd460f8afe2e3c1518cd48aff0a94153829b171114d629a857f16de0aa466a457f853e2dc229acc8916ee0a7464945338c8a0cea13dc60f04f513a60b781d31a05036e22c849701b611fc36f8d62876f128c6e483b6890703942bf81d90a7a15042448505038d07060e081bf09d213ac299853509061ecc3474e6588761052731c0f31c52289a33cc38f0cde34442a081fb0cfe14ac32d80990a0e192c6fb8e6303ba0fe406686150b4a182433c8b6d14da0c6c0cb4e638a0e1014730cdbd04c20bdc04285fa9cbf1594688415782ae06940404dfb829e26d2328c14f0e4d137e34d8a4889031b946fd875709be12022bfc1d90afd0c4e32883128e17143c3854e1f8aba387a52cc51114b10f1e32a83c6945b1294516447d876a068c06c849d08f922562f9865688fb2254578847c9cbb147469b47a989e61ea272dc8a90d3622d2729c49d1bd3394c6f44d9d81b2367423f4e53893a361a724c5e10c552dc61508b709c87150c1344d559aaa18da720c0670f591e261a687889c7f01b471f4cff8c9a0c8404c865b0b9213dc293834519fe34e271fc34d0319361e3a9876701b207040df84e91b0d38f616f889c9a5f02346974a9d89522a72697c5291a5e065a6f6c4c31bd938ee172810c9c53287425288a8863f07f418f4e1585ca266a705c49d13f5381617282e712d937d639d878c9bcb068c6f2447d8dca1d9c3ab877b1bea11f26dfc5571b7d36de22c80d91b6d37ee37287670eae1dec6fd4de581ae37920cdc19b0385380633387f09b7b13d46de4ddd8702269226ac14f09a937561c08a7e9ba30a3c6154dcf9906369a6e6c41310c1270e1d089c29b87173c2104db989320d926d9c2311c5d36be1c18a7e9b57172c26b4da9808a05726cec7590dd206ea3d3ca0b0932283a1b4c7a706d1365602e80249b1b20840da4d75805a08126aac5910f3529fe2af80bf0369270e1d289c28ef31de453f888e9a33068c44a4d0f817206d267bc06101cd124e2498dcc99b3343c4414bcf81b211646ee81b493c70eec4f14b918b96106a5c1c66907a61a52480c9010b592b7e22b86c48a43148456f4b75892e33da57dc5190b192b9e290842b094e113221fc4a1087d2b8e20989b88adb15b45714ae58caa1a4a571c45901b2125c53e81bb09ca1b143704adf894e15f256cc4590fe12b5e1d483a114010dde1bd837706f11db63ab876c95ab098c0288268929b168420685a5081e2532569c0a500ba039a2d3ce150641168e05280e68b37166c2d386148b2f086c10e80630bc514b62cb85a288eb182413f447188e214b423a4acf89ea13dc1a24ab5888a355234cc6550d312ac63348682881310246d74aab876238da553c0d705b20432550c49514452a7e41b883b004911462288db3089d2a7621580e0952b122c247842b096d2a4e25b8486863f07dc18f4a9184da0da2547c7f91503002c00680e694ff1de4172896c94fb116406c81bb1b3a11f253dc40d0986142253ccb91099e2d3253bc4f51ba11fee6678cd9099e2fca3fcc453089a171c4b547f18976156c36247ef8ff21fec012407f8fe21fbc012407d80fa000403f4a738952365248ac39d072e24522bfc4ab0afe13cc27b84890a9e071a385c55b0e1529c60fc8e408407) (ReplayFast.packedGroup 6 0x1b043d281b51c060e541be83e105a60ff44f841619226067c03888d502c6053c28881890d9e224c0df40f9922602d44a1819f00e223540b1889d02c205944fe814f0a22062436686cf0ece224c0dd80f90239059644e84911d2a34d44ff41619226067c03888d502c6040c07e81bb0dc2224c08e89fd1d2a07544ff411d8aba053c0d840b5913a01c446a811d016a019c037806d12ee27dc24881611b0627fa0b0c9f70922382c21585f91cc902d608e8491113a02d44f88e9513fe158c0ed858282b3149c6bb40e18c92106205ac11d092201c446a80e113fa1444489814f0aba0564069889d107220d417189e5165a1d7436b86d91a3e1d7c35f8189135a295c0b081650b7e27fc25280b507e20422171c11d113a35b416ece9513fd047644e815901c227f416e89ff05c604744f880d3113a0d9c1e7cd6d13c90d9e489855d03420dfc306411d81a61604501856b0ac634444f28367023a042a1b3c07111aa1444489814f0aba114c35e42e3913a01c446a806d12ee01bc58d89f685bb27e4489807111aa227407089fd15c21df4449814f03bf02ec0d7837d016d03860ac80d3113a03844ff89c51d2a01c446a891319f61e1c36089f90176043416c899a81c3146407081df02d227c20efc9130706266a070cafb0296158428c815901a6244c44e80e1035e1b6435f81df13e224dc08684910af905a60ed879e82b30564041816883bf076c6c5408392ae2bec02685610a32020c2be41d595f6052c0dfc34113f1069603888d5084a10ac4fb8517087d065636c8751122627e42af80bb16e905a60ac856302b227f40b489f1113a05b6291807111aa244c0a7857d092205b41a7809912ee179c2fc89f700de110c4fc416d8a46244c03888d5029e05b4501819513ee01bc5cd89f8832b148c2be891300e2235425389f913f611640ca8d6b13c906562b5855d0976068436a8667126505b603888d51226192433a865713ca1d74037806d13ee17e44bb416983b6158c3cf839309ee1a042a881c682b322744ff815913fa05b444e89ff1d2a05a44f2891300e223540a785590a2a15e43bf8d1f13e207b4373815f0a0e35441a78e9112ed05b674a89fd02d22794489807111aa053c53284110ab214542bc877f1a3e0f043cb815f0312019c037806d13ee1eb44bb4169922601c446a814f0ab214542bc877d1126159c36a845313e105664ff889d1d2a05644f289f9122601c446a85590a2a15e43be8893034226541a0415982b2397c4f8415993fe227474a891300e223542ac85150af21df444983df03da05644f281a903960f3c7494159922606841bf899913f1023629285630afa388c391815901072ad404c407182da27fc0ce81a501060f7c69d819502da27fc0ea83d712860234489889d13ca0dfc5018667073a0684248817d0a3e27f42ae899b1c2a183405c80d9036a27ec36986d91126129c3b3871d0d7e1cb406689f7037a0d9c03883f3174a05a41aa41a582da351c4ff419d83be26220cac16d1ada27fa0b6c0831a763a4a046c0831a76280c046869b13fd047e2958156811b1494741408393e23a7c040c08d13e202044498083023e27940ee899b071e19e4200411f8a5607744898559033a266c1c081b3029629dc32d40838102224c4898559033a03840da808313ca043e1c0899a8107244c041889c80e30b8c03840e1823a2272041c559010627dc08f877681073a540878081122615640ce8d3b140615ac07089fd097605b44f286670d8a115c0ca894302de074c27481c701062bdc01f81a5034e2a7a0cac6671226156474a85790ef61ebc3b383b508fa377c4fd84eb08563884347416d922615642bc811f8ef61d9c0ce8d3b1406294c4a189c501ae0652087c0810a1a27f474a80e19226388c39189f9010b10440a58d9a8103244c2ac8d3b14061b843be80811286021444e8e9501c215e2042cd3b1406244c2ac877d0a5602044a186e103ba03842bc8d5d010a05b2070c91309c614346ef89fd076a397c4f240818efa20dc41d816f03a6071c0d281a701c22274295808081c3244c2ac883710761ddc4fb852915ee0664041803f00490236489855913e2067469d8a0301a6038444e89c5023e1b8435e877d0eee27dc0ca894309d2019c046897705ba3a540874195877a06fa08fce9d01c222740ce80d3032a0e54232811f1285119628689130ab234ec501856b02de074c52989e508a6052c57b44538be2244c23289ac833b244c0cf81a11286294c4f24195922606540ce819f14de250a0cac9c501c222740698d3b14060e4c20081d312860ef408fce97037d047674d891281c303840ee80d31a76280c41b883b0a56114c4a1816f01ca047c0ca8199138a27ec316811d010e395430c8cb112ee336c1178ce488a70774489855908a615e428989f71abe0212229c913033e34ec501877b0ece38040df40e1892203840b6c9f7093e27e2070c1dd01a634ec50189130a520224042819309d2020c0af850502da052c4a1876108a611340cf85f9009a06ec54f86e1138a0384449899b165627ec31684bf05461864605460d9226266c70a80b90c192f3e0cf80bb092e2f3a74fca5d13fd3a7628f89fc9d3702ec4fc4e99810e065a74bc7670ef62b8474ac4a313f13a4e34d8a029d230624037841913ed3a3e30286149d17244c2ac854f137e)) (q (ReplayFast.packedGroup 6 0x99a256c12b17ee18445958c2f0b7612b461985c907ce082c1548b59009611ac5ed8c3908a6108a256c12b17ee1844256831d0cfd12b610b8b0102562fdc5958c2f087600bc2568bda88a730e42678452895b2cac61785bb0c7a30e2175c12b17ee309414f8c2b063a04ac5fb821716022f6c17584659a5a30ba229cd2b062e309a175c02b02562fdc612829f185630e42dc8c29062e060c31d8c26842f04ac5fb8611008229b461985b105d60a846128375053e30ac229822504a2303c2e985e90f16115410b8e27175d114e61c82a106ea29b46198b2b185e0c5c18e8c2717b618cc01c86a9086a30c41c5c12907150bae0958bf714da30cc2d880410c2210a412d85cf187230bc19582a916b20c5c18e82ea8657049c73380c682570a6c1478c25054e2d640958b01028f049c066412b851e0a9c5ac829b184a16f430881ff005a04ac232848d048239b46188437028e0332145c2571a71051e0798117025e2ebc618805310be39c2095c611051e1374256812b08a6060c6144145827e297a095c61105160a6c14782a716b213742568049005a30942de81ff040a1bac37787a1091a30e437c817d0632309c31984e90992057400d813d028e05140638ddb061204ac194832b06ae30b41fa83d289d318cc31c44ad851e0a9c5ac829b184a16f4024802d095a081226ec241185112b637886b509ba12b403a44dd80a62ebc26bc0a50de912fe03d807d00a603cc6d28bae895b03cc066446588ca300a246cbfd051e30a223ec7430d6e01ea154c2a916c22d641498b6888df2fdc604829317fd1196639828f185d114e5f58bda8887170421d82451aea1bbc37987a10e5218dc2c585ec85170a2c1528dd0851730d41458c66887f132431c42eb97b6309c2678d2b05d510a6020893a87c30f845fb82a318550f86148828d17fd0f3e2f68cb900f50aa61548c350522319a154c2a9052a30aa171c0cd071630945ad8291187e19f45ad828d17f20a4461f85cd063a2f74171831718760f3c4b58d4f1a590f3e6248bdd188213741e742e398920b8c0278c41099e22c405c80bd12450f3e26785bf1a5622c405e842287170a84066837485430e2c150829518490e2e61a8287188d0dd65ad8b6905122d62043c08706e90d9e29387aa861b149c326838a85c7013c6d142dd94ce154438241bf87420d2c59341bd8aba053c1cd837f0e4d043e20385bf082a1ce439f87a10c6e163c319842906b503e6335830c810b053c4d6407180e2235448980850296053c39189fc810b021408789ff0ac603e40b089f081f3043c4ff80f91bf2280a07cc91300e2235408789ff010a06fc4a18163033e0ea40de86e1112617c452b84ad13ee27e42af870b165a03e20dfc10f13fe021409dc1d91311043e09d89f1021e27f434d8713140504ee08789fd00e223544898085106e20ec09d86d30ece1c7472f89e5037e280c33388c71286075c3918e23009a037c1ca89c51522266a0dfc07111aa0e3458c8d53128504ee4898559027606fa0ddce751b1104ee0878e5f13f9043e03888d50a2a244c2ac813b0d9e347c44985f10efe26b467d810f128638ac23489f8821f04ec3678893010a06ec4f881d7021e27940b2cd11071e0f040d481cb163e05da087c9130ab204ec3678893021d04ee03888d51226156404281650dae04ec0af8163128606ec4f881d719de06fe4f2810f8342043c0d941bb92261564596869b13ca3564501413b80e2235448981650efe33ec09d8e8d13f504ee0b2877f027627dc71e89f8827701c446a89130a2a06240338d5102ca1dfc67d8491010a06ec4a180e5137e14f42a6854f027627c41a7808b12ed04ee0eb81cb02760fd434041bb885601c446a89130efe33ec24886d70dc6067c0dd84bf01a60df424481958a7a1534340416580e2235428a89130ab202143af89ad082206544fd81bf0312019c0b289f7085612a40eac527089906fe0df816513ed06fe042807111aa058c4a180e509d6057c28a84a9091a3a2c0e781c703ae27c434d8a030d22149c4cf4195832a27c44898e1113f218444cd80bf107d0656749819502b227da0d2c3b3152106563af81658e1627e20b0c1e31a190216042889d05ba02142488a56816b157426a4085913a244c4fc8085016a01c446a816102ca27f42888e1f03420f3a0b2c08301090586291807111aa244c0a5814f0b1a27f207cc9e5133a27f2048c1db19de13dc0b4408593f2227448980bb13fe02d403888d5010a27dc25b806f174e02445a14085816a01c446a89130ab2145467d877d0be213544fe889d0a36159459b808509ad02d6489807111aa227405a894302c6067c07c816100de27dc0b289ff0ab233ec3bd877d0ece224c0dd80f5023a06c44fe814b1671059644e807111aa058403789f700ce03e405a894313f2244c0cf807111aa02ec0b289fd029e14443ca811d08221b4c5738b8f13f5059648980bb0abe067c03888d502c6255c57d84110296366c1a086e10db206540dd875113f6034c237845719e5058607c8913016a250c0cf807111aa058c44e816113fa27e42af80bb02ca255c57d84110296366c1a086e10e8e1b3c36c8195037606243a889fb01a6145c23781a513ee115c3da4165913a244c4fc80bb0abe03e405a8943033e01c446a816313fe079c67d85e50ef61df43c387671126) (q (ReplayFast.packedGroup 6 0x10f42bf878b0f1e115435a8219065a313418d8be30037060c015807a8013015401c8217052a0a24095805917f22d542468c0700122f640c1801b17ea095c34f8bab00ee301409782f680ef014c01785bb086e39c407e8e8480372f640c1829516aa0a245fc802f0b76015c11a8e6d180a10dc23e8e70801304ac02c821700aa0bac18c8c0d05122fe414a8b55008a135c5d5805300122fec31980cd008a00bc2dd80f3025e301421b8e710e7e1d0c3d086b700ee05f421f815c801300bc2dd840703e6006c09e80c7022e04bc5d58c050146014c0048e7080b3015401c82eb00b20c7463c8c5d005e2fa40c18095062e314a04ac5bb0c75016602a802f05d616ec10b829505120c7402c8b5f1692060c18b8e6b16d5016618e802f0b760f9c12e8317187a2f746248c3b030618ea02ac039042e0a54144805500b22c0c57485af161d01665368c45028e2d9a02ac12b15fa04ac10b828917f20a540a38b5480730bac10b8295051204ac02a843b086a00e418e80588073015421d842f042e0a54144812b00722f6457c8b4917ba096c0208127012a14ac34340938df21154112847f0ba60cb410a826d03e900e60958217052a00e402a843b086a0a2402ccbf901262d5201cc055087610bc10b8295051200e46248b1116d6096c020832a80730bac18b803900aa10d421d842f0b76085c14a805901262ba45b2825b026a02540be8e6a81270334093812f1619016602a84350876085c14a82890c222d6c581838b188501561758217051204ac02a8bf9063a31242298bdc80ab0154175821701960162047c12700be023c110809302e6350a065c29501960c745a4845316d5032e2f385bb0822101c0f9831d062e03340938117025e064c065844f0286028c5838c5b17c2312c01780531ce204fc004414382862fb45888183049a22ea0a1c45315f22f7c319827281972ee42298ba880b301542f382eb0822085c14a812b16aa050c5fa814d00b20b141fa82f3024e04bc2468afd180a113c126897c80b3179c20880cb043e178402c83f505e6049c11c40cb8822002c00a805f019608e60978c05089e119c4e8405998020164605823908ce0d6a11cc5bb082a17f439c876f0c39053608b80cc8287085c14a85fd051207cc09585d3029a0c0457e823908120dd4591826f0586050a180c12b042e0a545aa812717fa0a545aa803d0ba608dc2048b231b4a2eaa0a6c12b042e0a545aa8059805e0c0202ac217052a04ac02a802f029a01645aa8301828e2bf202cc14d08fe174c11285bb052a0a2412d80590601053611285bb052a0a245fc8b0304a2118c60885d300b31bfc5914055842e0a2409580550b16174c0a68bf91822094461e80591605053602a85d30b1604ac23f814d049e30541398c22829b04ac02a85d308fe162c0a6848c86b739b4602414d84e6303202cc2731891015611282eb042e0a54144812b08de01545fc84630602312473b831d17b90156237835b042e0a5402a824f16ae05345d64055825611bc1ad847f044a16ec10b82950bfa0a240f98b5517562fd408b8061091a35e402a8df50829015623b8b55175602945428a890b76101c2338703180a17ac5ec84850f161e343c7818318161dbc2c8873b0d6a01f402c861b082e01ec0868641099601543b286ba88df08942048217052a04ac591846f0f1e1ad4256847f00a601e407984bd049e03345aa44bd819a2d5a256c225042e0a240958bf918220b8c12880f31c9e2c0a237c22508dd11fe23f8aff049e2bf223fc25504b62fd2204c5bb0dfd0d6e112840906ea085c14a828902560c041ad846397f22d6c5d880411c4d102611285bb042e0a542fe828903e604ac13782c10586050c18085eb0f1a1cec20a846706b60b8c5ad812918850d6e12d8b55175600f40938da486032bf45818ae915e6053602384d6828716ec203805708de1e2c3c6878f08aa16441ad873b0d6a38cc25e8e710b6a105c03d807902ce0c0432184630a22053408686bb0d7e1d4c0a1847f0a621024276446f8b7617aa175c21705120a4c095861108de0aa461f804705d6089412d825d049e2c246328c1706ea0b0426b8bb286eb174c21d85bb0dfe07c2175c611025611bc1548047042e0a4c1448c3f07ce31941758be318d60dd4229c0391ce50bae1498289187e31ac023820b0b260f9c632831b18aa31341758375885e10ec1958b0885d718cc149827316120bac2f782371cae305a175c6330b760a863c687710c6d09ce2dd824d0c6e1ab42f742179b0a09cc61785bb042e10bc09582a117ed099e01c82668543114c18e803917b509ce10b842f02562fdc2e78b2b044a30a41398b0114da10a41288c33184a303c2d885d3053e17ac615878b062e115437c8c39184e18cc68d4273985230e40958bf7009e2cac1128217085e18441398c0f049e094c1508c2518660dd414f8c2b0bde0c743c78bdb0d6a00ac0c184be84e716e40958bf71656089410b842f00ae0bac5ed802b030601ec35886b70e521194613831718560a7c612825d04e630ca232c13f14590bae2dc812b17ee2cac1128217085e0c7418d8c2b184e0a7c1968c2504ba30cc2e986ff1b01085e0958bf708ca0bac0958bf7095a0974619824f181e174c10b8b01044a30e421d85b11cee17b45ed878d06361dc47238c2688a70c745ed8c3908a6) (ReplayFast.packedGroup 6 0x4c2d58393064605740e9816c85e7075c0f9826e82cb075c0b242eb833e342c6f042e38c9a15d40bc8a7a85070a0c14c828d19690a0e5c5828316fd0b165b7857885530e0468742a18c3e16243104293825a033213bc1150199043e1e082770526076c0e983f70542277a034c069021d0a86466889b1392243428a81a1104e20a47088e751b1227740a7874913ad0a4e14983931c4620a44138c831b110a4e149827713be226c4ee890d0726275c05b814b029e117c46642939b62275415482a104ee226c52e88cd13ae0a4c48642a99b162772150c3c113910a4e0d08517082602ec0a7879484df0e4c13742778726075c1e283c104df38442028e75013214b4178800f044335ec6b941e1962608c463d416d9c220e4c04c8e750356101205ac2f107f9021e0b78086812702d404285bf1aa900d63a68472803b00d44d7801d0126158c52b890509b205b47118099088a296a0b6c093134a26e400e8523131207640668905112e02ec6a088c90ac6264c17c82df170e0d2c69b816c8127340c00e4035926226bc04981e1134a08843e087bf0069088600e856302c10786110801d07be225c2b1819d19aa241446480db09b2296c4dc409381e6024c0be81e104de09dc14989a484ef00746c583df03c909be049817d01e60074150898883c308840498163033e05f4079801d03c21b846ef83a9134a26244e182a083c305f4079801d11260d040a589890e460a82095c55f033e15ac22c849714fa26dc6ce84e50dc21a2c36240938442007409582770922129c0f080f3075226cc6c380d90d7624141378092854307941ef8624825704ac4d4427794ae0072095c0f3019a241405d812a83c326940f087d50fa600d20f0ca5d003904ae00e88c904ee078452a812b15c62d8a13bc221003a148c13b89a50752158c04684d91372104c04c8d6b1a6e17dc1eb841b17410a4e3f687eb0069036e2ae814f075235941f680da85130f4434c412b825636440c942778d120882139c55f0176067c44c8cec84df0fbc6b1425f81b60fb404a4221803a37e44e0415b8696263201ac1cd003b00d40ad822103ba074c1ef851f137a17d400e8081120a26e44988897077605ac0cf89af09460d9200ec01d138108e622584b682b7056c4de4221872619fc01a8d3d013235f46af8e750c96398210bc4b70296112c68241f3878a38620f8cb29031106ee0b38788806b26f401a815b934a00744d1403587260f7c01a86250cfe207440f81ba801f384c18a8327001e056a0d5c5db064100d61c98405006a0ca470880990a5a07c472f87230356384c4b6825d064107c61c98e110a5a39d404c8401080a00d419481ab12da0bc412e85f9064e0c840a48e7f1c2624c4688853d002e057425b83e5001a10b4073850109362ed20d5c09911920ca4112834d14c614bc4c9403580e200d449883df078a06ac3128e18835713240d54035937a01c401a81ab9cba26e201ac3df09921894464839308020e5401a89a10346058c1b28d370a4e26a424f89ae806b0e3c1df8400803b00746bf89bd134a1a2434e87b90e7a34ec1c68931078626840d18d4500e205ac4c9855511921e1455589050dc6347c37085f1112623242aa850d0992232c08e84d5010a062468585bf006a39ba00ecd7f0c922c6400e893107a235644cd89a11afa23240b3834b028a241200ecd7f0c9235f4464801d079a26840de890482f7155c1db414d8ab2067c6e48d70828f0d2c0b381458daa2ca46a841438032008c0bd8a7a827b39f458b4135993e2f141608cb28257013420e40db833e14446fd40cb82ce38fa063c21d155e194c69340a7803e008c0d58dec8147078c63e40958aba1942049c905112e26bc4d9855f179d023e1f9899715c101de24a8cfa80b3155c2bc405585be013e30c80da80731264570401d9192266c0df8904803727344ef869b1b8e2782004c12b042e0a5400d8b550012300c04c804908162a2c54385c71c2e033c6d3801d014e17cc4dd401b8012085c14a82890072013c6208b63003639b4637401b863a0a24620829516c616bc638804718ea31642dc8be50036082c18b8593189e18cc09f80551616023c60d85d3046e024a02ac24d00b1006e14a8b63051231042d78c71044a096c1278b0b18360c5c00d404f8072085c144812b009e2cac18e8225062e015461e8c4917ba30ec2dc8633027e01dc6218095188a097c1298b031822060c015846500ae1ac4363807b02a210bc2648dc2812b04fc31985b9044a016458182511822174c049c32d0bd20c1c68e878c80ef013c59582251a5a370413b82e3085e132458180f30c72060c03e86b50f4501562e783171656089418e82950852093c02a80931cda2ba45af8b6b16922d7403b8b568127316c6288c77162a2f9c60e8077865a060c09f835480ab2cac127825d0b9e10a418b8225063a17f402a8be918f2314c5878c5d183e060c01585b908ca015c3c986b100ea01ec250861280ab2cac12785cf08520c5c112831d0b62015423f8c231826016621e85ef0c660a8202ac5b1044a174c00d8b0715f22c140498dca8037174c21e80570afe1e2c3c784550df21ad40f8821904da006c1968be1028a317a00dcc4b00362f7a01cc009042e0a2414986110552318461f8c550b9e2cac214822504ba093c5848c65182e174c02b8e6d18c6))))) (q (q (q (ReplayFast.packedGroup 6 0x29ac0e581a704f1029e0538c210562303a053c2b7055630da02ac52b03a636ea017c4f51a4d008e2b2830080270154017801301b2202a009c0eb0ac6008c00988548047344400980eb0ade0154017886910821fcc0cf8a5d0fb20d6c422855d0ac6058405387c50cc601a4421401381d61d8c0098023003e006454f80eb005e03746b6882281bb00642d08223003e015407883a107be21a42d4802301ba036418a83d317922ef41968bcc81b335b40754077877619145548de080ab036443480e902be05b43e581c10fc201dc43e87fd10c2015441241c181b203a40b6815f07be05f40f687fd02fa1f2c0098023003e0edc264814f02ba21840648c7e82db00bc42685630601057e075852302d22152074c0e9131203ae06c887881d303640ec887881b303a406c826f1ab2220206cc02f109a0364074869b02ca2152074c86502be21a440b8881092a070441440db8a26124c3a9816c81b303ac06c85770966006400f80e910d21f342bb881710ca07ac06d40d9805e21342bb84b30032007c07488690f9a16942d083c30c4e0b8c06c881685c712745eb881705c62202075c01f003209bc0d48341078203ac6af81ce868321541a0869b11010d066ac826e8383037430c83bd09020702171c49d0d1a37a41ba426f805e21320e1c14f031506e60b1819f1bd5050e2ac8d4a810309b404040db892e3762040c20f05aa3262017c15f005e219201cc1a10ab233ec05c83811add00be0e18869005e020401c80db0aae116424e86670ad21f946b3877d06ea1fc40d0880481b71f9c43e849d100e068467d877d1126050c1a08866807300e406d88808287102c0a5814f065621c206dc80507161c4c6a281a110d200bc040838b10f2036c3ef81b90fae19242b981430fa2149c0b583ad1b721f6a0dcc5a50b4209ba06dc02f01020e2c434887906ae16942d080db029e06e4137c3c90c561a5a0dcc6490ae6050c70485270ece215c3bd8d0681b700bc04081b910d2004c011815d10f20d5c01185a9062a068406d837d0645036e0d988931aee1df42938cfb0932216a01cc03901b621520b6c77b00b1036e41487cd0d1216842d2863106ae007c13f88690c320ecc00c80db01e209bc0b682e317aa2f0c1fb83f917a62f1c1ae82ab17960cf45df42e381ba205a137c5a5003e09fc2d0801904460f745ea8caf0582331a0b6c61901b616941ab801f04fe30dc5db826d01ba202206dc6190766075c06d83c518d9036e0eb826e81030e2c06d808106520d5c2058e2302d9036e40b80811a760e3401780db02d621e4171837485070a0c6438c81050e2dca1c6c3ad075e20621c5c03910a9020601785f5106600e404043559b92377a171c38b06c909be1ab826e838700bc43c41b983721ff42ae83b6837315642aa838c82bf19a432485a50b422dc206dc1a303421fa203fc6151c2100be01c8869005e01fc06d819d0f8d036e06d8d411019036e2b78571105a0d5c2b4840b0372068c06c81c30dd2388c2b187f5014e214433184bb0aba14dc22c884e80ff2974017c523007200bc42a835b00fe05a4408407f90d200bc01c885500fe036c22c801306b6008c0ae856f06ae15a400f84bb0ab626240ed81e30fd203243de81a1029e125c05d834116a61b4c2bd87450cc6029a06dc52302d21f4203fc02f007221542918169101d00be01c8869005e21544c485630816388c0d181b90ade0d5c0f180a70cc619a403f80db071a22c42af806881b711640d185690ab61fc403486e1118e1f3a03fc459034615a43ef87bb0fce1fc43708d1880d3058c2b6402f80722624017884f03c61f22017ca570922158c2058e23034606e42b7835710d215a40098023003e00643ee885d02c612ec28889b7014e1fdc37086e30cc615743ad814f0be2347c36280850eaa062422d802f00d100e601c80db0a460b8c03f8d370fad01fe17180db0ade057c40b88690816004c011801f003215c4711819d00fe20c43e1837f0aba2f3c41742e390d200e40af881701b60b8c432880506ea06741bf855d179e1f32171c3290a4615bc0d185690816050c71186490fbe1f9c6da86670dc22b643ee40db81b621e20afc0db00721f946a08878810f074404340db81b60b8c1ab815f0a560f7c261840d0d36206432485451705057e06d82e30736068c34d838b02be0d541f2415f86ca057c0b589b10c150e2e43484910932127442d87990f990d5620684c30a56151432483df06ae2e0a171c0390fc9036e34d888100721f9403bc16f136100e603b80db0aea00e40af84e302ce0e2c1f7883305c60d54293886b10b215746e684d287df01dc01c81670d3622044d38070807300e41bac40b1c4621ba01cc86900ee036c1ba832905c6149c1c586d511261df443c803910b50e2e3fe869b0716201a06dc52305c60d6c06d886f06eb20141ba807081b7148c171816700e101de03b840b1c4621bc0de880480b3125402c407790d2036c20588190cd2388c2b9881106ae1fa405386d50ac6224c409880f0efa01da06dc81707de0d6c40280db10dd0fbe34d87fd01b60eda1f2c40b1c4621c21dbc40b1c4621aa1c6c40b0026008c00f80191c461fba1c5c0130046007c00c89a700fd0dd61a5814486b7102c4ab43018cde0c021aac51d0c9a29ea195c51d09b50c062ba81a91bd905b601185a9062a) (ReplayFast.packedGroup 6 0x17441fe4005800a001c0018abb00022ab41f680250086177c12b8e5714a209044b7861912f1009630b854709f2009c24740078d1a2afc1fc8a8c800b1a3455f4003951a000c06884fb09de19740028a51048229840018001155a13042ef82570d3e29d4003830102fa060c5418017043d001e35986ed1aea2b2a002c00300022ab454683fb0262095417e4003951a000c0028125019900160018ab3047607fc2608a51004a00145628269000e10bc21d8dd31581001e016823b04021bc435a8001155a080c0038ac90c0229d2012c02d09820a6c56384ff05262b0456185c3086e081437886b5000e09dc53a400594a200b411d8001155a07e426184c704021bc435a8005000e29d403080a5004a01145418293030600da003c05301f601e2002ca51098210bc0038a83008a1084002400794a200b411d82010de21ad40c1803f000b2b0421b82931585000e559823b00022ab42608a6100660a6410086eb0de21be435a8043009229440808051085e000c3ce8ac0800700cc10086f10d6a1ae437787a10d921bac37c85c3000e060c03a8003000a030c2098150800f10dc1be8a4d09722a0c03d831915962adc3198639086210e426684130186000c003809d00ea376c0d98181065e1b72028c1010f6601f403c8a7503060014541831915962adc6ed832900a101265598a61053209644b6404389f613bc32e403f898201242108ab5085e00de561810700f9000601b8000804f0e2c54640018452009c37886b500862b0401d803f14c2026c1968ab703fa016c20a8a5100ae04cc0528001151a0714174405b807e298402d80a1024a2a32050ca8d004e000404d832d156e131419484c7062a0dac55d83570dde19840508ab307d60a5c1c340a186ba000202dc02700862b0401d8a7500b6000401f8a610de21ad452880a1018203ec546835d1565030611483c9039201d2050c2290982131c07983c900ea2a0c0be8da8813700fc530802700862b0401d86f10d6a1bac37c8455000208a410681ff01362aec05080c114a2015c71982130baa2b240628a75056a2acc1fa82f901e604bc07540c594a22b0409980c515660fd417c40c585a6098c09f80c501d904fe5288ac109f213bc561844d086e041c446413381e60464075c079086e2b0a060c0c1156603ac10a82130b16001402d830714ea2adc0fe841481d70ad453a82e3018b071454640c187ea049c72540a1958a174c6c08e3300b6294453a8415022632fa04dca8d06fa00fc53080270dde1c6c3758455000208a41f6835102fa0fbc541831f03062944092841514ea016c6c08213158a0ad455983f91c9500fe546809b03de08a400080270de21bac22a86f90dde1b240218ac1007602841be81ff098e0c9c01f84c10321028655d8a8d00ce101c15d8a4d098a12e426383f701422a0c062836b062a2b2c1948423099e030405d846902aa054c0bf8185000a08646c085d90bae13b43a5844104cd031610684fb09fa0d1455b832d1d1204fc0fa86ab06ae016c32c8a748183130421184cf08d222c40998ac281431304263803f0321026e0138043158200ec37886b50d721bbc3d0800104520834528805702be0f2403c8a83151a026c18c8acb1c8e2ada04dca51086e2b0c0af803b03fe130455d82a3149e04dc1c588b114ea104c307407b9586130406080c50136028423581eb14ea048c45840438de21ad403d8a610086130407582b314a2111c6c842b38066000411484c1098e015c0af83c900ea2a0c0be815c82bf03d40af4043800208a4021804d14a22a0c02b818307920c040afc10114ea2a341c58ab281d701ec530803304522b0c0758043009a2944541805702060f22075cac314c21bcc39486f10d6a13040758ac50ba617ac217841c81d71304224842114a210bc02b835a80f71bcc39486f10d6a08a4260804901d62b14224842114a210bc016805700f6057c0e4c17d07de2a0a075c5d30bd1009e01b80268003000401bc5c11595000600086f70dda009e6cb8027005a00dc5288a8308122a32000cabf066208a426080eb0df21bac0008d8104322b142c38d97007600b4560844914a1000611484c10002015c6cb8db714a2170c5628449158103ae55f8331045203ac10a82b315660c1454640eb86062aec55f833109f613f410683470452152c2a485470a76162c1ac8ab7060e19ec002821305660b2c1d9839907622acc53a81c907f61a5407589448393152c27e893f12d207221acc4fb09fa08341a384c5098e0e4418a430586062aec1fd8abf066208a47198a5102620be2181cabf066213ec27e820d068e08a42a58549098a131c1be8379062a2adc1ac8303060a00147434415807a130c26380a51b29102626084c7032306440ae43fd9b6e1bcc39485e887df13042638da8879308ac016818315ba365a1e2c5930b2a18a21cdc4a51455007e00c801f01cd0e3628784d0871704841aec3f905f10d6e081807881e309540784355829205721a0ca7917190cde3118dc686271844558430180523932042c511010909ee32a827a85c7044c56942678b7e099a13fc94d002509be2ab878083d7156c23641d98752278a0e5c7251331070632585df066d069e2ac835482db0e0c68741618cee0c4a0afc18300f503c602f8e3881d715d42a984fd039103a624a88ae81bb1654006827e81b3)) (q (ReplayFast.packedGroup 6 0x5d60bc83d105121c142a88673039e0d1c0728e4882e705cc4ae8b19072a097c473417382e622e40b98df9029b067c58c83df11de053446c837f07a634dc29388e3093e09e43b9414d8a1a1f943f18dc70c920f3403888cd029a125424f83910c9e23a4471867f0c46149c70e41739bf2056658c839504be25940a780c502b2256a0b4c13f0dc1054e3b3875303fe257c24989588257059c1a583a31ac102c60d0837f036900e61f9872d112600e204ec821035d00de01b8da08073266451b4035844e323a017c929005e00e404e8a5312c60f0c2bb8a37016201c404c852b1ad6384432d809102d614f46af86110a0622c405d84a3006a277451f80eb01ae121c10b876081230774048410b893e28ba058c38f02e60efc0f740a382a605da04ec02f14ba2912048c52b1c22196c04c80491cea08646de406983a607ca01cc02f146e00e40b781d3142621b4437809d021e0bcc45880bb016100e60178a37142617d410a86e1112609544dc402f925200bc01c809100d223b201ac0bb0abe11645c7803480d300e40178563078628dc03488b112c629244ee816301ae379c09586e5147e1afc2908175145d01a62b183c303c616140518069145e28fc24989dd0eb21ba40dc896280d329241468a3e805f284c01c802f03b6158c6d08a2f02d213dc51b8069116202ec4ee80b1803a0334058826d16b101a651b858103b6120c51f84590ad218b40d0855f1492199c1468493152e1db2017ca1311da00bc01c80691bf2158c51f852112c622c451b80bb149228bc46384a100de1b9435f810b01ae2772034c563014628fa017ca1311da06ec01c8563146e157c01788b1047601a4524423b892e02ec22c855f04761b4c3a6899908e60df4189423b8ece08ea017ca37007200bc524896304ce231a017c1e30b0a28dc58c802f072a28bc30b84930eb21ba471b8962851b18644ee40698cce01a44b141bb833e06844a44039925223b401c866f071e06ec0d483c10517054c1bc41bb807228dc522851512c60a2c03881bb116205ec4ee41bb878601c40cf851513ba35c40a686e3093e125438b8a2f149228fc0dd808b13010a2e13b803884f302fc00e4277877e08020a9ce11026739d4690409b952a12ca01cc929142623b45228a3701360bcc45884a30072007204dca45146e38441c98e7502a609e413b81a100e2258c0b383ad0186124424a8a49026621bc51f86670c8a149c215809b04fb14f40b8427784f2145451b8b191aee0e54293827713ba28bc4b1849f029909e651b82011a6e0e54293813392c604cc5174277928204cc4fa4271931e2a42133c6e11126007412ac1a11ba909060d18667076a026a11dc9631bca277210cc089132100261368008842b01c46da896284270684154420d87562a42101c20314910816247801284071a6c51242018726357c0f741ff82c60e946ef40b583ae02d20facd6b142507be3268d371c2202641ff83470a4e39d414541eb8cde34442a0837a819f002c00a80ce8397049420241c999820af45e041c7969a2bac0c18b86833719bc1bd4003963a33040018c9a83232bb45ce800316f10616206840f090e004a0c0cdb51bc2236a0bfc27d0415057e5ca8b8b052e2dca0aac55b071900ee01d85c30571054e008802102ba0c7a0a8c56908b206843338744827f15a456c4133893e030a078cb3f01e22e7c1438cc281e30a741428b8481db0ad464d4009801230d2058c27914d602c40e340eb8c0633d206eca7f19f20162068c1a306d236d2062c413093e2992017c02f0f3d030e0b18515034d03060d48378815b167c13840a18396378204ec1d302de02b46ab409b890e122430b80d303361a3a03ecd8d07e501ee39b816c80f301e403d8c81052a2dca03dc2a7051e2dfa03ccba3192e0a34662405b8a860262029ccfd0e1501461468291154501262c98e58808b28c42098a448087172473c403f8ab21dda01bccd503c900ce16082c9195900b65b6801c8057107406e841a804f230447e8981012a24ba012c4fb09fa0d0a003c5c71a610016551823b15b500060008a9b000a2ae40218a5100022a6c012831d1506060c27784fd032e001c55982470982009c530802b04a622f456584cf1a4a2b02015caad00ae00a40038ab30202091c0c180750d62001c5598247004a000454d831708ca2ada013c001153629440038ab3048e009427d84fd09de0f9c18e8253062e2a0c0cb8aad068a2adc015818308ca015c19686b10e32230c03a82e506a100962a4853b0d01001e0038001153613045658025004e0894127825d155a2ae456285b31a4a2b142e98a5100ae000454d8ac1087617b43c5845504320cb418d8ab6804f000454d804b09f613bc10585c90cb9009655c800714a22a0c01580011536130427e84ef0306065c0128225049e09745568ac500ae174c2d98e77158234a421783ce804b001c528818300022a6c2608b2b1582133c45e8235049a2ab41c28ac4800f000454d800589f613bc536865c80070adc6d9400195720004559800315760a5c00e400180022ab40fc84c50986001456485e101e2294400386030b5a17142e58ac51596110c56040078006152429d8682800b00140038001155a13ec27780251cae177c32f40258c2e152427d869314a209044c3400780022ab4112825504ae2944562802d0b6e) (q (ReplayFast.packedGroup 6 0x1c204ec8b307462914391815902960d2c50a837f0f62007470280b9013a0fca0adc55f146d01f60a3804f004601f20a3c07b009e051c0b6851f02b61c4c0b4415b8e26056c50b416d87be05b41018a4682db34ec458816d0ab228dc05d8a130162224c3be8c8911d905b658c83d100e20e54508816d11d606841bf834b007105b616f89da828f013c0118d59149101ee09d807b009e01f40a3869b02b3147c4774147809e01ec0a3869b00fa147426086890aea0f7c72e87b1010e0f542cb807113be32944c1414780f61a6c0a34023804605620a3c04f00f601f41db815880fb1a6c522407b8276013c03e83e5028e137c260851d0e46388c026815900f605a6391814b0a3a156469b8a19165a1b5c68f807111e614540c5414787ca291c43d8147142e147c0adca3b0abe1c8c0a58b2d11261cb436b8d1f0da61c541bf8e23009a14744788d371402062c1cb834b09c20fcc0c382311b3e26120acc66f03520e440fd81478aea15940d484c10e46388c026851d03b61a146f1836f1b56344c44a85ac80fb013c389807d146d036e4ec80db13a501f658c83d11ab2157c0388dc70c2e2c641ca86491a7629142b389dd142623b40d0837f0696059c0a38981041e34fc16d872b0e6601f438387150f060b44176833b19f60d8427384610ed1051e476855f0832042c67d877d11262cb412a88ca81bf1224009408786960d3c4ba407b810e07442fa857507be0f5403d859701be306441e882b041e206a08dca91131e0952086c5411a65024e0a7805280f701ec4f38399138d01ee1cf83971395016617382df12e1014e02981ae809f01642ae804f012604346b683df07b206743b181ef1afa026403889350302140c31f8647037a05b403d410d809e024c6b68a5713121d8c0b480708127016402780930276350452b85230ec635b40f980708127350447987631ada01c40a38a18809f016410a810d0d36085402c8093021a013c2fa896507be01c41ed8cf10dc21c7c08d8a150cce083400e411b90ea21e41c881ff1af9013e2fa81df021a0e9c2ae804f142a199c00e82710425013e295811b10f221d408f81df05be056408683911472013c5208d7d013235ac33f85030bf214f40758a9282b301c41ef898305f60d241078acd0b2e3272049c059042a04342ae88ef029e024c4b28d65070626f2049c8ef0a2221cc43b8059042a04342ae84c9012601c41e58d37142a149c26980451471024e1d3864503860d2c0ad8167028e1b343678d1f03721c543d785f10b7e14cc19c8211012504362ae810d12ce0e940ac896704be23ca086c87f1102073c08f88b505be220443f81cf023e22d41ef81e3147a007417c80bb070604320e7ca4b11e6073c03883cb14321b5469b88930a4e1df45198e3d1479073e0e1834b02ce051c68f8d2314321dfc6b5853d147a32240e78495116a28cc4df8a42842b01644f0869b13bd07fe6b5867f1cea344c2a08604821b0e440668b8880f7199c1bf81a10ec601c452b8491102a205c00e82e50172084c03d86d30db20d243d786bf125e1a3c08685f90a86185c069845d096106f60b6894a8303357c04c819d0ec601c46b68a5707be222c4508cf106fe199c370801d0e820344449814b04d602c435280b3128e29b4141416980b20f7c0de81e503fe12ac0d08667028e239c47488b902d206020f9c1f303fe0dfc00e81470cce06841d186450ad612442ae84bb05ca02e4109807b0da61b641a487af0e8a1afc32d809911821a3c22b810d0a0617e430b80d31cd107fe1d186450ad612ec46c8847109614440e1834b02b6059c36686cf1a3e06e438a87af0eca17c42df83390a66176404941f39106051c45041ef8ec601c40ce8d4112ce22d40b6c16d003905662fa80711abe14ac4b383a119e200743b3838302da1cac3a088b502b2052c74c898683c7292c440887f1432047c0d0837f116a06fc51e41bd91e6259c0de8a1883bf22cc43c8875023d076e337831083130624081811c828314242f185dc812718cc288856b0aba12ec04986370cca1e6c34786f90bfe0c240a0876a81df19142b58de102d603ba0e1c5110385073e0b3834b14b105b60cf8cf10e4a05b20acc2e102b106fe25180bb0ee506e62ae8d51131602120bccbe318c2133c6354175978a2cf4659415d98aa0fc461f402191a60d2445f401183fa004401081f702ba0c920b9c86510c6188a0acc34907e505365a08dc4828b052c0d683e90d49016669d8df9028a016445c814d11cd01660a2805907be07b432486751b8e0f7c46688d919b20be400e81b704da30920a2c059028a0f340ac81bd04be0e944e4415980b205cc0ac414582e605146ad839504be05660ac895c828b01c40df8167069605144a54173829e14441ef81ed0c9219d416e807102ce0d2c0c581450d9e2854450889303be2832071c7a7142901660b9813b02e6016407186690e0a01c446686490cea23641bf81751126007412a88e682eb1cb43be8d3f15c2230407088e3093e239a071c8ef00b3192433a80e300b205d40384059829e14442ae81670696062c0a28d230d9e347c44985f10efe19a40428a0d00b203142348a0f141606bc4df837d0a7a1a02071c14f0a22192433a8875142a21e436a86d71a3e062c038817907a20a2438285510ce2073c1a3809901c6178410f85f70a71) (ReplayFast.packedGroup 6 0x146021867f00660db401a85cd003a082c01d804b1a7a0ffc6af810f0d4a079a021c67f006600d42e6820b1656012c711802f00860bdc09b817880870124021852703aa140c32d4035844e04a4019801d006a00ec00d4047969e2e5c2678b9e800700ec177870d071206441438002807b07440e7403180622c945c4810319a100ee0ed81f5050e014201ac0471b1d00ce01a803d006600b401d8e2d0809014664d82b7198100f601d8033005a00d4094811304c500ee019802d006a089401e826304ca0ffc028810f05c6107c11c8187007500f601a8033005a00f4094405181da07840ed80a7020a0b8c131403d814a00f2019c03500660bc411340338cfe033400e80331cea034c169859b0c2a16946c481ef030e226c4eb89df00b22772019c67f006639d400e805d030e23fa01dcca9191e33ac5e8803b19d10006000805114d1040672d88b2813b065404d405d8c2a181c04d4035806a01740168101013a25ca080c05d006a25cc0ed8101111d017601a81f312e5016605e81ca806b049401681b900ba0164092802d0372070c20283ff03be041417180ed0472061c01a41258262049209ec3e116c104c609e8131042d049609281e282ef05dc340412580b204f46e383df042e0fe40f08125037a1a34525868d116a1a743db876f054211dc24e84b503f5049666e8ca70452323202ec1251c0e2ffa02cc0591b8e032202cc227005a04a40dc805d0226371c02c405d80ba04a6076801a80b3070c0dc8129006a077c02c8e5b094608420efc219193d027607681150139076e64f8cb30586335a0e5c5570a1a0b1201accd1006a32a20e1c1db193e383466941b983be06e464f41bd995a32541148ce2837704540dd40ff8b9207fc53140db8396036a020c00b0082394407f4175837a05d20ddc061038a168a07fc1c319a6332c1268b2481b706ec6428b25048a334a002c0db000a2b4207ec0ff01fa2c920ffc5df1ca201940ff40158bc2005438741419ca2193403181408383195406340f796760704111408581ee021205cc0b9003903f607e8cd08457243401089cc844f07cc00d41359112008445440ed81da04d210cc2191909073e64f81cf162d0746113823103a1089e59282351995086611482271995077e0dc81df1909085e5ff8c170452315210ac021116d084651e8a210d3628e2106c02114410816513802112550326064802112f507fe03186a6802b1784557821f002a0f343174187830e275a0fdce7b19bd04f60fd813d194507ee0fd822b1cfa322a0fdcb1304522cba0f1c1e303f633841148c9083f7078c11b822d191507d65ce8b7905862df20f9c03303df07841c5809d813a305a0f0c1ef03c232b415f8cc083df32ec67382c3194d078e6558c7b0486328a0f0c2cd058e326a019c033195a326c1648bba8067078401982c317a5078666082cf1781077e1158b24810b02145c440fd81fa2f12080c2d90039032647d88f8807b00f40644031820200c201ec03d04c5076e0ed8227046632420edcc7b047e32aa0c0c49f19d1041e13d86a281db03b45e082ab177503b615780ec8203041c0808b9881ff060459980ff15e9062e42a88810d3621e2082c10f038a06f2057c0af031503ee5108a25143a0314513403195da041401840f781f62bb407b8af481f703ec0808b4683a308bc59741cf848e328a0e4c10718c5070e0e18b35048e33820e1c24b04922cba0dec1c905620abc5e941bb83762c4c1258c90837708fc11e8b348373078411e8227162d062e0e28cf6830f226c25189de8303041c07d8bd082db045420241698bbe095c2e286090d4229c40b08a6282b70d7c6924129807a04a4722415989460e6a074c0e91159054e2e68428828f2224490806f116d01664598059144d042e085891512360e8c487410b922e247c1d7891081eb042c07a8909072e241a085c91712160eac48840f587320e7c48740e596922d8c2678b6a81c3253c4a840db866a0502068ca1d08262882058c021017202fc452409f8a6a2db46d58d20813b31a41618c2a810f2c946688437199d004e00980e504fd021659280f517890206040807080fb15740ad407b8aba0212039cb771c85013e296867e807301bc5994037881a103c10240218042020c01087630042158c01c804f006e0674458896300e201cc1bf81f480e709cc51b40378042295c2488563131200e402783df02b6079401b80f3095628dc4b1807111da28bc51f83a102d633c41a58517084e1b8437186e50ece224c68f87570e56063423d8df903ea01cc524837f0cce02c41f9809f01a10086027803900f63974010807b09be03e42ac83df079a371c69d8d770c2e397404c850b0a4e28dc00881bb021615e43bd877d112636bc043807d0bee1362043ca3701b6054c462407d90de0cda03dc02100f601f42b2851f0d3635ac0b4407d80f6137c010407b8c921c441ef802100f6258c03e838309b101f6038898119e21d9c3958d3f13b901ee51b8b19072a34ec2ac80e11aee042c28585790ef61d9c4b180c319e22342010c0211cba2912010c3df00f629142b2851f03d2259456b8d6b07ae1ec40108c5680f71c4c5224021810e008201cc04f00f601f404187631ada35046fc8a49116223b45098071069606841bf839d007222c4172801c80fb01ec027814700fa1a6c04e8a451cba)))) (q (q (ReplayFast.packedGroup 6 0x2c2b18cd5004235b43b1809907ae000c06689a50bf202c43bc82fd1715002e003800b00420df404189a51a8204ec3b180b1003600845128021003e053c0298a1c803f0084470401b8042229446e8a37143627ac037801e8017001c2b1852102763504010837d1ada1d8c04189a500fa02c41068a250ad6008425d801b114e002c22c81a10cce24cc12a401b89760084019814f0a2206bc36986d71a3e1d7c03d8411007227b40b380cb003639044bc40398042054450340338ad6008446f88d708b206843338933042500ae01089eb12a20eec04a4019804200644588a37006627ba003c92d123a001c52b84ab027606742b18cd51ada1d8c085892511ee01c449089271232199c45b81a30696145c04b86e1136a04fc0a587231251009e5c88d25005601e2003c92d123a04d401388b71a8223dc1d4808d1252350452b89251ada1d8c04c83d7019a007400380bd05ca2e2c5d082fd082617e4490402794ae00e449384a702fa0df43b18027003900e640187ff14ae1244492837d1ada1d8c48c810b00e20074333864502ce0d2c05e82e507e61cac39887150f5e1afc19d83390d1e00e4088805705fe0354036806b05021bdc7184039817a38ea019c19f014100c616b822a804f04d448e8921125a051c03882e50a2e04aa00fc167003714440a781f1035d00664a9802111e9002e44f8021110900164518021110d000e0ec86af127d000600280030032000433f8275003a0be408b81210279000e00180010016240c024867e80170064000867f000a000c00e801b1a8a002c17882750d3e0c3473a87a9096e033430a88ff0c0e121c24d401b8006000433f806100b100660018001000a19fc1278049120500160018001000a018400c400580060014000801b15aa0c34326800304d219fc01380311cea07e400f8b1901d608ac0808033005a0ab425b81851b1213fc01c815d0392021c50e40399afa07b200fc00100362b5401380030cfe0cf401c8dc70cd20f443018635003e01ca01cc00100362b54186800304d219fc013803103f20404019802d037612dc6a4815d1cc6287401c88e0806301841ff8405015e06ec0e2802d04a603dc0f340278cfe006c13480271662371a013c00100362b541868269004e19fc07580308067182468a8161006500c633f8e750002000c0fc8d21005a046408a818502ba289c50e8d89040613fc10880d10301009e00080030cfe0ffc20281bb00362b5401683bf1a29006e10380028017180c36540018006000402f800b0033394404c400b8002000c002c2590131000600080030cfe001400582fb003209fc115810100a202140548174803307e458c8041018e19a430185e10c560cf410f8e750c6a006419b400b800a000417c800b000a000407e813480170014013800b0002000c0fc867f08a2102c2e5801a804f001400082f9000a000400181f90cfe02140808dc70c061784315804f020e00b42e687cd066d002e000800303f219fc2ef85c50bf2009c30180eb0c5612dc01d80311b250016002867f0006000401e809903f2177c2e28e5114c617ec005801900ca0f1c72e852701d602743fc403d8cfe000c000809903f2095c12985f9005a182425b8031007900de07488b2804f00dc001825904ae19fc2e285df000207e42fc814d020212dc07e4005819a000633f8003004e0014000812f024e00c404c81f90bbe171472885fb00ca075400dcd8909fd00160138003000a010433f80270006180c2f0862b013217140214005800219fc054802706da000c13f805102ea006c4b980db0bbe17147288a630bf6018c32685270009010e0fc80431641005651480211259000600a80030cfe00040b480988003000c013801500ea19fc73a801d00ba000404981ff0131024e55283e3157901d61c2809880bb009c001867f00920872020c1c11a4d005600a8027008204cc33f4041800619fc0ba802d12e61734020820a802b000c33f8027002a0bd42f086030c52351455740158006009c33f8015005a173430185e1155e03e45384043895229cc293803104f9009e013800304ae0262013c0271b8e009c00181070cfe39d430180030bc2009c315808b008616a42058829112205cc1ba841310b5010e33f8e750c06000c2f080270c5607e40278622804f19fc001827f00a207e402180a902ea006c73a83ff080a36241ca810f03ba009c01740598092088a021c67f000609fc02880590b3a1824021802c80b319fc73a861480a307e430185e1078a02b42d6404383f200dc02785cd04a609442d689bb0272181c0ad83670f5212ba01ec04f00b500ee29e848909e635da001c09900062cc433f40358d3624b2019c18b0a8500c6206840f01bd000e001809880531734304817e800719fc00186090e01000e04c803314da000a013c90d119a025449c4003813200c407980270066097401a822507be007401e803b0006327c66b8b251712332c0148e2f00ae1bec37e871b0d6a01d40c18bf3063633241968352807b00d4019825d080a07742fc867f0b9a07dc059816d01da00dc48688cd1b1227744ea809313ad00c601385f90066097401a822507be19fc00e80cd096e17340fb81850062362445580031a4a021a013c0990086014433f80330b9a00d40fb803d080a0ffc0ee81d7072a009c09180ed12e5009e0c28d89004d) (q (ReplayFast.packedGroup 6 0x10c1ca8e5300aa02e43c840558922121c51a40439ad60e3c051402b80d2001e007800b007a0e3c0178055016e15dc003800b01e6079c007838f078600bc04c8e11009a06540868df701d6100469083950336394c015835511ca2a0454a403d800e002c0078043071e00bc01e80698a56026401d8d5f14da065a021c00f071e002c079802f000e15dc0f3804d007b052c05b895c801f017c007402b833e14340b180430f49003e003802b000a02642fa80631afa003c6fb83dd0c8e0ffc7098034805700bc286803d033e002c03487490055010e02180c2805715dc003800b01e6079c0178005013238440268401032a03ac1ca83dd1ca634dc01584f30a4e0d54540848f0dbe030c4724069800e052c02a800f8bea0f7400740558296002c07980070aee079c026c099007634f412e82f6807b017c026800b01e6001c2bb83dd000a10040f38d7d001e191c7098099000a018c1ff8df70069003e29580050132196c01e83ff1bee191c007404d801600bc003804d029e001405b800712b901362fa88b88087053c37086e31126347c0c440258efe347c3be88930ef61d9c0cf814f02c6333449e811c801701541e1802f0a1a12ec0038559001602646b58d5f1356222c0cf8071116a22b407783bb05d62bc40a5814f1bfa00ec53686a48017024402a802f0786010c012819f00e2002c47989e1029e35c46858a3c801705ac1e180050a1a12ec1dd80ef034e109424880991c2206540758487001638940a78e350bf20bac4bf404380aa00bc04880070786001445c814f013238440ca893101d618444ae80c5017e256c41f8dd712c1009618583bf0e120cfc3268043004a01340a0865e80cb38f4680815480ab015402fc0051be5015602a88a1005e017c04888d880bf001c4a58a19029e017c03882eb1419017e00281951c2202642bb8d37040213cc29380eb072a030c248848701c501562bb805e8047013c0074007800e3564009c05500260084514400780ca01540098021141234ec0034013800e147c0098023094601a4079800702de01542bb8021144a2b843c3800501321b0400080b70bf21de40a2406980aa004c011802101762894002806880471a2402a802280271a2402a80211cb6214c003852b0026055a034c0d11b0a09ba032c0550aee00146ee800080c707f40fb803880c336b40c9405580c2001c52981d30a56015469e865b1c22191c0a9805680c301a4003405f803a01261c980088017002c47340238aee084200fc4c90aee03ea00dc66b0cda015c2a182091a2d001e00f801b0aee008402f80231ab2080c04c85f9000e053c07d401f803e006c17a805f079600844d280050aee356411589f1019219fc16a820f069a012410e8c9c803f006c00f405f803600844d2805f0702281a02fc0050aee000202ec20f0772328200dc5770035016612980fe80af00142d34053800a0882028c005016901360028d088087001454c4041800a0d7a01ec005064500ee0028326807300141904035800a06aa019c00506ed00ae0028cfe804f0e3c0f5401b800a009c000801b005500c6018800080570014708802b1cea00741c0884d114221246c4802f029e02dc506403187020072015c005078206a4337828a804f001400080991c2200741c088d9078206a4302870080370594179400b892a23a2004c381000100161c9800500060812002c005001234ec00c4009800a00842b3839107260df40058027001203d400e88b712322434038826d0a2a0d2c0b386491b8e1c4c1f9861712521cac39787350976023c383871d1a3e0b441b1818d0666083c36188fd086610644904009804e19a4002802107220e4c001802b03d2007413d8ae51232201448680091cea180c00d402b934e009e00c8004801700840188904800b00141c9891c800b0e4c1c88a07000a15641c989a506fa068405881b511261df45108135191206fc003851f144900161c98391140e002c1c989a506fa0684002851f12aa288451280bf04aa14343b986d301ba124424f8767144628746da842b0a52022422680710ff20134368400580160e4c4d2837d004e2c641ca80050da61d9c0038b7b12a9001612a800511b9009e00380050da61d9c4aa88c71451006e33480f91cba0044480809880170e4c1c88a070342006c0058d3b0a3e0e4c001837d0202080c0df8a208017006c1c9800a80370e4c1c88a070056009c28a8559072626941c8800306fa0014449877d1ace00cc0f68e290a4e10bc6bb801a806706844d28a2101ba127c5148a23143a19a46e3808b0e0a08ac0db897b05ea2abc040402b804e0e4c4d2837d005608aa002c1a10ab20954002402b8cce06842ac83b3034a046c39086db000b06cc4ca8004804f0e4c003401b872626941c88a09139e287c136801b07aa27cc06c8dee8037149c69b4019804200d2005c85510a6047a003c21511c1001651b81a10285000e6fc8393000e00845148a571312001409685631926006c005800700420df46b6876301060f5c00189a5004e006405f8ba101c2067c53f86d30ece37843d288ce8033008446e802b146d0016003800b003600cc010837d1ada1d8c041809907ae000c00c80cd134a1e740588ba101c2104c0cf8005014227a2019c98903ca00844528951011a01f40108d6d0ec628144f589a504261c946f0401b800e) (ReplayFast.packedGroup 5 0x34bc12e801b13bd008e4b28a391256157c102801d017e0e4c066809111de008c021814b029e29141958b391b9d008e0108a4b077a277a010c20507260f0c50a80311255006e16c83bd1715005e50a8205003a0124495400d9656001400e80210b9a0db41058053001a012c195801b07fe00bc00b837108e9006e00280210b9a014c013801d16560db4105804b001a11d4195802f00360fe404c82010045009e59580210b9a082c025832b06da001400e866f005e009c00d83f902ed009e0148021800a19fa00dc17901ca0a446178bdb099e30e200bc0f1002e1fec023828717e2133c65e4017802e00b41a040198cde01a2008c0210071003e010801a801700846c44007800e00dc24b849d1471001e52080e9094628d2000c021000a15dc04c8e1100c617146c480070016013c000400b9c2202642e280051abe043400e86150c121814005800f0a5602440668b6d07f20bdc1308198801f0084005803b1c2202642e286150c12009c1878005021a18140318d89003a36a45b683f900a9002e0108e110132171430a8609004e00146f980631b12001c6af8a6d06361a940108801000a19fc73a8d89125201ac49586110132065408688b70a22006400e800b00e20004027866f00da243407588f7124a18540bd86090c0a22240cd800f063629b40ad8011006a34f40598293022a20fc2458926809f0084002804f100201ac495800b003a19fc73a8d891252184404c805700de016c2fc825d0c1224845c889250826127c71e8a6500ca1df40a5874f002e11c2037c05700a63a04105406d87823a3a00cc801000a01ac4958019123901ae010867f1cea158c291817080d30f040604021804216942cc807e80432014010885480c3199c322816b03462b7c120405990a60084400404d85fa027a005c5f5001500d62bb8001003a0cac003802f006a22da005c2771a8a00742bb80050002018472e8df1040234dc7088099005e0e5427784f109e6149c0ca877501d623dc45b81630016003c6948a6d00b22b3c18d80111a7a00d409684871c4a0d940d18918806b03c400b81c7005b0a145a584cf1701005e14e829117de133c65b401194da0fe42d780e5052230a45ed81831601003e002801d001e00ec6d4802d07f20f846ff400b8aee384404c80eb1cea00140ca8011003a079c4448405009a00d470780171b320c6c07383e10136002c5b240619cba001a02ac3e11bfe04f2021c19f0a7e2dea01ec14b035a018201cca5d00220732015c1591462128451c400f8076052401c400b89462492003c02f0016003c1c7802b029602dc003803d033e0f0c28680991c2235f40ca80eb0a06))) (q (ReplayFast.packedGroup 4 0x4c03880ab0ece1dec01f8a1d0a4e005c512899d0082388c2b2800f003a2cac066804c802f14346df8a20802739742fa8d37144a23842858527004a00fc50e4011800e2474009800c800f005434d8006801b0024003c00700070164001806a8013001c4e18010800f277c102800d072a24ac0108a4b147200740038071077e2854333811a800f081400489651256067c0068a390abe007405f802114960ca46f083dd0dc21b9444986bf036a06c44ce8a45029e23bc04888b3019a0b6406b8aa7007a0424248802b000e0fe4033852908562a3c5a24009801a24ac1028393003a0f040048a14801b00845258205003a006c00680cd019e075c028898313be0b5400b840300e2086c02e40178036081400680cd03ae005c08b8d4c801b006c102801d147224ac05f839300462e541c08a150cde294c00c8d6911de009c0068b73054a04cc5d1400d801a0c6c12d8b9316a2060c5774027972a2e2c0af829f1c362e8a011c017040a006c0108a4b06e601c41dc89de80370084525820512ca006c1da83bb004e285200dc01b0296081400e892b147202fc0118393172a0e0450a8965033e157c0108a4b03621b4c3b38de1004f09dc038401b840a00744958a39017e008c4b2802114962d443918a45029e23bc04888b3007600346928ba1008a) (q (ReplayFast.packedGroup 2 0x340058a250976143400280710bea34dc4708527029e007a002c55912aa0014086867f02d60eec07781a7001e281c3378a21093e2a8450e8a9d031e00ca007c491084a067c05586e10ad6199c030807708f2288a005c0050cfe14742b28dab0015000e0028007123a00444aa819f002a01640798003040a) (ReplayFast.packedGroup 0 0x17c00180010011000e0038011123a005402c80031152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20841 : (runProg 6 (evenMask 217) (s20841,get4 s20841 0) p20841).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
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
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h86 h87 h90 h92 h102 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u122 := (R u126 (R u124 (R u90 Z2985 90) 124) 126)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20841 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z904 u26 26),Z5701,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z7299 u16 16),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,(R u49 Z2694 49)⟩,⟨⟨Z172,(R (R Z4720 u56 56) u120 120),Z172,Z172⟩,⟨(R Z1094 u87 87),Z6156,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2021,Z7415,Z2021,Z2021⟩,(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨⟨Z365,(R (R (R Z5088 u78 78) u86 86) u87 87),Z365,Z365⟩,⟨Z1270,(R Z6766 u16 16),Z1270,Z1270⟩,(R u107 Z2237 107),Z3517⟩,⟨⟨Z573,(R (R Z5404 u56 56) u120 120),Z573,Z573⟩,⟨Z1527,Z6964,Z1527,Z1527⟩,(R Z2484 u128 128),Z3761⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4366 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R (R (R Z5764 u56 56) u102 102) u120 120),Z986,Z986⟩,⟨Z1781,(R Z7317 u16 16),Z1781,Z1781⟩,(R Z2812 u56 56)⟩,⟨⟨(R u1 Z201 1),(R (R Z4855 u56 56) u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1111,(R Z6312 u92 92),Z1111,Z1111⟩,⟨Z2062,Z7504,Z2062,Z2062⟩,Z3318⟩,⟨⟨Z387,(R (R (R Z5161 u56 56) u78 78) u120 120),Z387,Z387⟩,⟨(R (R (R u90 Z1355 90) u92 92) u122 122),Z6812,(R (R (R u90 Z1355 90) u92 92) u122 122),(R (R (R u90 Z1355 90) u92 92) u122 122)⟩,(R u107 Z2273 107),Z3595⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5460 u56 56) u86 86) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1578,Z7009,Z1578,Z1578⟩,(R u113 Z2513 113),Z3847⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4516,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1003,(R (R Z5843 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1862,(R Z7336 u16 16),Z1862,Z1862⟩,(R u43 Z3011 43)⟩,⟨⟨Z268,(R (R Z4948 u56 56) u120 120),Z268,Z268⟩,⟨Z1160,Z6422,Z1160,Z1160⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7602,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3399⟩,⟨⟨(R u1 Z423 1),Z5252,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1408 u92 92),Z6871,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2317 109),Z3639⟩,⟨⟨(R Z749 u16 16),(R (R (R Z5505 u56 56) u86 86) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1601,Z7098,Z1601,Z1601⟩,(R u49 Z2531 49),(R Z3992 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4632 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,Z6050,Z1034,Z1034⟩,⟨Z1947,(R Z7363 u16 16),Z1947,Z1947⟩,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z330,(R (R Z5017 u56 56) u120 120),Z330,Z330⟩,⟨Z1212,(R Z6552 u92 92),Z1212,Z1212⟩,⟨(R u43 Z2213 43),(R Z7736 u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3462⟩,⟨⟨(R u43 Z516 43),(R (R Z5294 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1484,(R Z6923 u16 16),Z1484,Z1484⟩,(R u109 Z2356 109),Z3712⟩,⟨⟨Z822,(R (R (R Z5583 u56 56) u87 87) u120 120),Z822,Z822⟩,⟨Z1626,(R (R Z7178 u16 16) u92 92),Z1626,Z1626⟩,(R u113 Z2614 113),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4196 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z924 90),Z5716,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7303 u16 16),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2714 113)⟩,⟨⟨Z185,(R (R (R Z4764 u56 56) u78 78) u120 120),Z185,Z185⟩,⟨Z1099,(R Z6235 u16 16),Z1099,Z1099⟩,⟨Z2044,Z7430,Z2044,Z2044⟩,Z3211⟩,⟨⟨(R Z374 u16 16),(R (R Z5104 u78 78) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1279 u26 26),(R Z6770 u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u107 Z2241 107),Z3545⟩,⟨⟨(R Z587 u16 16),(R (R Z5419 u86 86) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1542 u26 26) u62 62),Z6973,(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,(R u49 Z2495 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4408 u56 56) u87 87) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z991,(R (R Z5785 u56 56) u120 120),Z991,Z991⟩,⟨Z1807,(R (R Z7322 u16 16) u92 92),Z1807,Z1807⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4864 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1115,Z6332,Z1115,Z1115⟩,⟨Z2082,Z7533,Z2082,Z2082⟩,Z3324⟩,⟨⟨Z392,(R (R (R Z5179 u56 56) u78 78) u120 120),Z392,Z392⟩,⟨Z1360,Z6823,Z1360,Z1360⟩,(R u107 Z2277 107),Z3613⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1582,(R Z7037 u16 16),Z1582,Z1582⟩,(R u113 Z2518 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4538 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1007,(R (R Z5859 u56 56) u120 120),Z1007,Z1007⟩,⟨Z1879,(R (R Z7341 u16 16) u122 122),Z1879,Z1879⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z4962 u56 56) u86 86) u120 120),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1164,Z6438,Z1164,Z1164⟩,⟨Z2155,Z7634,Z2155,Z2155⟩,Z3417⟩,⟨⟨(R u65 Z440 65),Z5262,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1418,(R Z6901 u16 16),Z1418,Z1418⟩,(R u109 Z2323 109),Z3654⟩,⟨⟨Z773,(R (R (R Z5538 u56 56) u87 87) u120 120),Z773,Z773⟩,⟨Z1608,Z7120,Z1608,Z1608⟩,(R u113 Z2552 113),(R Z4020 u102 102)⟩⟩,⟨⟨⟨Z146,(R (R Z4660 u56 56) u120 120),Z146,Z146⟩,⟨(R Z1041 u92 92),Z6066,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1956,(R Z7367 u16 16),Z1956,Z1956⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z348,(R (R Z5038 u56 56) u120 120),Z348,Z348⟩,⟨Z1222,(R Z6715 u16 16),Z1222,Z1222⟩,⟨(R u43 Z2223 43),Z7776,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3467⟩,⟨⟨(R u43 Z525 43),(R (R Z5319 u86 86) u102 102),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1490,(R Z6928 u16 16),Z1490,Z1490⟩,(R u45 (R u43 Z2393 43) 45),Z3721⟩,⟨⟨(R Z826 u78 78),Z5663,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u64 Z1634 64),(R Z7183 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R (R Z2650 u56 56) u60 60),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4232,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,Z5738,Z954,Z954⟩,⟨Z1731,(R Z7308 u16 16),Z1731,Z1731⟩,Z2734⟩,⟨⟨Z189,(R (R Z4799 u86 86) u87 87),Z189,Z189⟩,⟨Z1103,(R (R Z6256 u16 16) u92 92),Z1103,Z1103⟩,⟨Z2049,Z7456,Z2049,Z2049⟩,Z3255⟩,⟨⟨(R Z379 u16 16),(R Z5128 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1287 90),(R (R Z6777 u16 16) u122 122),(R u90 Z1287 90),(R u90 Z1287 90)⟩,(R u43 Z2246 43),Z3555⟩,⟨⟨Z602,(R (R Z5424 u86 86) u87 87),Z602,Z602⟩,⟨(R u126 (R u90 Z1552 90) 126),(R Z6980 u122 122),(R u126 (R u90 Z1552 90) 126),(R u126 (R u90 Z1552 90) 126)⟩,(R u49 Z2505 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4492,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z995,(R (R Z5807 u56 56) u120 120),Z995,Z995⟩,⟨Z1841,(R Z7326 u16 16),Z1841,Z1841⟩,(R Z2839 u87 87)⟩,⟨⟨(R u65 Z237 65),(R (R Z4890 u56 56) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1152,(R Z6364 u92 92),Z1152,Z1152⟩,⟨(R (R Z2098 u102 102) u120 120),Z7554,(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,Z3351⟩,⟨⟨Z396,(R (R (R Z5218 u56 56) u86 86) u120 120),Z396,Z396⟩,⟨Z1365,(R Z6842 u92 92),Z1365,Z1365⟩,(R u45 Z2305 45),Z3617⟩,⟨⟨(R Z693 u16 16),(R (R Z5487 u86 86) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1586,(R Z7056 u16 16),Z1586,Z1586⟩,(R u49 Z2523 49),Z3881⟩⟩,⟨⟨⟨Z88,Z4568,Z88,Z88⟩,⟨Z1018,Z5978,Z1018,Z1018⟩,⟨Z1887,(R Z7347 u16 16),Z1887,Z1887⟩,(R u107 Z3041 107)⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z4996,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨Z1170,Z6458,Z1170,Z1170⟩,⟨Z2176,Z7654,Z2176,Z2176⟩,Z3434⟩,⟨⟨(R Z483 u26 26),(R Z5269 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1434 u26 26),Z6909,(R Z1434 u26 26),(R Z1434 u26 26)⟩,(R u109 Z2327 109),Z3675⟩,⟨⟨Z808,(R (R Z5551 u87 87) u102 102),Z808,Z808⟩,⟨Z1617,Z7139,Z1617,Z1617⟩,(R u49 Z2576 49),Z4056⟩⟩,⟨⟨⟨Z160,Z4692,Z160,Z160⟩,⟨Z1063,(R Z6108 u16 16),Z1063,Z1063⟩,⟨Z1966,(R Z7378 u16 16),Z1966,Z1966⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z352 u87 87),Z5050,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1244,Z6725,Z1244,Z1244⟩,(R u107 Z2227 107),Z3495⟩,⟨⟨(R u107 Z547 107),(R Z5335 u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1503,Z6937,Z1503,Z1503⟩,(R u109 (R u107 Z2419 107) 109),Z3737⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5668 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 Z1643 64),Z7218,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R (R Z2654 u56 56) u60 60),(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4252,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,(R (R Z5749 u56 56) u120 120),Z960,Z960⟩,⟨Z1756,(R Z7312 u16 16),Z1756,Z1756⟩,Z2807⟩,⟨⟨Z194,(R Z4812 u86 86),Z194,Z194⟩,⟨Z1107,Z6296,Z1107,Z1107⟩,⟨Z2054,Z7489,Z2054,Z2054⟩,(R Z3262 u128 128)⟩,⟨⟨Z383,(R (R (R Z5144 u56 56) u78 78) u120 120),Z383,Z383⟩,⟨(R u90 Z1339 90),Z6800,(R u90 Z1339 90),(R u90 Z1339 90)⟩,(R u107 Z2269 107),Z3581⟩,⟨⟨(R Z616 u92 92),(R Z5449 u86 86),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1574,Z7003,Z1574,Z1574⟩,(R u113 Z2509 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4499 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,(R (R (R Z5828 u56 56) u102 102) u120 120),Z999,Z999⟩,⟨Z1852,(R (R Z7330 u16 16) u122 122),Z1852,Z1852⟩,(R (R Z2970 u26 26) u60 60)⟩,⟨⟨Z261,(R (R Z4933 u56 56) u120 120),Z261,Z261⟩,⟨Z1156,(R Z6410 u92 92),Z1156,Z1156⟩,⟨Z2102,(R Z7576 u122 122),Z2102,Z2102⟩,Z3378⟩,⟨⟨Z402,(R (R (R Z5231 u56 56) u87 87) u120 120),Z402,Z402⟩,⟨Z1383,Z6860,Z1383,Z1383⟩,(R u109 Z2313 109),Z3632⟩,⟨⟨Z724,(R (R (R Z5495 u56 56) u86 86) u120 120),Z724,Z724⟩,⟨Z1590,(R (R Z7066 u16 16) u122 122),Z1590,Z1590⟩,(R u49 Z2527 49),Z3889⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4604,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,Z6006,Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R (R Z7355 u16 16) u92 92),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z309,(R (R Z5008 u56 56) u120 120),Z309,Z309⟩,⟨Z1204,Z6480,Z1204,Z1204⟩,⟨(R Z2204 u122 122),(R Z7658 u122 122),(R Z2204 u122 122),(R Z2204 u122 122)⟩,Z3455⟩,⟨⟨Z500,Z5279,Z500,Z500⟩,⟨Z1467,(R Z6919 u16 16),Z1467,Z1467⟩,(R u45 Z2333 45),Z3688⟩,⟨⟨Z812,(R Z5566 u87 87),Z812,Z812⟩,⟨(R Z1622 u87 87),(R Z7173 u16 16),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2591 49),Z4080⟩⟩,⟨⟨⟨Z164,(R (R Z4696 u56 56) u120 120),Z164,Z164⟩,⟨(R (R Z1089 u86 86) u87 87),Z6124,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2002,(R (R Z7390 u16 16) u122 122),Z2002,Z2002⟩,(R u109 Z3151 109)⟩,⟨⟨Z357,(R Z5078 u78 78),Z357,Z357⟩,⟨(R (R (R Z1251 u86 86) u87 87) u120 120),(R Z6748 u16 16),(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R (R Z1251 u86 86) u87 87) u120 120)⟩,(R u107 Z2232 107),Z3501⟩,⟨⟨(R u107 Z557 107),Z5375,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1516,Z6950,Z1516,Z1516⟩,(R Z2457 u16 16),Z3756⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5683 u56 56) u102 102) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,(R Z7295 u16 16),Z1659,Z1659⟩,(R u124 Z2674 124),(R Z4166 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4175 u56 56) u78 78) u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z905 u26 26),(R (R Z5704 u56 56) u120 120),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z7300 u16 16),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u113 Z2708 113)⟩,⟨⟨Z176,(R (R Z4747 u56 56) u120 120),Z176,Z176⟩,⟨Z1096,Z6182,Z1096,Z1096⟩,⟨Z2022,Z7417,Z2022,Z2022⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨Z366,(R (R (R Z5094 u78 78) u86 86) u102 102),Z366,Z366⟩,⟨(R Z1275 u26 26),(R Z6767 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u107 Z2238 107),Z3519⟩,⟨⟨Z579,(R (R Z5408 u56 56) u120 120),Z579,Z579⟩,⟨Z1533,Z6965,Z1533,Z1533⟩,(R Z2485 u128 128),Z3762⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4380 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z988 u87 87),(R (R Z5770 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1782 u102 102),(R (R Z7318 u16 16) u122 122),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2827⟩,⟨⟨(R u1 Z206 1),Z4859,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1112,Z6314,Z1112,Z1112⟩,⟨Z2064,(R Z7522 u92 92),Z2064,Z2064⟩,Z3319⟩,⟨⟨Z388,(R (R Z5166 u78 78) u102 102),Z388,Z388⟩,⟨(R (R (R u90 Z1356 90) u92 92) u122 122),Z6815,(R (R (R u90 Z1356 90) u92 92) u122 122),(R (R (R u90 Z1356 90) u92 92) u122 122)⟩,(R u124 (R u107 Z2274 107) 124),Z3598⟩,⟨⟨(R u45 Z634 45),(R Z5463 u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1579,Z7012,Z1579,Z1579⟩,(R u113 Z2515 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4524 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1004,(R (R Z5849 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1863,(R Z7337 u16 16),Z1863,Z1863⟩,(R u43 Z3015 43)⟩,⟨⟨Z270,(R Z4954 u86 86),Z270,Z270⟩,⟨Z1161,Z6426,Z1161,Z1161⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7603 u122 122),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3401⟩,⟨⟨Z429,(R (R Z5254 u56 56) u120 120),Z429,Z429⟩,⟨(R Z1409 u92 92),(R Z6872 u122 122),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2320 109),Z3641⟩,⟨⟨Z750,(R Z5521 u87 87),Z750,Z750⟩,⟨Z1602,Z7104,Z1602,Z1602⟩,(R u49 Z2532 49),Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4634 u56 56) u102 102) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1036 u92 92),Z6052,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1949,(R Z7364 u16 16),Z1949,Z1949⟩,Z3105⟩,⟨⟨Z331,(R (R Z5025 u56 56) u120 120),Z331,Z331⟩,⟨Z1213,Z6572,Z1213,Z1213⟩,⟨(R u43 Z2214 43),(R Z7738 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3463⟩,⟨⟨(R u43 Z519 43),(R (R Z5299 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1487,(R Z6925 u16 16),Z1487,Z1487⟩,(R u126 (R u109 Z2358 109) 126),Z3715⟩,⟨⟨Z823,Z5653,Z823,Z823⟩,⟨(R u64 Z1629 64),(R Z7179 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u113 Z2616 113),(R (R Z4106 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4212,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z932 u86 86),(R (R Z5721 u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7304 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2718 113)⟩,⟨⟨Z186,(R (R Z4780 u56 56) u120 120),Z186,Z186⟩,⟨Z1100,(R Z6236 u16 16),Z1100,Z1100⟩,⟨Z2046,(R Z7444 u92 92),Z2046,Z2046⟩,(R u64 Z3213 64)⟩,⟨⟨(R Z375 u16 16),(R (R Z5105 u78 78) u87 87),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1281 90),(R Z6772 u16 16),(R u90 Z1281 90),(R u90 Z1281 90)⟩,Z2242,Z3546⟩,⟨⟨(R Z588 u16 16),(R (R Z5420 u86 86) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),Z6974,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,(R u49 Z2496 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4418 u87 87),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z992,(R (R (R Z5792 u56 56) u102 102) u120 120),Z992,Z992⟩,⟨(R u107 Z1815 107),(R Z7323 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z4872 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1149,Z6336,Z1149,Z1149⟩,⟨Z2084,Z7534,Z2084,Z2084⟩,Z3325⟩,⟨⟨Z393,(R (R (R Z5183 u56 56) u78 78) u120 120),Z393,Z393⟩,⟨Z1361,Z6826,Z1361,Z1361⟩,(R u124 (R u107 Z2278 107) 124),Z3614⟩,⟨⟨(R Z665 u78 78),(R Z5480 u86 86),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1583,(R Z7053 u16 16),Z1583,Z1583⟩,(R u113 Z2520 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4539 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1008,(R (R Z5865 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1882,(R (R Z7343 u16 16) u92 92),Z1882,Z1882⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4965 u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1165,(R Z6442 u122 122),Z1165,Z1165⟩,⟨Z2170,(R Z7643 u92 92),Z2170,Z2170⟩,Z3418⟩,⟨⟨Z459,(R (R Z5264 u56 56) u120 120),Z459,Z459⟩,⟨Z1419,Z6904,Z1419,Z1419⟩,(R u109 Z2324 109),Z3656⟩,⟨⟨Z774,(R Z5541 u87 87),Z774,Z774⟩,⟨Z1610,Z7125,Z1610,Z1610⟩,(R u113 Z2554 113),Z4032⟩⟩,⟨⟨⟨Z152,Z4676,Z152,Z152⟩,⟨Z1042,Z6068,Z1042,Z1042⟩,⟨Z1962,(R (R Z7368 u16 16) u122 122),Z1962,Z1962⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z349 u87 87),Z5042,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1223 u56 56),Z6719,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2224 43),Z7784,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3488⟩,⟨⟨(R u43 Z531 43),(R Z5321 u86 86),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1493,(R (R Z6930 u16 16) u122 122),Z1493,Z1493⟩,(R u45 (R u43 Z2394 43) 45),Z3724⟩,⟨⟨(R Z827 u78 78),(R Z5664 u102 102),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1636,(R Z7184 u16 16),Z1636,Z1636⟩,(R Z2651 u56 56),(R (R Z4130 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4236,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,(R (R Z5739 u56 56) u120 120),Z957,Z957⟩,⟨Z1742,(R Z7309 u16 16),Z1742,Z1742⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z190,(R Z4803 u86 86),Z190,Z190⟩,⟨Z1104,(R Z6260 u16 16),Z1104,Z1104⟩,⟨Z2050,Z7457,Z2050,Z2050⟩,(R Z3258 u128 128)⟩,⟨⟨Z380,(R (R (R Z5134 u56 56) u78 78) u120 120),Z380,Z380⟩,⟨Z1293,Z6784,Z1293,Z1293⟩,(R u43 Z2247 43),Z3557⟩,⟨⟨(R Z612 u92 92),(R (R (R (R Z5427 u56 56) u86 86) u87 87) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u126 (R u90 Z1558 90) 126),(R Z6993 u92 92),(R u126 (R u90 Z1558 90) 126),(R u126 (R u90 Z1558 90) 126)⟩,(R u113 Z2506 113),Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4496,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z996,(R (R Z5813 u56 56) u120 120),Z996,Z996⟩,⟨Z1844,(R Z7327 u16 16),Z1844,Z1844⟩,(R u49 Z2902 49)⟩,⟨⟨Z247,(R (R Z4894 u56 56) u120 120),Z247,Z247⟩,⟨Z1153,Z6402,Z1153,Z1153⟩,⟨(R (R Z2099 u102 102) u120 120),Z7569,(R (R Z2099 u102 102) u120 120),(R (R Z2099 u102 102) u120 120)⟩,Z3352⟩,⟨⟨Z397,(R Z5221 u86 86),Z397,Z397⟩,⟨Z1375,Z6850,Z1375,Z1375⟩,(R u45 Z2310 45),Z3618⟩,⟨⟨(R Z694 u16 16),(R (R (R Z5490 u56 56) u86 86) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1587,(R Z7059 u16 16),Z1587,Z1587⟩,(R u49 Z2524 49),Z3884⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4574 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1019,Z5984,Z1019,Z1019⟩,⟨Z1888,(R Z7348 u16 16),Z1888,Z1888⟩,(R u107 Z3042 107)⟩,⟨⟨Z300,Z4997,Z300,Z300⟩,⟨Z1201,Z6460,Z1201,Z1201⟩,⟨Z2177,Z7655,Z2177,Z2177⟩,Z3451⟩,⟨⟨(R Z484 u26 26),Z5271,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1435 u26 26) u60 60),Z6911,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,(R u109 Z2328 109),Z3680⟩,⟨⟨Z809,(R Z5553 u87 87),Z809,Z809⟩,⟨(R Z1619 u87 87),Z7142,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2579 49),(R Z4062 u86 86)⟩⟩,⟨⟨⟨Z161,(R (R Z4693 u56 56) u120 120),Z161,Z161⟩,⟨Z1064,Z6112,Z1064,Z1064⟩,⟨Z1967,(R Z7379 u16 16),Z1967,Z1967⟩,(R u109 Z3145 109)⟩,⟨⟨Z353,(R (R Z5053 u56 56) u120 120),Z353,Z353⟩,⟨(R (R Z1248 u86 86) u87 87),(R Z6732 u16 16),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,(R u107 Z2228 107),Z3496⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5336 u56 56) u87 87) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1513,Z6938,Z1513,Z1513⟩,(R u109 (R u107 Z2420 107) 109),Z3738⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5671,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1646 u16 16),Z7229,(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u124 Z2662 124),(R Z4148 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4310,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z983 u87 87),(R Z5753 u102 102),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R Z1778 u102 102),(R Z7313 u16 16),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R Z2808 u56 56)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4822 u56 56) u87 87) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1108,Z6298,Z1108,Z1108⟩,⟨Z2056,Z7492,Z2056,Z2056⟩,(R u64 Z3274 64)⟩,⟨⟨Z384,(R Z5147 u78 78),Z384,Z384⟩,⟨(R u90 Z1341 90),Z6806,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u107 Z2270 107),Z3585⟩,⟨⟨(R Z617 u92 92),(R (R (R Z5450 u56 56) u86 86) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1575,Z7005,Z1575,Z1575⟩,(R u113 Z2510 113),Z3842⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4500 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,(R Z5831 u102 102),Z1000,Z1000⟩,⟨Z1853,(R Z7332 u16 16),Z1853,Z1853⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z262,Z4943,Z262,Z262⟩,⟨Z1157,Z6414,Z1157,Z1157⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7597,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3392⟩,⟨⟨Z404,(R Z5234 u87 87),Z404,Z404⟩,⟨Z1385,Z6863,Z1385,Z1385⟩,(R u109 Z2314 109),Z3633⟩,⟨⟨(R Z746 u16 16),(R Z5498 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1591,Z7086,Z1591,Z1591⟩,(R u49 Z2528 49),Z3976⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4608 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1027,Z6008,Z1027,Z1027⟩,⟨(R u45 Z1905 45),(R (R Z7356 u16 16) u92 92),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z310,Z5011,Z310,Z310⟩,⟨Z1206,(R Z6534 u92 92),Z1206,Z1206⟩,⟨(R Z2205 u122 122),Z7675,(R Z2205 u122 122),(R Z2205 u122 122)⟩,Z3456⟩,⟨⟨(R u90 Z501 90),(R (R Z5281 u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1468,(R Z6920 u16 16),Z1468,Z1468⟩,(R u45 Z2334 45),Z3707⟩,⟨⟨Z813,(R Z5572 u87 87),Z813,Z813⟩,⟨(R Z1623 u87 87),(R Z7175 u16 16),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2602 113),Z4088⟩⟩,⟨⟨⟨Z165,Z4706,Z165,Z165⟩,⟨(R (R Z1090 u86 86) u87 87),(R Z6132 u92 92),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2017,Z7402,Z2017,Z2017⟩,(R u126 Z3193 126)⟩,⟨⟨Z359,(R Z5083 u78 78),Z359,Z359⟩,⟨(R (R Z1252 u87 87) u120 120),Z6758,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,(R u107 Z2233 107),Z3503⟩,⟨⟨Z559,(R (R Z5378 u56 56) u120 120),Z559,Z559⟩,⟨Z1517,Z6959,Z1517,Z1517⟩,Z2476,Z3758⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5689 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1665,(R Z7296 u16 16),Z1665,Z1665⟩,(R Z2677 u120 120),(R Z4168 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z907 u26 26),(R Z5709 u102 102),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z7301 u16 16),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,(R u113 Z2712 113)⟩,⟨⟨Z178,(R Z4757 u78 78),Z178,Z178⟩,⟨Z1097,(R Z6233 u16 16),Z1097,Z1097⟩,⟨Z2032,Z7425,Z2032,Z2032⟩,(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨Z369,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z369,Z369⟩,⟨(R Z1276 u26 26),(R Z6768 u16 16),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u107 Z2239 107),Z3521⟩,⟨⟨Z581,Z5411,Z581,Z581⟩,⟨(R Z1540 u26 26),(R Z6969 u122 122),(R Z1540 u26 26),(R Z1540 u26 26)⟩,(R Z2486 u128 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4404 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,(R (R Z5775 u56 56) u120 120),Z989,Z989⟩,⟨Z1784,(R Z7320 u16 16),Z1784,Z1784⟩,Z2830⟩,⟨⟨(R u65 Z221 65),(R Z4860 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1113,Z6316,Z1113,Z1113⟩,⟨Z2067,(R Z7523 u92 92),Z2067,Z2067⟩,Z3320⟩,⟨⟨Z390,(R (R (R (R Z5168 u56 56) u78 78) u102 102) u120 120),Z390,Z390⟩,⟨(R (R (R u90 Z1357 90) u92 92) u122 122),Z6820,(R (R (R u90 Z1357 90) u92 92) u122 122),(R (R (R u90 Z1357 90) u92 92) u122 122)⟩,(R u107 Z2275 107),Z3601⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5469 u56 56) u86 86) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1580,(R Z7014 u122 122),Z1580,Z1580⟩,(R u113 Z2516 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4532,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1005,(R (R Z5853 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1875,(R Z7338 u16 16),Z1875,Z1875⟩,(R u43 Z3018 43)⟩,⟨⟨Z273,(R Z4960 u86 86),Z273,Z273⟩,⟨Z1162,Z6430,Z1162,Z1162⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7608,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3403⟩,⟨⟨(R u65 Z434 65),Z5257,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1410 u92 92),Z6889,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2321 109),Z3649⟩,⟨⟨Z758,(R (R (R Z5528 u56 56) u87 87) u120 120),Z758,Z758⟩,⟨Z1604,Z7109,Z1604,Z1604⟩,(R u113 Z2549 113),Z4008⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4636 u56 56) u102 102) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1037 u92 92),Z6056,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1950,(R Z7365 u16 16),Z1950,Z1950⟩,(R u45 Z3119 45)⟩,⟨⟨Z335,(R Z5029 u102 102),Z335,Z335⟩,⟨Z1215,(R Z6624 u122 122),Z1215,Z1215⟩,⟨(R u43 Z2216 43),(R Z7756 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3464⟩,⟨⟨(R u43 Z521 43),(R (R Z5303 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1488,(R Z6926 u16 16),Z1488,Z1488⟩,(R u126 (R u109 Z2361 109) 126),Z3716⟩,⟨⟨(R Z824 u78 78),(R (R Z5659 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1630,(R Z7181 u16 16),Z1630,Z1630⟩,(R u113 Z2617 113),(R (R Z4108 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4216,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R (R (R Z5728 u56 56) u102 102) u120 120),Z936,Z936⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7305 u16 16) u122 122),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2720 113)⟩,⟨⟨Z187,Z4790,Z187,Z187⟩,⟨Z1101,(R Z6242 u16 16),Z1101,Z1101⟩,⟨Z2047,Z7453,Z2047,Z2047⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z377 u16 16),(R (R (R (R Z5111 u56 56) u78 78) u87 87) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1284 90),(R Z6773 u16 16),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u43 Z2243 43),Z3547⟩,⟨⟨(R Z590 u16 16),(R (R Z5421 u86 86) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1546 90),Z6975,(R u90 Z1546 90),(R u90 Z1546 90)⟩,(R u49 Z2499 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4476,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,(R (R Z5798 u56 56) u120 120),Z993,Z993⟩,⟨(R u107 Z1828 107),(R Z7324 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4879 u56 56) u102 102) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1150,Z6350,Z1150,Z1150⟩,⟨Z2093,Z7536,Z2093,Z2093⟩,Z3326⟩,⟨⟨Z394,(R (R (R Z5189 u56 56) u78 78) u120 120),Z394,Z394⟩,⟨Z1362,Z6833,Z1362,Z1362⟩,(R u45 Z2299 45),Z3615⟩,⟨⟨Z688,(R (R Z5483 u86 86) u102 102),Z688,Z688⟩,⟨Z1584,(R Z7054 u16 16),Z1584,Z1584⟩,(R u113 Z2521 113),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4540 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,Z5903,Z1009,Z1009⟩,⟨Z1885,(R Z7344 u16 16),Z1885,Z1885⟩,(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z4975 u56 56) u87 87) u120 120),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1166,(R Z6454 u92 92),Z1166,Z1166⟩,⟨Z2172,(R Z7644 u92 92),Z2172,Z2172⟩,Z3432⟩,⟨⟨Z463,Z5267,Z463,Z463⟩,⟨Z1421,Z6905,Z1421,Z1421⟩,(R u109 Z2325 109),Z3671⟩,⟨⟨Z775,(R (R (R Z5547 u56 56) u87 87) u120 120),Z775,Z775⟩,⟨Z1611,(R Z7129 u92 92),Z1611,Z1611⟩,(R u113 Z2555 113),(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨Z158,(R (R Z4678 u56 56) u120 120),Z158,Z158⟩,⟨Z1044,Z6072,Z1044,Z1044⟩,⟨Z1964,(R Z7374 u16 16),Z1964,Z1964⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z350 u87 87),(R (R Z5043 u56 56) u120 120),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1224 u56 56),Z6722,(R Z1224 u56 56),(R Z1224 u56 56)⟩,(R u43 Z2225 43),Z3489⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1494,Z6933,Z1494,Z1494⟩,(R u45 (R u43 Z2395 43) 45),Z3733⟩,⟨⟨(R Z829 u78 78),Z5665,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u64 Z1638 64),(R (R Z7186 u16 16) u122 122),(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R Z2652 u60 60),(R (R Z4132 u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4238 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z958,(R (R Z5743 u56 56) u120 120),Z958,Z958⟩,⟨Z1754,(R (R Z7310 u16 16) u92 92),Z1754,Z1754⟩,(R (R (R Z2783 u86 86) u102 102) u120 120)⟩,⟨⟨Z192,(R Z4806 u86 86),Z192,Z192⟩,⟨Z1105,(R Z6264 u16 16),Z1105,Z1105⟩,⟨Z2051,Z7458,Z2051,Z2051⟩,(R Z3260 u128 128)⟩,⟨⟨Z381,(R Z5137 u78 78),Z381,Z381⟩,⟨Z1306,Z6787,Z1306,Z1306⟩,(R u43 Z2249 43),Z3572⟩,⟨⟨(R Z614 u92 92),(R Z5445 u86 86),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1572,Z7001,Z1572,Z1572⟩,(R u113 Z2507 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4497 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z997,(R (R (R Z5819 u56 56) u102 102) u120 120),Z997,Z997⟩,⟨Z1849,(R Z7328 u16 16),Z1849,Z1849⟩,(R Z2942 u122 122)⟩,⟨⟨Z249,(R (R Z4900 u56 56) u120 120),Z249,Z249⟩,⟨Z1154,Z6404,Z1154,Z1154⟩,⟨(R Z2100 u120 120),Z7570,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3357⟩,⟨⟨Z398,(R Z5223 u87 87),Z398,Z398⟩,⟨Z1381,Z6851,Z1381,Z1381⟩,(R u45 Z2311 45),Z3619⟩,⟨⟨(R Z695 u16 16),(R Z5493 u86 86),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1588,(R Z7062 u16 16),Z1588,Z1588⟩,(R u49 Z2525 49),Z3885⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4576 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1021,(R Z5992 u92 92),Z1021,Z1021⟩,⟨Z1889,(R (R Z7353 u16 16) u92 92),Z1889,Z1889⟩,(R u107 Z3044 107)⟩,⟨⟨Z304,(R (R Z4998 u56 56) u120 120),Z304,Z304⟩,⟨Z1202,Z6464,Z1202,Z1202⟩,⟨Z2178,Z7656,Z2178,Z2178⟩,Z3452⟩,⟨⟨(R Z485 u26 26),(R (R Z5273 u56 56) u120 120),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1437 u26 26) u60 60),(R Z6917 u16 16),(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,(R u45 Z2330 45),Z3683⟩,⟨⟨Z810,(R (R (R Z5555 u56 56) u87 87) u120 120),Z810,Z810⟩,⟨(R Z1620 u87 87),Z7149,(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u49 Z2588 49),(R Z4064 u86 86)⟩⟩,⟨⟨⟨Z162,(R (R Z4694 u56 56) u120 120),Z162,Z162⟩,⟨Z1065,Z6118,Z1065,Z1065⟩,⟨Z1969,(R (R Z7381 u16 16) u122 122),Z1969,Z1969⟩,(R u109 Z3147 109)⟩,⟨⟨Z354,(R Z5067 u78 78),Z354,Z354⟩,⟨(R (R (R Z1249 u86 86) u87 87) u120 120),Z6739,(R (R (R Z1249 u86 86) u87 87) u120 120),(R (R (R Z1249 u86 86) u87 87) u120 120)⟩,(R u107 Z2229 107),Z3498⟩,⟨⟨(R u107 Z551 107),Z5358,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1514,Z6940,Z1514,Z1514⟩,(R u109 (R u107 Z2421 107) 109),Z3739⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5674,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1653,(R Z7293 u16 16),Z1653,Z1653⟩,(R u124 Z2663 124),(R Z4152 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4354 u56 56) u86 86) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z984 u87 87),(R (R Z5757 u56 56) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1779 u102 102),(R Z7314 u16 16),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R Z2809 u56 56)⟩,⟨⟨(R u1 Z199 1),(R (R Z4845 u56 56) u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1109,Z6300,Z1109,Z1109⟩,⟨Z2058,(R Z7502 u92 92),Z2058,Z2058⟩,(R u64 (R (R (R Z3286 u56 56) u60 60) u62 62) 64)⟩,⟨⟨Z385,(R (R (R Z5153 u56 56) u78 78) u120 120),Z385,Z385⟩,⟨(R u90 Z1350 90),Z6809,(R u90 Z1350 90),(R u90 Z1350 90)⟩,(R u124 (R u107 Z2271 107) 124),Z3589⟩,⟨⟨Z618,(R Z5453 u86 86),Z618,Z618⟩,⟨Z1576,Z7006,Z1576,Z1576⟩,(R u113 Z2511 113),Z3843⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4510,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1001,(R (R (R Z5834 u56 56) u102 102) u120 120),Z1001,Z1001⟩,⟨Z1856,(R (R Z7333 u16 16) u92 92),Z1856,Z1856⟩,(R (R (R Z2972 u26 26) u60 60) u62 62)⟩,⟨⟨Z263,Z4946,Z263,Z263⟩,⟨Z1158,Z6416,Z1158,Z1158⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7598,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3393⟩,⟨⟨Z406,Z5247,Z406,Z406⟩,⟨Z1397,Z6869,Z1397,Z1397⟩,(R u109 Z2315 109),Z3635⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5499 u56 56) u86 86) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1592,Z7087,Z1592,Z1592⟩,(R u49 Z2529 49),Z3984⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4626 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1028,Z6032,Z1028,Z1028⟩,⟨(R u109 Z1930 109),(R (R Z7357 u16 16) u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u124 (R (R Z3102 u92 92) u122 122) 124)⟩,⟨⟨Z320,(R Z5013 u102 102),Z320,Z320⟩,⟨Z1207,(R Z6536 u92 92),Z1207,Z1207⟩,⟨(R Z2206 u122 122),(R Z7733 u92 92),(R Z2206 u122 122),(R Z2206 u122 122)⟩,Z3458⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5288 u56 56) u102 102) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1471,(R Z6921 u16 16),Z1471,Z1471⟩,(R u45 Z2336 45),Z3708⟩,⟨⟨Z820,(R (R (R Z5573 u56 56) u87 87) u120 120),Z820,Z820⟩,⟨(R Z1624 u87 87),(R Z7176 u16 16),(R Z1624 u87 87),(R Z1624 u87 87)⟩,(R u113 Z2603 113),(R Z4092 u102 102)⟩⟩,⟨⟨⟨Z166,Z4708,Z166,Z166⟩,⟨(R (R Z1091 u86 86) u87 87),Z6136,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2018,Z7411,Z2018,Z2018⟩,(R u126 Z3204 126)⟩,⟨⟨Z360,(R (R (R Z5084 u56 56) u78 78) u120 120),Z360,Z360⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z6764 u16 16),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,(R u107 Z2234 107),Z3505⟩,⟨⟨Z565,(R Z5382 u102 102),Z565,Z565⟩,⟨Z1519,Z6962,Z1519,Z1519⟩,(R Z2482 u128 128),Z3759⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5694 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1672 u92 92),(R (R Z7297 u16 16) u92 92),(R Z1672 u92 92),(R Z1672 u92 92)⟩,(R u49 Z2688 49),(R Z4172 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4188 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z923 90),(R (R Z5713 u56 56) u120 120),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7302 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2713 113)⟩,⟨⟨Z184,(R Z4759 u78 78),Z184,Z184⟩,⟨Z1098,(R Z6234 u16 16),Z1098,Z1098⟩,⟨Z2043,Z7426,Z2043,Z2043⟩,(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨⟨Z372,(R (R Z5103 u78 78) u87 87),Z372,Z372⟩,⟨(R Z1278 u26 26),(R (R Z6769 u16 16) u92 92),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2240 107),Z3536⟩,⟨⟨(R Z586 u16 16),(R (R Z5414 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z6972 u92 92),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,(R u49 Z2490 49),Z3764⟩⟩,⟨⟨⟨Z35,(R (R (R Z4406 u56 56) u87 87) u120 120),Z35,Z35⟩,⟨Z990,(R (R Z5779 u56 56) u120 120),Z990,Z990⟩,⟨(R u43 Z1789 43),(R Z7321 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2834 u120 120)⟩,⟨⟨(R u65 Z225 65),Z4861,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,Z6320,Z1114,Z1114⟩,⟨Z2080,Z7531,Z2080,Z2080⟩,Z3322⟩,⟨⟨Z391,(R (R (R Z5174 u56 56) u78 78) u120 120),Z391,Z391⟩,⟨(R (R (R u90 Z1359 90) u92 92) u122 122),Z6821,(R (R (R u90 Z1359 90) u92 92) u122 122),(R (R (R u90 Z1359 90) u92 92) u122 122)⟩,(R u124 (R u107 Z2276 107) 124),Z3602⟩,⟨⟨(R u109 Z659 109),(R Z5476 u86 86),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1581,(R Z7025 u122 122),Z1581,Z1581⟩,(R u113 Z2517 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4537 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1006,Z5856,Z1006,Z1006⟩,⟨Z1876,(R Z7339 u16 16),Z1876,Z1876⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4961 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1163,Z6434,Z1163,Z1163⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7609,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3412⟩,⟨⟨(R u65 Z437 65),Z5258,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1411 u92 92),Z6892,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2322 109),Z3653⟩,⟨⟨Z772,(R Z5531 u87 87),Z772,Z772⟩,⟨Z1605,Z7115,Z1605,Z1605⟩,(R u113 Z2551 113),Z4012⟩⟩,⟨⟨⟨Z141,(R Z4648 u102 102),Z141,Z141⟩,⟨(R Z1040 u92 92),(R Z6064 u92 92),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1955,(R Z7366 u16 16),Z1955,Z1955⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z347 u87 87),(R (R (R Z5032 u56 56) u102 102) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1218,(R Z6648 u122 122),Z1218,Z1218⟩,⟨(R u43 Z2217 43),Z7773,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3465⟩,⟨⟨(R u43 Z522 43),(R (R Z5309 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1489,(R Z6927 u16 16),Z1489,Z1489⟩,(R u45 (R u43 Z2383 43) 45),Z3719⟩,⟨⟨(R Z825 u78 78),Z5662,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u64 Z1632 64),(R Z7182 u16 16),(R u64 Z1632 64),(R u64 Z1632 64)⟩,Z2628,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4224 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R (R Z5734 u56 56) u120 120),Z941,Z941⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7307 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2725 113)⟩,⟨⟨Z188,(R (R Z4795 u56 56) u120 120),Z188,Z188⟩,⟨Z1102,(R Z6248 u16 16),Z1102,Z1102⟩,⟨Z2048,Z7455,Z2048,Z2048⟩,Z3237⟩,⟨⟨(R Z378 u16 16),(R Z5127 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1286 90),(R Z6774 u16 16),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u43 Z2244 43),Z3553⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5423 u86 86) u87 87) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u126 Z1549 126),Z6978,(R u126 Z1549 126),(R u126 Z1549 126)⟩,(R u49 Z2503 49),Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4484 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z994,(R (R Z5803 u56 56) u120 120),Z994,Z994⟩,⟨Z1837,(R Z7325 u16 16),Z1837,Z1837⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z4885 u56 56) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1151,Z6356,Z1151,Z1151⟩,⟨(R (R Z2096 u102 102) u120 120),Z7543,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,Z3327⟩,⟨⟨Z395,(R (R Z5204 u56 56) u120 120),Z395,Z395⟩,⟨Z1364,(R Z6839 u92 92),Z1364,Z1364⟩,(R u45 Z2301 45),Z3616⟩,⟨⟨(R Z692 u16 16),(R (R (R (R Z5484 u56 56) u86 86) u102 102) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1585,(R Z7055 u16 16),Z1585,Z1585⟩,Z2522,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4560 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z5972,Z1016,Z1016⟩,⟨Z1886,(R Z7346 u16 16),Z1886,Z1886⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z4992,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1167,(R Z6456 u92 92),Z1167,Z1167⟩,⟨Z2175,Z7653,Z2175,Z2175⟩,Z3433⟩,⟨⟨Z472,Z5268,Z472,Z472⟩,⟨Z1430,Z6908,Z1430,Z1430⟩,(R u109 Z2326 109),Z3672⟩,⟨⟨Z776,(R Z5550 u87 87),Z776,Z776⟩,⟨Z1614,Z7138,Z1614,Z1614⟩,(R u113 Z2558 113),Z4048⟩⟩,⟨⟨⟨Z159,(R (R Z4680 u56 56) u120 120),Z159,Z159⟩,⟨Z1045,Z6088,Z1045,Z1045⟩,⟨Z1965,(R Z7377 u16 16),Z1965,Z1965⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z351 u87 87),(R (R Z5047 u56 56) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1226 u56 56),Z6723,(R Z1226 u56 56),(R Z1226 u56 56)⟩,(R u107 Z2226 107),Z3493⟩,⟨⟨(R u107 Z545 107),(R Z5330 u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1497,Z6934,Z1497,Z1497⟩,(R u109 (R u107 Z2409 107) 109),Z3735⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5666,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1640 64),Z7215,(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R (R Z2653 u56 56) u60 60),(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4240 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z959,Z5746,Z959,Z959⟩,⟨Z1755,(R Z7311 u16 16),Z1755,Z1755⟩,Z2787⟩,⟨⟨Z193,(R (R (R Z4809 u56 56) u86 86) u120 120),Z193,Z193⟩,⟨Z1106,(R Z6281 u16 16),Z1106,Z1106⟩,⟨Z2053,Z7464,Z2053,Z2053⟩,(R Z3261 u128 128)⟩,⟨⟨Z382,(R Z5138 u78 78),Z382,Z382⟩,⟨(R u90 Z1338 90),Z6797,(R u90 Z1338 90),(R u90 Z1338 90)⟩,(R u43 Z2251 43),Z3575⟩,⟨⟨(R Z615 u92 92),(R (R Z5446 u86 86) u102 102),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1573,Z7002,Z1573,Z1573⟩,(R u113 Z2508 113),Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4498 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,(R (R (R Z5824 u56 56) u102 102) u120 120),Z998,Z998⟩,⟨Z1850,(R Z7329 u16 16),Z1850,Z1850⟩,(R (R (R Z2968 u26 26) u60 60) u62 62)⟩,⟨⟨Z258,(R (R (R Z4917 u56 56) u78 78) u120 120),Z258,Z258⟩,⟨Z1155,Z6406,Z1155,Z1155⟩,⟨(R (R Z2101 u102 102) u120 120),Z7571,(R (R Z2101 u102 102) u120 120),(R (R Z2101 u102 102) u120 120)⟩,Z3359⟩,⟨⟨Z399,(R Z5224 u87 87),Z399,Z399⟩,⟨Z1382,Z6857,Z1382,Z1382⟩,(R u45 Z2312 45),Z3620⟩,⟨⟨(R Z697 u16 16),(R Z5494 u86 86),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1589,(R Z7065 u16 16),Z1589,Z1589⟩,(R u49 Z2526 49),Z3887⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4600,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1022,Z6000,Z1022,Z1022⟩,⟨Z1890,(R (R Z7354 u16 16) u92 92),Z1890,Z1890⟩,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z308,Z5002,Z308,Z308⟩,⟨Z1203,Z6476,Z1203,Z1203⟩,⟨(R Z2202 u122 122),Z7657,(R Z2202 u122 122),(R Z2202 u122 122)⟩,Z3454⟩,⟨⟨(R u90 Z488 90),Z5276,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1466,(R Z6918 u16 16),Z1466,Z1466⟩,(R u45 Z2331 45),Z3684⟩,⟨⟨Z811,(R (R (R (R Z5562 u56 56) u87 87) u102 102) u120 120),Z811,Z811⟩,⟨Z1621,Z7160,Z1621,Z1621⟩,(R u49 Z2590 49),Z4076⟩⟩,⟨⟨⟨Z163,(R (R Z4695 u56 56) u120 120),Z163,Z163⟩,⟨Z1067,Z6120,Z1067,Z1067⟩,⟨Z1996,(R (R Z7386 u16 16) u122 122),Z1996,Z1996⟩,(R u109 Z3150 109)⟩,⟨⟨Z356,(R (R (R Z5069 u56 56) u78 78) u120 120),Z356,Z356⟩,⟨(R (R (R Z1250 u86 86) u87 87) u120 120),Z6742,(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120)⟩,(R u107 Z2230 107),Z3500⟩,⟨⟨(R u107 Z556 107),(R (R Z5359 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1515,Z6942,Z1515,Z1515⟩,Z2435,Z3741⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5676 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1654,(R Z7294 u16 16),Z1654,Z1654⟩,(R u124 Z2669 124),(R (R Z4160 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4356 u56 56) u86 86) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z985 u87 87),Z5760,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1780 u102 102),(R Z7315 u16 16),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R Z2811 u56 56)⟩,⟨⟨(R u1 Z200 1),Z4849,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1110,Z6304,Z1110,Z1110⟩,⟨Z2060,Z7503,Z2060,Z2060⟩,Z3317⟩,⟨⟨Z386,(R Z5156 u78 78),Z386,Z386⟩,⟨(R (R u90 Z1354 90) u92 92),Z6810,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,(R u107 Z2272 107),Z3591⟩,⟨⟨(R u45 Z622 45),(R Z5459 u86 86),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1577,(R Z7007 u122 122),Z1577,Z1577⟩,(R u113 Z2512 113),Z3845⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4512,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1002,(R (R Z5839 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1859,(R Z7334 u16 16),Z1859,Z1859⟩,Z2999⟩,⟨⟨Z267,Z4947,Z267,Z267⟩,⟨Z1159,Z6418,Z1159,Z1159⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7599,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3395⟩,⟨⟨(R u1 Z414 1),Z5248,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1407 u92 92),Z6870,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2316 109),Z3637⟩,⟨⟨(R Z748 u16 16),(R Z5502 u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1599,Z7092,Z1599,Z1599⟩,(R u49 Z2530 49),(R Z3990 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4628 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,Z6044,Z1031,Z1031⟩,⟨(R u109 Z1931 109),(R (R (R Z7360 u16 16) u92 92) u122 122),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩,⟨⟨Z328,Z5014,Z328,Z328⟩,⟨Z1209,(R Z6540 u92 92),Z1209,Z1209⟩,⟨(R u43 Z2212 43),(R Z7735 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3460⟩,⟨⟨Z512,Z5292,Z512,Z512⟩,⟨Z1477,(R (R Z6922 u16 16) u92 92),Z1477,Z1477⟩,(R u45 Z2338 45),Z3710⟩,⟨⟨Z821,(R (R (R Z5577 u56 56) u87 87) u120 120),Z821,Z821⟩,⟨Z1625,(R Z7177 u16 16),Z1625,Z1625⟩,(R u113 Z2605 113),Z4100⟩⟩,⟨⟨⟨Z167,(R (R Z4718 u56 56) u120 120),Z167,Z167⟩,⟨(R Z1093 u86 86),Z6140,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2020,Z7414,Z2020,Z2020⟩,(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨⟨Z363,(R Z5087 u78 78),Z363,Z363⟩,⟨Z1266,(R Z6765 u16 16),Z1266,Z1266⟩,(R u107 Z2236 107),Z3506⟩,⟨⟨Z568,(R (R (R Z5393 u56 56) u102 102) u120 120),Z568,Z568⟩,⟨Z1522,Z6963,Z1522,Z1522⟩,Z2483,Z3760⟩,⟨⟨Z883,(R (R Z5698 u56 56) u120 120),Z883,Z883⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z7298 u16 16),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,(R u49 Z2693 49),(R (R (R Z4173 u56 56) u78 78) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20841 ok20841)
