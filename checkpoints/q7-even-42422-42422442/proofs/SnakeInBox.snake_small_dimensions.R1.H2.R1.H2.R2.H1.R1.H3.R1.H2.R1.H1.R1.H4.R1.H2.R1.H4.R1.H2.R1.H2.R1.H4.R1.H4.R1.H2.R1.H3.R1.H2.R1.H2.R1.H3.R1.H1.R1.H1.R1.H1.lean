import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s32966 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457297) (lf 7010609518202224869418) (lf 155653)) (node (lf 10551960982613777399830) (lf 918813493921480720) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 69823350956063) (lf 9371765736944066543656) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 1004410481660166204) (lf 15101272217) (lf 15101272217))) (node (node (lf 110512261177481) (lf 3227973) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104984289417) (lf 1143997876691959832) (lf 128104984289417) (lf 128104984289417)) (node (lf 117111478853765) (lf 983084) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 846764700271607820) (lf 1892581) (lf 1892581))) (node (node (lf 7600770206283894702214) (lf 3424633) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015105872015) (lf 11677319196) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827885064449117683724) (lf 1144030862041055284) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846266603) (lf 103364025614356) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108257235091) (lf 1008913531397734458) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292327) (lf 954849988058644510) (lf 12819292327) (lf 12819292327)) (node (lf 1008921229322191048) (lf 112163608428616) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147497) (lf 93469628776486) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 7158066364012550996100) (lf 3490077) (lf 8560145031993947045938) (lf 7158066364012550996100)) (node (lf 106113677910169) (lf 8265006115321614434320) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691372703) (lf 123156577386536) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810635) (lf 792721504474628104) (lf 1810635) (lf 1810635))) (node (node (lf 11476770955) (lf 3457359) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350187) (lf 7822320290746845429784) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503777927) (lf 9371765740242601426990) (lf 15503777927) (lf 15503777927)) (node (lf 7852597349) (lf 6936741460621285212172) (lf 7852597349) (lf 7852597349))) (node (node (lf 10035389073414974177288) (lf 1144021517400522768) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416622097) (lf 918834384642424860) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886822541) (lf 900819989085880374) (lf 130305886822541) (lf 130305886822541)) (node (lf 61030076637231) (lf 9002866873271107174420) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10268893331) (lf 1144026468625399884) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 6863008537417445982238) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632852) (lf 123159127523406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846266557) (lf 97868346441776) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 2617368583) (lf 2617368583)) (node (lf 352291) (lf 83566373601304) (lf 352291) (lf 352291)) (node (lf 9371810785588751483038) (lf 8053489708) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6510321693) (lf 7010528434717234380808) (lf 6510321693) (lf 6510321693))) (node (node (lf 42334217805837) (lf 3473755) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994343) (lf 1143997876692516888) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912455614661) (lf 116559910174766) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927719) (lf 846764700405825550) (lf 7449927719) (lf 7449927719))) (node (node (lf 97317584773261) (lf 107213658423336) (lf 97317584773261) (lf 97317584773261)) (node (lf 105564995911824) (lf 1008911876090232860) (lf 105564995911824) (lf 105564995911824)) (node (lf 131405666967755) (lf 105565599039546) (lf 131405666967755) (lf 131405666967755)) (node (lf 1076488969238724782) (lf 846768000148668454) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10805780631) (lf 17046683715) (lf 10805780631) (lf 10805780631)) (node (lf 105015911276715) (lf 7600923336363444011038) (lf 105015911276715) (lf 105015911276715)) (node (lf 581655) (lf 14161117196) (lf 581655) (lf 581655)) (node (lf 1148555360443678942) (lf 107764756545596) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486322024707362447522) (lf 756688303771942936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 869299194305052832) (lf 12885426220) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 2089183) (lf 8781505937789120135176) (lf 2089183) (lf 2089183))) (node (node (lf 81604190059559036492267526) (lf 3228009) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510375) (lf 11274616860) (lf 97318524510375) (lf 97318524510375)) (node (lf 1663051) (lf 12482723892) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 8707709957593427836942) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10134659219) (lf 123158389325876) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299827) (lf 1144030862041055260) (lf 64325524299827) (lf 64325524299827)) (node (lf 53331750412305) (lf 12483231802) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724904574675183108148) (lf 855781796473192498) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3959676955) (lf 86871082516496) (lf 3959676955) (lf 3959676955)) (node (lf 33539064438813) (lf 10604183582) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076798002143725928598) (lf 127554087092307) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3514795) (lf 6567806593440074252326) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 8781496949281563050026) (lf 1204357)) (node (lf 88521357615247) (lf 7084369458605781860368) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576082975) (lf 9371783751342576058408) (lf 34638576082975) (lf 34638576082975)) (node (lf 761931) (lf 5239505895649074839560) (lf 761931) (lf 761931))) (node (node (lf 7379454313395251101828) (lf 3375433) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 32438747504683) (lf 9371765728147973521432) (lf 32438747504683) (lf 32438747504683)) (node (lf 7822338331541218279556) (lf 837765192095268910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 93467883945996) (lf 1876131) (lf 1876131))) (node (node (lf 7600842271574514024582) (lf 3539321) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 7010555477762724118670) (lf 102258474123292) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323595) (lf 983092) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 134150351650836) (lf 16040943819) (lf 16040943819))) (node (node (lf 116558434312338) (lf 102265521111098) (lf 116558434312338) (lf 116558434312338)) (node (lf 16577388711) (lf 1144001175226777630) (lf 16577388711) (lf 16577388711)) (node (lf 1008921229187940496) (lf 123158724870216) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523833403) (lf 104464745218086) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 7674701321951836094524) (lf 4630585349)) (node (lf 123708011454623) (lf 109960827043856) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117023) (lf 139649252048936) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056415) (lf 1071944681372106760) (lf 2056415) (lf 2056415))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723179) (lf 112160387203096) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259987013) (lf 837765196256067630) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 7010555458514021908492) (lf 7852564549) (lf 7852564549))) (node (node (lf 10035389090457605734408) (lf 83570937061400) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737416572945) (lf 100063611633692) (lf 35737416572945) (lf 35737416572945)) (node (lf 8707800064226900869260) (lf 927841586850152502) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584176538450182190) (lf 11812470832) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10671546515) (lf 1144030866671910996) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 8264961087021922041886) (lf 34638576115755) (lf 34638576115755)) (node (lf 134704470204565) (lf 1144027563506466894) (lf 134704470204565) (lf 134704470204565)) (node (lf 15906611389) (lf 114361021104176) (lf 15906611389) (lf 15906611389)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 10134560903) (lf 10134560903)) (node (lf 1466531) (lf 1008889885857382424) (lf 1466531) (lf 1466531)) (node (lf 4362592305) (lf 918834384642424876) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 7010555456314998652936) (lf 15101305045) (lf 15101305045))) (node (node (lf 918813498284261508) (lf 3375457) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61027123601455) (lf 864777994168942620) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107668906181) (lf 1008901982096457774) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 103363622961166) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817673) (lf 1597484) (lf 114909770817673) (lf 114909770817673)) (node (lf 63225610002451) (lf 918844280247222300) (lf 63225610002451) (lf 63225610002451)) (node (lf 131405532684431) (lf 9371846811632964010042) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 801734202898137130) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876937) (lf 7822104113566684741648) (lf 10268876937) (lf 10268876937)) (node (lf 138001260109995) (lf 864777997927317534) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827033) (lf 950362884998135822) (lf 1827033) (lf 1827033)) (node (lf 9408965512754617893054) (lf 130854501072956) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760605864921497911300) (lf 3522875) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1384489) (lf 10200907800) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 1144024264971190316) (lf 1630403) (lf 1630403)) (node (lf 123709890961569) (lf 6936615359831718608908) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 113809185431691) (lf 3309933) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015240155303) (lf 109955994976284) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893214411) (lf 105561169854516) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542568) (lf 792721505279934484) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 12013723795) (lf 13087211572) (lf 12013723795) (lf 12013723795)) (node (lf 11363716799950764785684) (lf 983068) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 53331750363153) (lf 7600977398250670227520) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 1044938478381236284) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 819734300642869264) (lf 12550627475) (lf 12550627475)) (node (lf 33538661785629) (lf 783718697629237288) (lf 33538661785629) (lf 33538661785629)) (node (lf 8120901717) (lf 14966669354) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 6936768496512700645414) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 7231970450385677025328) (lf 1204359)) (node (lf 105014032031887) (lf 819734305072136208) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672815) (lf 9371810772940340330536) (lf 69823216672815) (lf 69823216672815)) (node (lf 680011) (lf 6936606350433440595976) (lf 680011) (lf 680011))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 90068884532267569981440010) (lf 8264979098121896673304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630279) (lf 1008901980485484590) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 104463000387596) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898509) (lf 3359103) (lf 44531361898509) (lf 44531361898509)) (node (lf 8781505959783715618958) (lf 113254932578332) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886871693) (lf 7822257256844736544822) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 7010555462912068419604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677910035) (lf 12885426211) (lf 1677910035) (lf 1677910035)) (node (lf 12953510041) (lf 8264925058224903012382) (lf 12953510041) (lf 12953510041)) (node (lf 1745107) (lf 1144024264971583560) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 97867943788586) (lf 2056379) (lf 2056379)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 8560172059089269456956) (lf 10000343173)) (node (lf 123708011454609) (lf 113259361976336) (lf 123708011454609) (lf 123708011454609)) (node (lf 105015911243935) (lf 95665565057068) (lf 105015911243935) (lf 105015911243935)) (node (lf 1728667) (lf 103363220307976) (lf 1728667) (lf 1728667))) (node (node (lf 15944059559947) (lf 3539285) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926672416781) (lf 116558433779736) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 105564793733166) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443613413) (lf 7674692288364302270476) (lf 16443613413) (lf 16443613413))) (node (node (lf 114908697059469) (lf 1144021517937393688) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318524493969) (lf 954865381221548060) (lf 97318524493969) (lf 97318524493969)) (node (lf 1695823) (lf 9371900852629469298742) (lf 1695823) (lf 1695823)) (node (lf 140203773485263) (lf 13154648132) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1261021641035644936) (lf 123158389522528) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 94905178124558541550600218) (lf 7084387480700872769566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9002984002601856041108) (lf 14228062292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 137454792966332) (lf 134152230699056) (lf 137454792966332) (lf 137454792966332)))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (node (lf 88859811084653856798556166) (lf 6715326495137909162008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691421857) (lf 100063611633708) (lf 106115691421857) (lf 106115691421857)) (node (lf 1810645) (lf 8560090965708674318344) (lf 1810645) (lf 1810645))) (node (node (lf 112159850864772) (lf 3490145) (lf 112159850864772) (lf 112159850864772)) (node (lf 61026049810471) (lf 954849988058529820) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107132035209) (lf 1144009971320422446) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 6936741461720796839950) (lf 16577781927) (lf 16577781927))) (node (node (lf 7674566190327676371080) (lf 1008913530592428078) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 133603213631667) (lf 13690830876) (lf 133603213631667) (lf 133603213631667)) (node (lf 8781650092566125265038) (lf 927843785873408058) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9224480056519836713138) (lf 1071950180540858410) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14563942553) (lf 783705503086903312) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 113260301500446) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728711) (lf 1004406080929234964) (lf 1728711) (lf 1728711)) (node (lf 8120967233) (lf 134153170223166) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 110510650499207) (lf 3408193) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727649128457) (lf 95667712540696) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734143692805) (lf 13825065004) (lf 46734143692805) (lf 46734143692805)) (node (lf 1013431976714764448) (lf 6493920523659648335884) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 96217938927759) (lf 3285391) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458762415) (lf 8053424156) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893197963) (lf 1144024264971190324) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 882793497827508244) (lf 1925227) (lf 1925227))) (node (node (lf 46730922074131) (lf 12215148598) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437260579116744491030) (lf 7379454321087469649950) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 114912858316945) (lf 8265096213702441074752) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800679) (lf 936853186835775550) (lf 8523800679) (lf 8523800679))) (node (node (lf 10478164980977407000588) (lf 79172890624016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738356244535) (lf 783718702192640040) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510288921) (lf 14161510460) (lf 6510288921) (lf 6510288921)) (node (lf 3457291) (lf 7010609516003201613862) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1335435) (lf 3375389) (lf 8781496952580097933360) (lf 1335435)) (node (lf 8191210140627843104910) (lf 102264245534736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405495) (lf 918826691014000680) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007643) (lf 720657313366704136) (lf 1007643) (lf 1007643))) (node (node (lf 5033517067) (lf 3490125) (lf 5033517067) (lf 5033517067)) (node (lf 1053944579064422562) (lf 7527136356769936703512) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15503794375) (lf 7527091332868290822190) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 129751768203276) (lf 1990851) (lf 1990851))) (node (node (lf 26939175837705) (lf 3539327) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416622125) (lf 139646432870428) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301325) (lf 9371783759039157452854) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 7010609506107596963860) (lf 15906676941) (lf 15906676941))) (node (node (lf 3691175955) (lf 13423370312) (lf 3691175955) (lf 3691175955)) (node (lf 12886392984) (lf 819741997224329246) (lf 12886392984) (lf 12886392984)) (node (lf 1744981) (lf 1008918474770874444) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 127554758180906) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221666949) (lf 3162411) (lf 8707908141265799938108) (lf 13221666949)) (node (lf 1008911880453079184) (lf 9664659472) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200551833775) (lf 109955995041836) (lf 140200551833775) (lf 140200551833775)) (node (lf 9224371956932425629850) (lf 129751499767816) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 24740957921293) (lf 3473751) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189349415) (lf 1008889887468552216) (lf 26941189349415) (lf 26941189349415)) (node (lf 99135754527527676485877828) (lf 112161863598126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7986815079) (lf 9002857861673805905932) (lf 7986815079) (lf 7986815079))) (node (node (lf 114910844559503) (lf 1597468) (lf 114910844559503) (lf 114910844559503)) (node (lf 105564995961000) (lf 1144016568389681180) (lf 105564995961000) (lf 105564995961000)) (node (lf 100949364644900102929465414) (lf 12214796342) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452463) (lf 15973220462) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261056275853262856) (lf 983107) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 103916399648939) (lf 837756400163045406) (lf 103916399648939) (lf 103916399648939)) (node (lf 974937) (lf 139653010145376) (lf 974937) (lf 974937)) (node (lf 8523833455) (lf 127555295051826) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 13745036271623) (lf 3408183) (lf 13745036271623) (lf 13745036271623)) (node (lf 96218610196615) (lf 8264852997332330070040) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559217) (lf 1008908577555300396) (lf 12953559217) (lf 12953559217)) (node (lf 1040479) (lf 8560136001704948105224) (lf 1040479) (lf 1040479))) (node (node (lf 43432789811215) (lf 3195235) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770711055) (lf 1144001175226662940) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560226109437932765320) (lf 12214255668) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66527500509225) (lf 7010564466812788293646) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252833928) (lf 107214061633582) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1089971177395601554) (lf 13825064988) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53331750412365) (lf 9371900854828492554298) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528306045013) (lf 1044931881311469616) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 2080612379) (lf 864770297587531792) (lf 2080612379) (lf 2080612379)) (node (lf 35738222026797) (lf 9371900839435329765406) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826967) (lf 1826976) (lf 1826967) (lf 1826967)) (node (lf 3293443) (lf 129757942218856) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110510650499205) (lf 3522881) (lf 110510650499205) (lf 110510650499205)) (node (lf 11342766217) (lf 927825091356950552) (lf 11342766217) (lf 11342766217)) (node (lf 97926681115943859833552900) (lf 1144030862041055276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 9002677717688710758412) (lf 876647) (lf 876647))) (node (node (lf 113810124955787) (lf 3309941) (lf 113810124955787) (lf 113810124955787)) (node (lf 131403384971431) (lf 837765192095219740) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 113257751363636) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 91269397528596) (lf 7449960523) (lf 7449960523))) (node (node (lf 46732801187861) (lf 107214598504502) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503480342) (lf 756691606870229022) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085556937) (lf 123158187999296) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783975) (lf 1071964474192019524) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020038557708) (lf 7600842263873569800208) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738356211759) (lf 92367030222888) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272277) (lf 15839518828) (lf 15101272277) (lf 15101272277)) (node (lf 3326223) (lf 6567833617236861780010) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522833) (lf 7674692304856976687146) (lf 77978150488493595035746308)) (node (lf 10551960982613777399822) (lf 9664102416) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 34638576148527) (lf 7600896320263237877800) (lf 34638576148527) (lf 34638576148527)) (node (lf 14564270233) (lf 1004417078730031164) (lf 14564270233) (lf 14564270233))) (node (node (lf 110512261243017) (lf 3293509) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749897) (lf 8264961083723387158552) (lf 15637749897) (lf 15637749897)) (node (lf 117111747289221) (lf 17046683692) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 882793497290637324) (lf 1925349) (lf 1925349))) (node (node (lf 7600842263877932630150) (lf 3449251) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131404458746023) (lf 95665565057052) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947084) (lf 15033172020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726091) (lf 104463537258516) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108257235077) (lf 12482723875) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292311) (lf 1008893184392396830) (lf 12819292311) (lf 12819292311)) (node (lf 941365585509941392) (lf 113263120072776) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121131113) (lf 96768163708966) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1089541) (lf 3522845) (lf 8560172053591711318066) (lf 1089541)) (node (lf 123705863954585) (lf 105562780467216) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200686117047) (lf 1008898683561574440) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056413) (lf 846764700003172360) (lf 2056413) (lf 2056413))) (node (node (lf 13624254603) (lf 3539279) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 8265042148516679974936) (lf 26941055131661) (lf 26941055131661)) (node (lf 8486430125394151096454) (lf 7084387489496965791790) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 7010528436916257636364) (lf 7047258181) (lf 7047258181))) (node (node (lf 82209907429028706310520840) (lf 1008913529116033048) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 35737416605737) (lf 954863182198259740) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306960629901) (lf 112162400469046) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291535) (lf 8560226080294565445652) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671562903) (lf 13826023502) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399027) (lf 7084369466302363254814) (lf 34638710399027) (lf 34638710399027)) (node (lf 102762974708232082422267924) (lf 1008919574282502222) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443613405) (lf 103365904662576) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 4764852231) (lf 3457325) (lf 4764852231) (lf 4764852231)) (node (lf 417827) (lf 819738698689249304) (lf 417827) (lf 417827)) (node (lf 9371810785588483047582) (lf 139646432870444) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 6241820749) (lf 8560054936911655288840) (lf 6241820749) (lf 6241820749))) (node (node (lf 112709673787531) (lf 3490139) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189316623) (lf 86864371630108) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035271) (lf 954858786567913518) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 1071944681774759950) (lf 16040927463) (lf 16040927463))) (node (node (lf 114909770817677) (lf 123156241842220) (lf 114909770817677) (lf 114909770817677)) (node (lf 1466419) (lf 12885426204) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 9371810782835944980538) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712696787118) (lf 855775199403425830) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10268893321) (lf 17047249022) (lf 10268893321) (lf 10268893321)) (node (lf 105015911211163) (lf 7822284265248361283614) (lf 105015911211163) (lf 105015911211163)) (node (lf 974871) (lf 14966423564) (lf 974871) (lf 974871)) (node (lf 1148555360443547838) (lf 114361826410556) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 40134926016521) (lf 3391803) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486285992611741450374) (lf 7822176175558769311768) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 565315) (lf 1008916274136809516) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 78074720927756) (lf 1826975) (lf 1826975))) (node (node (lf 81605370723237347941498886) (lf 3309929) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015240155307) (lf 92367030124572) (lf 105015240155307) (lf 105015240155307)) (node (lf 5302231115) (lf 102262634922036) (lf 5302231115) (lf 5302231115)) (node (lf 128108608430249) (lf 8781496933888400261134) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 10403094675) (lf 1335348) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 15033171996) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 139650460008506) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443662549) (lf 855787294031331388) (lf 16443662549) (lf 16443662549))) (node (node (lf 10671579283) (lf 7822176171160722800656) (lf 10671579283) (lf 10671579283)) (node (lf 35738221977645) (lf 139648580960286) (lf 35738221977645) (lf 35738221977645)) (node (lf 1777753) (lf 130852622024787) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 6936741474914936373286) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3293461) (lf 6936777509209513541680) (lf 1335429)) (node (lf 105014166282395) (lf 7527091316375616405520) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705583) (lf 8265006128515753967656) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007709) (lf 5460866824533992112136) (lf 1007709) (lf 1007709))) (node (node (lf 7379454317793297612932) (lf 3408201) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841543503883) (lf 7379535382582227583000) (lf 25841543503883) (lf 25841543503883)) (node (lf 8412634141899923931268) (lf 900815587817979950) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 96766418878476) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715651750) (lf 105557411659804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082829) (lf 17046683700) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943787) (lf 7010510426915794632724) (lf 16040943787) (lf 16040943787))) (node (node (lf 116558232961156) (lf 107214866939962) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642742935) (lf 783713200071098398) (lf 105015642742935) (lf 105015642742935)) (node (lf 696403) (lf 1008916275747618888) (lf 696403) (lf 696403)) (node (lf 2089211) (lf 127554489745446) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 8560145037491505184828) (lf 4630618117)) (node (lf 106113677861009) (lf 900799098364952592) (lf 106113677861009) (lf 106113677861009)) (node (lf 105015911309487) (lf 1144006672785539112) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826971) (lf 91268592222216) (lf 1826971) (lf 1826971))) (node (node (lf 11476885643) (lf 3424597) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 918817894920978456) (lf 59926403964941) (lf 59926403964941)) (node (lf 40136939708425) (lf 9371783754641110941742) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 7674638245168773726220) (lf 15906709733) (lf 15906709733))) (node (node (lf 79724190736521) (lf 89620399194136) (lf 79724190736521) (lf 79724190736521)) (node (lf 11215841098488869093392) (lf 1144014369366392860) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898132620) (lf 8265096208204882935862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13503516619794991923246) (lf 11946688562) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10671546503) (lf 15033720928) (lf 10671546503) (lf 10671546503)) (node (lf 94902964506261946789871642) (lf 100066161770526) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 9003002018649834406084) (lf 123159530176596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 137455329968348) (lf 127555160834096) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 11208302727) (lf 3227955) (lf 11208302727) (lf 11208302727)) (node (lf 1368103) (lf 10200776728) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 927841584031383596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101305037) (lf 8560081958509419560968) (lf 15101305037) (lf 15101305037))) (node (node (lf 918813498284261508) (lf 3408225) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060943) (lf 900806791724777500) (lf 61026184060943) (lf 61026184060943)) (node (lf 119310502109321) (lf 9371954891426951331886) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 129751902421006) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559497) (lf 10939727916) (lf 114910844559497) (lf 114910844559497)) (node (lf 92487031301390908245950482) (lf 13422362652) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8781650092566125297862) (lf 112162668904506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443662515) (lf 846770199171924010) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563877013) (lf 83572547584016) (lf 14563877013) (lf 14563877013)) (node (lf 7010609527555859234970) (lf 9371810767442782191646) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1777863) (lf 116009215361044) (lf 1777863) (lf 1777863)) (node (lf 8523817057) (lf 134153036005436) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 79791760605869319544422404) (lf 3277119) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786663433) (lf 83570937135128) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 13690830892) (lf 1663171) (lf 1663171)) (node (lf 123709622460577) (lf 7674485122781442850828) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 87420906365063) (lf 3162479) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524477583) (lf 116553870049308) (lf 97318524477583) (lf 97318524477583)) (node (lf 15772262603) (lf 1144019866924613684) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 801728704534691860) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12013756563) (lf 139651063988276) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460931489812) (lf 17046683676) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 12396576851988690042896) (lf 112163071557696) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 1062952876890751036) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627467) (lf 837748699420786704) (lf 12550627467) (lf 12550627467)) (node (lf 12953559227) (lf 6715398561528040243240) (lf 12953559227) (lf 12953559227)) (node (lf 5973385241) (lf 14161412144) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 6936777503711955402790) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3473689) (lf 7674692308155511570480) (lf 1335431)) (node (lf 105014031999119) (lf 9371765723749927010320) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 7822320299542938452008) (lf 69823216672799) (lf 69823216672799)) (node (lf 679963) (lf 7231754255613330292744) (lf 679963) (lf 679963))) (node (node (lf 5033271307) (lf 3391821) (lf 5033271307) (lf 5033271307)) (node (lf 102816082649227) (lf 102264782405656) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302198343) (lf 11677368366) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 107761535320076) (lf 1990891) (lf 1990891))) (node (node (lf 26939175854089) (lf 3383707) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 123151745187868) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510062301381) (lf 8264979114614571089974) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 7674638249566820237332) (lf 1941613) (lf 1941613))) (node (node (lf 2080579607) (lf 12886237248) (lf 2080579607) (lf 2080579607)) (node (lf 12282306713) (lf 95668115193886) (lf 12282306713) (lf 12282306713)) (node (lf 1728707) (lf 113263388508236) (lf 1728707) (lf 1728707)) (node (lf 17114816755) (lf 103365502009386) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 8560226102284798001212) (lf 13221568645)) (node (lf 864779649745617040) (lf 116557896908816) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 140200551866543) (lf 1144009971319816236) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056395) (lf 107761266884616) (lf 2056395) (lf 2056395))) (node (node (lf 24740957888523) (lf 3359063) (lf 24740957888523) (lf 24740957888523)) (node (lf 59927477723149) (lf 954846691940007960) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 9371810776238875213870) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676933) (lf 8560136003903971360780) (lf 15906676933) (lf 15906676933))) (node (node (lf 88520417992841) (lf 123156241842204) (lf 88520417992841) (lf 88520417992841)) (node (lf 106114751783057) (lf 1008908577555300380) (lf 106114751783057) (lf 106114751783057)) (node (lf 61028331806795) (lf 123157516910646) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485231) (lf 13959954512) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10330573011789929414664) (lf 1144037463741677664) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105016045559979) (lf 7822257243650597011486) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002017000365523092) (lf 139652204838996) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1126034063100707004) (lf 103366038880306) (lf 1126034063100707004) (lf 1126034063100707004)))) (node (node (node (lf 13356032135) (lf 3506485) (lf 13356032135) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 6862900447727854010392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575601) (lf 1144014369366392876) (lf 12953575601) (lf 12953575601)) (node (lf 1810637) (lf 7010609499510527197192) (lf 1810637) (lf 1810637))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 34637770743823) (lf 1008893184392282140) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668906121) (lf 837769590141796404) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 7010528438015769264142) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638247921714299016) (lf 11678277678) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 133603213598867) (lf 112158239719452) (lf 133603213598867) (lf 133603213598867)) (node (lf 8781650092016033906830) (lf 8265096210403906191418) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 846773497706807344) (lf 2007157) (lf 2007157))) (node (node (lf 14563877001) (lf 79168327090192) (lf 14563877001) (lf 14563877001)) (node (lf 9224227823600260169882) (lf 8265096195010743402526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 1310803) (lf 2023635) (lf 2023635)) (node (lf 3162371) (lf 127557308317776) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110511187370119) (lf 3440961) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879653543) (lf 783709906099617816) (lf 11879653543) (lf 11879653543)) (node (lf 46734412128261) (lf 1144027563506122796) (lf 46734412128261) (lf 46734412128261)) (node (lf 1013431976714698912) (lf 6936642381429482881036) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 113810124972175) (lf 3342703) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403519221903) (lf 139646432804892) (lf 131403519221903) (lf 131403519221903)) (node (lf 8634004080183119200394) (lf 13690830900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 936836693356052500) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 12214362166) (lf 29139004497941) (lf 29139004497941)) (node (lf 11437512784544503578662) (lf 7527028273677414498334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085573321) (lf 116561118134336) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800631) (lf 1062953976402378814) (lf 8523800631) (lf 8523800631))) (node (node (lf 10478164998020038606868) (lf 1143993478645383184) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 35738356244527) (lf 9371729708147047514152) (lf 35738356244527) (lf 35738356244527)) (node (lf 8120901705) (lf 14966816828) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 7674692302657953431590) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597579) (lf 3391773) (lf 7010609522600271380530) (lf 1597579)) (node (lf 8191210140627843072142) (lf 837748703581650960) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691405487) (lf 113260972589096) (lf 106115691405487) (lf 106115691405487)) (node (lf 104576584825608356753915930) (lf 81372987424776) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 80396297311661228071944203) (lf 3359055) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1053937981793255562) (lf 7822284261949826400280) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13490512007) (lf 8264961095818015064110) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 130851279847436) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44531361882121) (lf 1008913528579162128) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189365777) (lf 837769590141796380) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306155323533) (lf 8265006136212335362102) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233612) (lf 7674692292762348781588) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2080563207) (lf 1008918479804039244) (lf 2080563207) (lf 2080563207)) (node (lf 12215189656) (lf 864777994169122846) (lf 12215189656) (lf 12215189656)) (node (lf 64327135043605) (lf 13691191372) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 129753781469226) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 882786900221427845) (lf 3195179) (lf 8781695117560772362300) (lf 882786900221427845)) (node (lf 8265006124671624741008) (lf 139647641436176) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140200551833759) (lf 116553870114860) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810525) (lf 6936723444023752441864) (lf 1810525) (lf 1810525))) (node (node (lf 42333143965709) (lf 3539287) (lf 42333143965709) (lf 42333143965709)) (node (lf 34637904994347) (lf 9371954879332323426328) (lf 34637904994347) (lf 34637904994347)) (node (lf 99135164195684672269221896) (lf 918829989548884014) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 10738581518) (lf 7047274535) (lf 7047274535))) (node (node (lf 88520417976457) (lf 139651063988252) (lf 88520417976457) (lf 88520417976457)) (node (lf 97318457376912) (lf 900825483422728220) (lf 97318457376912) (lf 97318457376912)) (node (lf 100948774286038799349235726) (lf 139650191573046) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773255855) (lf 16375873652) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1261056275853246472) (lf 1597560) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 103916399648923) (lf 9371783745845017919518) (lf 103916399648923) (lf 103916399648923)) (node (lf 729111) (lf 1144037459111116896) (lf 729111) (lf 729111)) (node (lf 8523735103) (lf 129754318340146) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 40133315338247) (lf 3424567) (lf 40133315338247) (lf 40133315338247)) (node (lf 127005338443943) (lf 86871619387416) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559201) (lf 12482723884) (lf 12953559201) (lf 12953559201)) (node (lf 778271) (lf 8707709954294892953608) (lf 778271) (lf 778271))) (node (node (lf 43433863553039) (lf 3309923) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585063) (lf 92362466721820) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262138234951729288) (lf 100063611633716) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282196222757368004680) (lf 7010609502809062080526) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1204243) (lf 100066497314868) (lf 1204243) (lf 1204243)) (node (lf 1089973376418857106) (lf 1008922871206674460) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 44535523155985) (lf 123157785346106) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528305913909) (lf 1062946279820984368) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1946378259) (lf 9663905808) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 123155906297886) (lf 35738222026781) (lf 35738222026781)) (node (lf 2023623) (lf 93469226459178) (lf 2023623) (lf 2023623)) (node (lf 3318163) (lf 130857722298476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111941) (lf 3547567) (lf 110512261111941) (lf 110512261111941)) (node (lf 15637749927) (lf 1008889885857579032) (lf 15637749927) (lf 15637749927)) (node (lf 117111747322053) (lf 15033172012) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 10738565132) (lf 942183) (lf 942183))) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105904783) (lf 900815587817930780) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535388872717) (lf 1144027563506122804) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 93468420816916) (lf 7449960491) (lf 7449960491))) (node (node (lf 83418980732527781374738436) (lf 1144014371850010678) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819292339) (lf 86864908615710) (lf 12819292339) (lf 12819292339)) (node (lf 114912724066449) (lf 1008911877701107776) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783927) (lf 1044949473497514064) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 8264925050528321617936) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 1144006672784982056) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368585) (lf 16376291444) (lf 14564368585) (lf 14564368585)) (node (lf 3375377) (lf 6936768498711723900970) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 1106053) (lf 3358995) (lf 8560136020396645777450) (lf 1106053)) (node (lf 10551960982613777367054) (lf 79172890689552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576148511) (lf 102265856147496) (lf 34638576148511) (lf 34638576148511)) (node (lf 778333) (lf 1071972722408276028) (lf 778333) (lf 778333))) (node (node (lf 6198790635083801870468) (lf 3342661) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044931881915957384) (lf 100065759117336) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 125908377182341) (lf 139646433427500) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990885) (lf 1062937482385784844) (lf 1990885) (lf 1990885))) (node (node (lf 7600842271574581174410) (lf 3473785) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384938639) (lf 1144009971319816220) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114897932) (lf 123153356161076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726059) (lf 114359142055956) (lf 15906726059) (lf 15906726059))) (node (node (lf 83572884127876) (lf 12483584058) (lf 83572884127876) (lf 83572884127876)) (node (lf 16577454263) (lf 10603560990) (lf 16577454263) (lf 16577454263)) (node (lf 1008921229322190992) (lf 927851482454802504) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13872496543863466164312) (lf 97867675353126) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 872488965) (lf 3359007) (lf 8560226096787239862322) (lf 872488965)) (node (lf 106113677910161) (lf 9371810759746200797200) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691307167) (lf 9371954888128416448552) (lf 106115691307167) (lf 106115691307167)) (node (lf 1810587) (lf 936836692550746120) (lf 1810587) (lf 1810587))) (node (node (lf 10403045515) (lf 3244369) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416811) (lf 109961363914776) (lf 59926672416811) (lf 59926672416811)) (node (lf 1646665) (lf 8264979110216524578862) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 7231889365801174908940) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605750796) (lf 10939990040) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941055115281) (lf 1008906378532012060) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707854109071898132676) (lf 918834387595395126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61029808201775) (lf 11141382182) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 10268893319) (lf 1008922877850550356) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399019) (lf 7379517371482252951582) (lf 34638710399019) (lf 34638710399019)) (node (lf 134704738771141) (lf 13825409102) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443613373) (lf 104465416306736) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 79187223900077411688054791) (lf 3178801) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1368227) (lf 864774695634042904) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 837769590141796396) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 8781415865796572561416) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787525) (lf 3539291) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060967) (lf 86864908501020) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147913) (lf 9371900848231422787630) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 93468018163726) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559501) (lf 123158389325868) (lf 114910844559501) (lf 114910844559501)) (node (lf 32439284441139) (lf 105561169854492) (lf 32439284441139) (lf 32439284441139)) (node (lf 131405666967695) (lf 109963645616186) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144045712428351662) (lf 1071947981517602854) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 88520954912905) (lf 684626311687372816) (lf 88520954912905) (lf 88520954912905)) (node (lf 138001528610987) (lf 8265006123018195828766) (lf 138001528610987) (lf 138001528610987)) (node (lf 103367511432038938879508502) (lf 950356287794053132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1148555359906676926) (lf 127555966140476) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 40134926082057) (lf 3440955) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322021408760414342) (lf 92369177608216) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 581699) (lf 13422362668) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 6272532573176966791180) (lf 1843297) (lf 1843297))) (node (node (lf 87420906365067) (lf 3342697) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318524510351) (lf 3490021404) (lf 97318524510351) (lf 97318524510351)) (node (lf 5167996939) (lf 1008911876090232884) (lf 5167996939) (lf 5167996939)) (node (lf 128108474212521) (lf 10738630676) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12013707411) (lf 1597492) (lf 12013707411) (lf 12013707411)) (node (lf 64325524299797) (lf 123153356161052) (lf 64325524299797) (lf 64325524299797)) (node (lf 44535388905489) (lf 1144016568390189114) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443547861) (lf 882808891795603516) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579275) (lf 92368640737296) (lf 10671579275) (lf 10671579275)) (node (lf 35738221977629) (lf 1144001175227400222) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510288981) (lf 14966636582) (lf 6510288981) (lf 6510288981)) (node (lf 3457287) (lf 7010528451209908797478) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 7010564485504485965872) (lf 1597573)) (node (lf 105014166282383) (lf 7822239221555506102288) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216705567) (lf 105564391079976) (lf 69823216705567) (lf 69823216705567)) (node (lf 761883) (lf 76974940848136) (lf 761883) (lf 761883))) (node (node (lf 7379454317793767399558) (lf 3424585) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 32438747488267) (lf 7527109335172172431384) (lf 32438747488267) (lf 32438747488267)) (node (lf 8412670170696942895236) (lf 918829986595897390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 97865930522636) (lf 1990887) (lf 1990887))) (node (node (lf 9346855575561) (lf 3219847) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 109955995041820) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130305886871749) (lf 139646433427508) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250155) (lf 6494019607249497178132) (lf 16846250155) (lf 16846250155))) (node (node (lf 116558434312324) (lf 1144021520219095098) (lf 116558434312324) (lf 116558434312324)) (node (lf 9076653868811560468630) (lf 6862972508620426952734) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942163) (lf 13422755912) (lf 942163) (lf 942163)) (node (lf 2056435) (lf 134151559610406) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 8781505966376422457404) (lf 4630683653)) (node (lf 123705863905425) (lf 112159850332176) (lf 123705863905425) (lf 123705863905425)) (node (lf 105015911309471) (lf 837765192095219756) (lf 105015911309471) (lf 105015911309471)) (node (lf 1728715) (lf 93467615510536) (lf 1728715) (lf 1728715))) (node (node (lf 13624500363) (lf 3473749) (lf 13624500363) (lf 13624500363)) (node (lf 33538393350157) (lf 113259898847256) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535120453641) (lf 7600923345159537033262) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 7010609501709550452748) (lf 16443580645) (lf 16443580645))) (node (node (lf 88520417992845) (lf 83570937323544) (lf 88520417992845) (lf 88520417992845)) (node (lf 11215908654132681310224) (lf 864793387331960860) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8707854107422429315212) (lf 116560447045686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538449985582) (lf 12617777212) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12282224791) (lf 15033983072) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665770) (lf 819742001653530654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8117540287063797563540) (lf 1008922872817385556) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 137455329968316) (lf 129754184122416) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 10134610055) (lf 3375413) (lf 10134610055) (lf 10134610055)) (node (lf 30239724216359) (lf 83570937004056) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575613) (lf 1008906378532012076) (lf 12953575613) (lf 12953575613)) (node (lf 1843421) (lf 8781442887394336833544) (lf 1843421) (lf 1843421))) (node (node (lf 112159850864778) (lf 3440993) (lf 112159850864778) (lf 112159850864778)) (node (lf 34637770743847) (lf 918821190502694940) (lf 34637770743847) (lf 34637770743847)) (node (lf 128106595131529) (lf 11677925422) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 6936723447322287325198) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844690577) (lf 139648916504620) (lf 114910844690577) (lf 114910844690577)) (node (lf 92487031319406406267060242) (lf 109959216431132) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191291231262545068174) (lf 918836586618650682) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 855777398426681386) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805780617) (lf 684626316250775568) (lf 10805780617) (lf 10805780617)) (node (lf 9224227824150620029098) (lf 109961766567966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2023641) (lf 14161182740) (lf 2023641) (lf 2023641)) (node (lf 8523817025) (lf 127556100358206) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 84122371432583) (lf 3350935) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128487) (lf 1143997876691894296) (lf 57727649128487) (lf 57727649128487)) (node (lf 1613893) (lf 112158239719468) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764496) (lf 720657313635139596) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 96216999387271) (lf 3244399) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221927) (lf 123151745122332) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 13422362676) (lf 13758980235) (lf 13758980235)) (node (lf 128108541313192) (lf 846764700808478740) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 139646433427484) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 918839885153534016) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 1071960076145508412) (lf 8121147447) (lf 8121147447))) (node (node (lf 837756402512576650) (lf 1008885487811002384) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12886450362) (lf 6862972514117985091624) (lf 12886450362) (lf 12886450362)) (node (lf 6510288969) (lf 14966718512) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 7010564480006927826982) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 8560136023695180660784) (lf 1597575)) (node (lf 8191075032088930599054) (lf 7084387473004291375120) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216607263) (lf 109962437656616) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007691) (lf 6493893499862860808200) (lf 1007691) (lf 1007691))) (node (node (lf 1812062219) (lf 3440973) (lf 1812062219) (lf 1812062219)) (node (lf 129205167055019) (lf 837753101628162072) (lf 129205167055019) (lf 129205167055019)) (node (lf 98531217785703672605851654) (lf 95665565106222) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925315) (lf 114358605185036) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898505) (lf 3473791) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 426012) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 102266795671606) (lf 130306155323589) (lf 130306155323589)) (node (lf 1639370194860933196) (lf 8560081965106489327636) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 1677910023) (lf 12885450816) (lf 1677910023) (lf 1677910023)) (node (lf 12953395353) (lf 783713204634501150) (lf 12953395353) (lf 12953395353)) (node (lf 1990867) (lf 116561923440716) (lf 1990867) (lf 1990867)) (node (lf 17114816747) (lf 104465013653546) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 8781587031169715273788) (lf 10000375941)) (node (lf 1008894837821472912) (lf 9371900831738748370960) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866527) (lf 100059182432300) (lf 140200551866527) (lf 140200551866527)) (node (lf 1663131) (lf 114358336749576) (lf 1663131) (lf 1663131))) (node (node (lf 42333143932939) (lf 3408215) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068316686594672508940) (lf 9371900836136794882072) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 57729259970569) (lf 7527172397661583638574) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 8707709956493916209164) (lf 16443547845) (lf 16443547845))) (node (node (lf 97317584773263) (lf 123158389325852) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751733905) (lf 12482723868) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523106831) (lf 1008906380142968886) (lf 44535523106831) (lf 44535523106831)) (node (lf 131407411798191) (lf 15570567272) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1261056275853262868) (lf 983075) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105016045559963) (lf 8264979101420431556638) (lf 105016045559963) (lf 105016045559963)) (node (lf 778329) (lf 1144030862041350228) (lf 778329) (lf 778329)) (node (lf 134156258083004) (lf 104465550524466) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 7305658333200028598407) (lf 3522869) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 7084261376612771282968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575585) (lf 918836583665713196) (lf 12953575585) (lf 12953575585)) (node (lf 794719) (lf 7231970428395444469768) (lf 794719) (lf 794719))) (node (node (lf 43431850270731) (lf 3539297) (lf 43431850270731) (lf 43431850270731)) (node (lf 61027123585067) (lf 10603446300) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443769540) (lf 918834384642424884) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 6936768483318561112078) (lf 1908841) (lf 1908841))) (node (node (lf 7674638256168252850316) (lf 13087653934) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 837769598262853778) (lf 1144026463994478620) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1712209) (lf 116560715481146) (lf 1712209) (lf 1712209)) (node (lf 66528306159701) (lf 855780696961564720) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7969714099905612644488) (lf 819734300642738192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 1728672) (lf 1728663) (lf 1728663)) (node (lf 3227907) (lf 129756331606096) (lf 3227907) (lf 3227907)))) (node (node (node (lf 84122371432581) (lf 3473729) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318121824393) (lf 864774695634239512) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681079912863791333380) (lf 1008922871206674476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976446263456) (lf 7231790286609372577804) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 113811198713999) (lf 3482023) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015105904807) (lf 95661001654300) (lf 105015105904807) (lf 105015105904807)) (node (lf 1679437) (lf 112158239719476) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1044923084413141012) (lf 7315742763) (lf 7315742763))) (node (node (lf 46731190542357) (lf 13087719478) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437512784544503578646) (lf 7600815249972386922526) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 114912858284177) (lf 954868682172563520) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783987) (lf 1071961175657136190) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164998020038606860) (lf 7084333429808762830864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 35738356244511) (lf 837761893560385576) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973286937) (lf 14966833214) (lf 5973286937) (lf 5973286937)) (node (lf 3244303) (lf 8560136018197622521894) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335443) (lf 3440925) (lf 7674692309255023198258) (lf 1335443)) (node (lf 8191210140077751713934) (lf 7527136352371890192400) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 116559507521576) (lf 106115691405471) (lf 106115691405471)) (node (lf 1827037) (lf 6493920521460625080328) (lf 1827037) (lf 1827037))) (node (node (lf 9597722763) (lf 3408207) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 105563317338136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15503843527) (lf 100067235512366) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 134149814779916) (lf 1876069) (lf 1876069))) (node (node (lf 44533509398541) (lf 10939924496) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737416622121) (lf 864791188308672540) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306960629957) (lf 105565330604086) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 8560136008302017871892) (lf 1957999) (lf 1957999))) (node (node (lf 3691241495) (lf 13691543628) (lf 3691241495) (lf 3691241495)) (node (lf 105565331456152) (lf 10603626526) (lf 105565331456152) (lf 105565331456152)) (node (lf 102762974726248130400632900) (lf 139651667968076) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332141) (lf 130853293113386) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 9003056046445689634876) (lf 1006706695)) (node (lf 1008911880453030032) (lf 1143993478646005776) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 140200551768223) (lf 123151745187884) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510321749) (lf 6494019600652427411464) (lf 6510321749) (lf 6510321749))) (node (node (lf 42334217707533) (lf 3359067) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189349391) (lf 10201530392) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135754527527676485877768) (lf 113261375242286) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986864231) (lf 747685508603494414) (lf 7986864231) (lf 7986864231))) (node (node (lf 97316510998665) (lf 10940039198) (lf 97316510998665) (lf 97316510998665)) (node (lf 105564995960976) (lf 918839882200645660) (lf 105564995960976) (lf 105564995960976)) (node (lf 100949364644900102929465358) (lf 1144014369366933558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983758) (lf 765703206855852070) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10268893333) (lf 17046683683) (lf 10268893333) (lf 10268893333)) (node (lf 103916399583387) (lf 7379562407478526738462) (lf 103916399583387) (lf 103916399583387)) (node (lf 680007) (lf 17046683768) (lf 680007) (lf 680007)) (node (lf 115457101795695841518534718) (lf 134152364916786) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13745036271621) (lf 3506487) (lf 13745036271621) (lf 13745036271621)) (node (lf 127005875364007) (lf 711652312061558808) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115557105825) (lf 102262634922028) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843423) (lf 8781496930589865377800) (lf 1843423) (lf 1843423))) (node (node (lf 25840603750411) (lf 3178857) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 864783491727163420) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 864793387331960884) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282196222757368004648) (lf 7674692289463813898254) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3422724115) (lf 107214597963828) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 14227767324) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412361) (lf 1008908579166224442) (lf 53331750412361) (lf 53331750412361)) (node (lf 64328208916533) (lf 1071953479075741744) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 1946378251) (lf 79172890492944) (lf 1946378251) (lf 1946378251)) (node (lf 33539064504365) (lf 1008893186003435550) (lf 33539064504365) (lf 33539064504365)) (node (lf 1630359) (lf 116011094507580) (lf 1630359) (lf 1630359)) (node (lf 3326211) (lf 134156257230956) (lf 3326211) (lf 3326211)))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653513) (lf 10200973336) (lf 11879653513) (lf 11879653513)) (node (lf 112713432342661) (lf 123153356161068) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 765699906978791436) (lf 843843) (lf 843843))) (node (node (lf 113811198828687) (lf 3375481) (lf 113811198828687) (lf 113811198828687)) (node (lf 131404458746027) (lf 954858784151683100) (lf 131404458746027) (lf 131404458746027)) (node (lf 100344827939109294114947140) (lf 14227767348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7181262891) (lf 96766955749396) (lf 7181262891) (lf 7181262891))) (node (node (lf 83418980840614172431630340) (lf 864793393975787578) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12282388647) (lf 819741997224263710) (lf 12282388647) (lf 12282388647)) (node (lf 123709085556881) (lf 12885884992) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 1071984265401319528) (lf 16577781943) (lf 16577781943))) (node (node (lf 34636696838159) (lf 95667175669776) (lf 34636696838159) (lf 34636696838159)) (node (lf 35738356146207) (lf 6863008542915004121128) (lf 35738356146207) (lf 35738356146207)) (node (lf 14564368537) (lf 16376389748) (lf 14564368537) (lf 14564368537)) (node (lf 3408145) (lf 7010564482205951082538) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 1138821) (lf 3178773) (lf 8707709972986590625834) (lf 1138821)) (node (lf 86441664369572064459407374) (lf 1143993478645448720) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705591) (lf 837761897721184296) (lf 69823216705591) (lf 69823216705591)) (node (lf 761939) (lf 1099000917242314812) (lf 761939) (lf 761939))) (node (node (lf 7379382255801213173892) (lf 3293511) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 819738703118647320) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 819750793317351470) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 1071944681640542220) (lf 1876163) (lf 1876163))) (node (node (lf 7600842271574581174406) (lf 3506553) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458745999) (lf 100059182432284) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724082885) (lf 1144037459110920244) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846282987) (lf 129752305074196) (lf 16846282987) (lf 16846282987))) (node (node (lf 954846693886673028) (lf 13087752250) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282290327) (lf 86869472018462) (lf 12282290327) (lf 12282290327)) (node (lf 1008921229322158224) (lf 116561655005256) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056315) (lf 103365233573926) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 8707908135768241799218) (lf 1409359877)) (node (lf 123705863954577) (lf 7822320286348798918672) (lf 123705863954577) (lf 123705863954577)) (node (lf 140200686117039) (lf 11275272232) (lf 140200686117039) (lf 140200686117039)) (node (lf 1827019) (lf 1044923083607834632) (lf 1827019) (lf 1827019))) (node (node (lf 11476787339) (lf 3375445) (lf 11476787339) (lf 11476787339)) (node (lf 33538124898317) (lf 900803496411463704) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535120453701) (lf 102266258800686) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 6936768482219049484300) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605750792) (lf 13087473688) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737416605713) (lf 12214255644) (lf 35737416605713) (lf 35737416605713)) (node (lf 8117504253868195217548) (lf 113261912113206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438094895) (lf 11409817642) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12282175639) (lf 14228676692) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 7822239229252087496734) (lf 33539064487979) (lf 33539064487979)) (node (lf 134704738771093) (lf 139651802185806) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443482301) (lf 107763951239216) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 9597689991) (lf 3244337) (lf 9597689991) (lf 9597689991)) (node (lf 1400995) (lf 918817891967795224) (lf 1400995) (lf 1400995)) (node (lf 4362592317) (lf 900819985864507436) (lf 4362592317) (lf 4362592317)) (node (lf 6241755165) (lf 6936768480020026228744) (lf 6241755165) (lf 6241755165))) (node (node (lf 79174300680324) (lf 3318163) (lf 79174300680324) (lf 79174300680324)) (node (lf 34637904994319) (lf 819741997224149020) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912455598217) (lf 123156980039726) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 96766553096206) (lf 15638257863) (lf 15638257863))) (node (node (lf 97317584773257) (lf 1335340) (lf 97317584773257) (lf 97317584773257)) (node (lf 32439284424723) (lf 1144019866924613660) (lf 32439284424723) (lf 32439284424723)) (node (lf 131405532717199) (lf 900822188109135930) (lf 131405532717199) (lf 131405532717199)) (node (lf 1990771) (lf 792727003643379754) (lf 1990771) (lf 1990771))) (node (node (lf 10805780629) (lf 7379382255796850196496) (lf 10805780629) (lf 10805780629)) (node (lf 102816351084699) (lf 105563719991326) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777875) (lf 950362884863918092) (lf 1777875) (lf 1777875)) (node (lf 1148553160883421374) (lf 129754989428796) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 79791760533807327459983364) (lf 3506491) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 1008889885857513496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1614019) (lf 109959216431148) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 6493893502061884063756) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 96216999387275) (lf 3195245) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221931) (lf 102258474057756) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302214667) (lf 12885426228) (lf 5302214667) (lf 5302214667)) (node (lf 128108541542600) (lf 765699907515662356) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10403111059) (lf 10939727924) (lf 10403111059) (lf 10403111059)) (node (lf 1387141674136125460) (lf 1144037459110920220) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 53331750395921) (lf 109964048269376) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615636) (lf 936852087324147772) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550660251) (lf 756683910288834576) (lf 12550660251) (lf 12550660251)) (node (lf 35738221912093) (lf 11274649640) (lf 35738221912093) (lf 35738221912093)) (node (lf 5973385289) (lf 14161362986) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 6567833615037838524454) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 7010609521500759752752) (lf 1138823)) (node (lf 87421577519247) (lf 100065222246416) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638307647519) (lf 864783495485456424) (lf 34638307647519) (lf 34638307647519)) (node (lf 778267) (lf 6493884492663606050824) (lf 778267) (lf 778267))) (node (node (lf 7379454317793767399556) (lf 3457353) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90068884478223274941366282) (lf 7822257240352062128152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670172895966150788) (lf 954858784151732270) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 103363488743436) (lf 1892547) (lf 1892547))) (node (node (lf 26939175854093) (lf 3416479) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959783715651726) (lf 112155286732828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 112713566560397) (lf 7379535399074901999670) (lf 112713566560397) (lf 112713566560397)) (node (lf 15772246187) (lf 6936768486617095995412) (lf 15772246187) (lf 15772246187))) (node (node (lf 1237015) (lf 1008913531800387648) (lf 1237015) (lf 1237015)) (node (lf 12953510057) (lf 7084333437505344225310) (lf 12953510057) (lf 12953510057)) (node (lf 679955) (lf 139651399532616) (lf 679955) (lf 679955)) (node (lf 2056427) (lf 96768432144426) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9463472261) (lf 3522847) (lf 7674728343549600366652) (lf 9463472261)) (node (lf 123708011454617) (lf 918813496874467344) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200551866551) (lf 11677319212) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056403) (lf 96766150443016) (lf 2056403) (lf 2056403))) (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 59927477755949) (lf 8265096191712208519192) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259986953) (lf 8265006131814288850990) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 7231970430594467725324) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316511015053) (lf 107212585238552) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751783081) (lf 918836583665713180) (lf 106114751783081) (lf 106114751783081)) (node (lf 8707854109071898083468) (lf 954863184614424630) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503584176538181550126) (lf 12751994942) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1253401) (lf 123156242038880) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 9371765731446508404766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002018649834406036) (lf 9371954912317672259668) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 137455329837244) (lf 130853695766576) (lf 137455329837244) (lf 137455329837244)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 11208351879) (lf 11208351879)) (node (lf 56628540203047) (lf 1143997876691763224) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691421873) (lf 12214255660) (lf 106115691421873) (lf 106115691421873)) (node (lf 14832804045) (lf 6936777487219280986120) (lf 14832804045) (lf 14832804045))) (node (node (lf 112159649513604) (lf 3473761) (lf 112159649513604) (lf 112159649513604)) (node (lf 25841409253391) (lf 927828389891653660) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107668971721) (lf 139649654702126) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 6494019603950962294798) (lf 16040911015) (lf 16040911015))) (node (node (lf 6493974569610265067656) (lf 107214061076526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 102816619585683) (lf 1144024264971190300) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092566125297806) (lf 113262180548666) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846315699) (lf 1062942981286101034) (lf 16846315699) (lf 16846315699))) (node (node (lf 119307817394313) (lf 711647907975233552) (lf 119307817394313) (lf 119307817394313)) (node (lf 9224227824150620029082) (lf 112160789856286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777815) (lf 14966489108) (lf 1777815) (lf 1777815)) (node (lf 8523620417) (lf 129755123646526) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 783709901536215064) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412161093) (lf 1144026463994478636) (lf 46734412161093) (lf 46734412161093)) (node (lf 8302034753247350751392) (lf 81373255860236) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 113809185431687) (lf 3260783) (lf 113809185431687) (lf 113809185431687)) (node (lf 105015240155279) (lf 360476) (lf 105015240155279) (lf 105015240155279)) (node (lf 15772278987) (lf 109959216431156) (lf 15772278987) (lf 15772278987)) (node (lf 128108407095464) (lf 855771900063236116) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 1220629) (lf 12214255651) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 6420223629252828135454) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085573325) (lf 113262583201856) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986896951) (lf 1098981673909780540) (lf 7986896951) (lf 7986896951))) (node (node (lf 10478020865789331144716) (lf 9664036880) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 95668786282536) (lf 1564735) (lf 1564735)) (node (lf 8120967257) (lf 14161428530) (lf 8120967257) (lf 8120967257)) (node (lf 3326217) (lf 8560090982201348735014) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3522841) (lf 8707709976285125509168) (lf 1204363)) (node (lf 8191210140627843104918) (lf 7527109330774125920272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96114251527134608588390430) (lf 112161460944936) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 614427) (lf 6936615357632695353352) (lf 614427) (lf 614427))) (node (node (lf 2885804043) (lf 3457357) (lf 2885804043) (lf 2885804043)) (node (lf 837765199679471754) (lf 9371783742546483036184) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893181639) (lf 1144009971319865390) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 127552744914956) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398543) (lf 3506559) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365801) (lf 8053489692) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724033677) (lf 837769594302578742) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 9002803822876323872788) (lf 15906726093) (lf 15906726093))) (node (node (lf 3691192343) (lf 13087801408) (lf 3691192343) (lf 3691192343)) (node (lf 12886393000) (lf 9371729702649489375262) (lf 12886393000) (lf 12886393000)) (node (lf 1728659) (lf 123158993305676) (lf 1728659) (lf 1728659)) (node (lf 17114816699) (lf 114360618450986) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 9002947960054632546364) (lf 13221601413)) (node (lf 1008911880453079192) (lf 123154966773776) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 105015642808479) (lf 102258474123308) (lf 105015642808479) (lf 105015642808479)) (node (lf 2056347) (lf 127552476479496) (lf 2056347) (lf 2056347))) (node (node (lf 15944059559941) (lf 3424599) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 109962840309806) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 8781496932788888633356) (lf 7449944167) (lf 7449944167))) (node (node (lf 114909770817679) (lf 1335324) (lf 114909770817679) (lf 114909770817679)) (node (lf 864788446912512144) (lf 102262634922012) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 61028331806735) (lf 9371954895824997842998) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773452495) (lf 15839002732) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10330573011789929414664) (lf 1335416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528627387) (lf 102265185058846) (lf 138001528627387) (lf 138001528627387)) (node (lf 729159) (lf 15033368672) (lf 729159) (lf 729159)) (node (lf 2089087) (lf 114361155321906) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3359031) (lf 1122313) (lf 1122313)) (node (lf 100617059377319) (lf 7822131139562495524888) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115691323553) (lf 954865381221548076) (lf 106115691323553) (lf 106115691323553)) (node (lf 778319) (lf 7674692286165279014920) (lf 778319) (lf 778319))) (node (node (lf 25840603766799) (lf 3162467) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049810447) (lf 86869471903772) (lf 61026049810447) (lf 61026049810447)) (node (lf 7969930299079227113608) (lf 1008906378532012084) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500738633) (lf 7674638246268285353998) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7674638256168252850312) (lf 95668451344430) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1089973376620322978) (lf 954876376337989660) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 44535523156041) (lf 954865383637680186) (lf 44535523156041) (lf 44535523156041)) (node (lf 64329148440629) (lf 936845490254381104) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1269787) (lf 837748699420655632) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 954849990474891294) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827015) (lf 1310815) (lf 1827015) (lf 1827015)) (node (lf 3252619) (lf 134154378182736) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92918464454789) (lf 3506497) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104984289447) (lf 900803493190074392) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681115941660810297348) (lf 14227767340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 7674512144379207122956) (lf 827459) (lf 827459))) (node (node (lf 96217938911371) (lf 3178869) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 819750793317302300) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 13825065012) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255299691) (lf 1062937482922655764) (lf 8255299691) (lf 8255299691))) (node (node (lf 46732801155093) (lf 100066497855542) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512780695877238806) (lf 92369580261406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123709085573265) (lf 9371900858127027437632) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880247) (lf 1044942876427747396) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663780156267462668) (lf 7527055287578597376016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823350956091) (lf 11274715176) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901657) (lf 15571083368) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 8781496947082539794470) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1597587) (lf 3473693) (lf 8560136024794692288562) (lf 1597587)) (node (lf 88521357598865) (lf 7600923328666862616592) (lf 88521357598865) (lf 88521357598865)) (node (lf 140200686117051) (lf 954855488033030184) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810643) (lf 10738532360) (lf 1810643) (lf 1810643))) (node (node (lf 10403029131) (lf 3440975) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 864774699392434200) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893165191) (lf 819750797746552878) (lf 13893165191) (lf 13893165191)) (node (lf 7315726437) (lf 6936723446222775697420) (lf 7315726437) (lf 7315726437))) (node (node (lf 44533509398537) (lf 13087408144) (lf 44533509398537) (lf 44533509398537)) (node (lf 26941189333009) (lf 900819985864507420) (lf 26941189333009) (lf 26941189333009)) (node (lf 121509793800333) (lf 109963377180726) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324303) (lf 9002857866071852417044) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3691175943) (lf 13691805772) (lf 3691175943) (lf 3691175943)) (node (lf 12886278296) (lf 86869472083998) (lf 12886278296) (lf 12886278296)) (node (lf 102762089264516544363790356) (lf 116562057658446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332093) (lf 134151828045866) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 8781713131959281877052) (lf 2617319431)) (node (lf 319523) (lf 711652306021744664) (lf 319523) (lf 319523)) (node (lf 7084410014100092207262) (lf 426028) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510321741) (lf 6936741458422261956616) (lf 6510321741) (lf 6510321741))) (node (node (lf 24740957888517) (lf 3391835) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026184060971) (lf 139648178307096) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135754527527676485861384) (lf 927837188803641390) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927751) (lf 792721504877281294) (lf 7449927751) (lf 7449927751))) (node (node (lf 114908697043081) (lf 13087522846) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446912512144) (lf 954868679756480540) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 100949364644900102929432590) (lf 8265006138411358617658) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983726) (lf 792724804620124198) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 88520954929289) (lf 17046986878) (lf 88520954929289) (lf 88520954929289)) (node (lf 138001394393259) (lf 7527136360068471586846) (lf 138001394393259) (lf 138001394393259)) (node (lf 974919) (lf 14966390792) (lf 974919) (lf 974919)) (node (lf 140204310388927) (lf 104466221613116) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 22541666230281) (lf 3522871) (lf 22541666230281) (lf 22541666230281)) (node (lf 6715398561535624495238) (lf 9371657641756916432920) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953460897) (lf 1144016568389681196) (lf 12953460897) (lf 12953460897)) (node (lf 1827023) (lf 8560145008904202862600) (lf 1827023) (lf 1827023))) (node (node (lf 43433863667727) (lf 3211625) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585039) (lf 1008898681950502940) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443753096) (lf 1008908577555300404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 8560136005003482988558) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 82814444134824463330082835) (lf 107214866432052) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33538661834773) (lf 116556286296092) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523123217) (lf 9371954898024021098554) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724918087124272316468) (lf 846774597218435122) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3959660571) (lf 7084261372214724771856) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 9371954882630858309662) (lf 33539064504349) (lf 33539064504349)) (node (lf 2023575) (lf 104464342736958) (lf 2023575) (lf 2023575)) (node (lf 3482023) (lf 6494019617145101828134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187435657) (lf 3195205) (lf 110511187435657) (lf 110511187435657)) (node (lf 15637815465) (lf 83570937200664) (lf 15637815465) (lf 15637815465)) (node (lf 125908377215173) (lf 1144037459110920236) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 792721504743063564) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 6420178585566483398790) (lf 3408249) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 1008901980485435420) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 116556286296116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 97866467393556) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840616371454885892) (lf 878307492936286266) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282388631) (lf 837756396002181150) (lf 12282388631) (lf 12282388631)) (node (lf 123709085524113) (lf 139650862661696) (lf 123709085524113) (lf 123709085524113)) (node (lf 1144050111280365750) (lf 1071986464424575084) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10551960965571011592206) (lf 819734300642934800) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956079) (lf 100066832859176) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272265) (lf 950362887279837232) (lf 15101272265) (lf 15101272265)) (node (lf 3440913) (lf 8560090984400371990570) (lf 3440913) (lf 3440913)))))))
set_option maxRecDepth 524288 in
private def p32966 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17f42d7487990f621e248ac915114323d445051ad80c206e28d5c175036946a632e912aa34f1db482551a5883e0fac2305061868a41828d1c663086a413a8a3d095228d46862ca8638a28f10ac1e783d106a2451a8c6c3eb2319467e03081b2a333198c8cc519d8cc610848aa911b2337078c01045ed8bda15a43335199883a413a878c59121e120be43d882ea32f192c2be866ea32b18dc3d7485b9206216a8c9c1b5232323348c7c903102146363c887aea3170d84489885706e946263308429042e18dc3e15157832e10148c44825a2ae20928c4c5f10caa07848b28200a30f1e543c9869aa30b11347765183806a06148c0c017019d45fe2ca87930ea145f616b9018a2f719843cb84350f9145e6079854ca2ef16442d7517588f616aa8b9c5910b55234646988d0a2e31bfc882516f832617ac0da516d82ca0d528b5c1df07b607ca8b4c1f322cf206c407512583b2064c8928200a2cb41940da408f83264502046c08d000a023a8b1c78b22c319343d7515f8e661ce434d515d80c212ea8adc1752263162c89851598cc21e2c3e1501b868a406a8abc913119145563318421035a085a8a9c1e501ca085289cc5eb0b1644e242fc87b10bd4546468914f91a621da8a6c58b0bd6064c0bb81b5101a203c489890f104a22a4100860d0b41452e382829a9223244c4885149821a07c28a3c2950d35451621681ad209d450e12e838ca22310bc88851418cb60fd40f08200a27f0d141b444bf897e44f6454913b921e222a455c903115544e62d081b5226f22a4487880ea26b198420f87c2a26722a44878826a26316844558903103a07ca897c6c30f8144b6469882c9037243c40d512b8c9a19c2894c825122621ba893c1d920a244960f99123904a244c40c51218346413a859c65d2165447e24984baa23b17c4333511b83ca085a88cc64f08f616b288bc4f120dd42d605082f92169445636986d10bc1444e385873ea2231e5c887c77b0f854436874874b003e1a6a86ac2450da64352877c245072e0e242f086d321dd241e12383cd120e0a6a885c035019d442601a80c6902b234c40a51078d561ba2882c6ab0e35436612390d8a2071eec3944835906a1eec47d88ed0e514406367873ea1ff02ac31c50fd85c61c1414c40d18d621eba066c0cd000e0342297c6cf0e1614bc13350f5849243d287dc2eb0d9209dc86150f981fe01342f047e18b9617343f050f78f161eba87ac165217143ce3608728a1e319242d750ef80a6098a873c0a721cd43b62228396a1d718e4820850f019d43a6124874b06b1220e4638882a1cf0b9414d50e58d0a1a4c38d50e3819e148e28885230c7143860d790c8a1bf09cc132480b8142202a86ec453066d436e24d8020a1b3028414e50d78bf6178286ac05304c9424601c909091c323ec47050d383d607a401050d18ca61eba867c4230e7d4336349873e8fa71f4c00150cb85ee013c14d868b04cd432622283988427084c07f48f98e1a18e2424c7a90f42410240bd0bd0659123e2338521091d11e623186a90b3611e228ec51d0a1a18e23f1c90b10911f6e3f188168f6b1f6c47c47ad8f5a188c3da50c788ce123a862c0530bc1430e0278262a183097c130800f0d160a7a418c90b10611f5e3eb8834a17f1c043818638a17b20c44858844907720cc486883a90171c1414e47db8fb6202a41cc90b107142ee382871a8a5f003c14d45298a5e1884294488191f6220285cc74b06b542de38780ad053942d6385829aa16719242fc866ea163090402082cf04a142be3fd90ad92262092083c6b30f550416082800f020d39865f08a3901b23692726c74b0ecd39267268e49145a155c5184e4d945236042ad8d829c9315942af8d929c8b281453f806119dd390601f86bb04a138f671e8e411c920b547264e41857e0aec7304e3d9c7a39141648e40920f02b431c4905814e1c1414f47e18cba19ac3e086330a951bbe3778bcc8fbf241448387df0fc2223c40a84bd0b8206da855c8f5111d42a632e85ff0afe19ba377cb770db22f82376c6ef0d021bb2853c32114e1429618d8c60a14719742c885f90bc142861368e36a13f19742b784e90a9941c632f9070a13b08fc1208f80a137028406350998e161d0284bc70d053542563cd87990d35424e0f2802089bf037c4fe44d989be172c26c509188ce16a435a848e8e131c243838638a11f13bc31c87070aa5423648788a8a11719142cf908983e2421e455908592062072841c64103e2199c840c81b121e232a83fc3e5089541f627184fea0f713c42a950798bfe19742b9906f0c4219b2839c5ff0ae6125c837907309ba13bc83bc6c30e7d41d632f849709d215b42a650738cba15cc838c4970aa141be24b906d8cba15cc2a6506b8f2e1f12834c65d0af2192c33647458e160a7a3a1c7450d161d0a833c1b920cb2094489880ca0c720b44698916a0c3077c1ef83aea0bf1c3c31c43cd877a02ac14e43cb879a18dc1e5505d8d6e1bec395505b8352078c10e5059860a099a82bc6ad0dcd415638b90538e321a6a828c65b03b2411a827c1e7042d41361f8904b868a0dd2824c19702ee06da4aec5db0b9a020c26d495b8eca25744ad869aa08f0fec821460583aa01f41cb45b58b1616d430285a0a08b159c51c5043833a0802820c09f014618e2749c16506b138ce74980251c65) (ReplayFast.packedGroup 6 0x234c41047d591f61f523f5c8fb0fd522e648688b890ff243443f4809921a2022461c90d11cd026e47a809a808b23d4022489791ea225a421c8f51085200647a88008fcb240c3f248c192062402428c90310a1201648788049127243c449484f921e213a443c913110d057e489815e90c3244c430486d90da23ca45fc86d11c922164368884892b231c24a47f7918e1fda3f6c8c70fd921ae478886a8cff242c33f47d392161f4a45ec90b11d519fe46b867e9177236c33f48b991b219fa30dc8c50c3522de460861a916b230c30d4887917a186a402c8bf0c35171645c85c48fe322ec2e247e5916e17123eec8b50b891256443849482bf20140af409b8fe2026a022c7e50089000e3ee80028fab1f540014253847e094a938c19d0403196c100526f8be2199e32a866686ff005c1ad41698e9605a41bf8358a2eb17ec3279174a08f196c823447f8ca211fa897c661225d465e32e9196a487180c921511b8cc6446a8b6c24922d944ae330912a88f300b423c50e7848e439a861c245218542d612390b4920b091c48250b9849242e284bc247212d41ae330906aa0f7197c83d4745848e1d12243c467090d1236233848c8ea316543a843cd848e0f320b6c59702d90996122826484cf09141334297848e0a5a339c65d0ce519c632e86708cdf1974337466d8cba19b2131c24504c50986122826084bf091412f45b38b2216ca2d6c5910b5916c62c885b089e711ac279448988ce1222245c4670915153632f854c8ceb197433a44a388d2128a14fc247053d0a661238298853b091c14e429b848e0a6a2a7c65f0a9d152e32f854a8aa3197c2a845538cbe154a3e4c6610f911f0633087c08f8b19843e2435b84920d6a1aec24906b90d66124835886ab09241aa435784920d5a749c2491d25086e331821a842b198c10a504f8cc6413a10bc663042d086633182188f8719843e147c78cc21f1a8efc42d23bd45fe3ba917e9017091c40550fb848a43ea85bc247216d41a62ff9068a0b7198c82d421d8cc60872936c63d227149ae0f083ef249d49a624c85e0a4cf07fc30b853aa4cb125c2ba84dca323065c88ec5f10caa06e48c8911ca4c713a42955261805e021292fc68d0dd111fe2c8876508fd44be3bc912ea4bb1e2c887522b82ee48aa92dc65f092e17828a9c66322a549660cb9138911f223c47a8813036122a6454890f101e06c244cc8d3113144ee249907d097644ec449513da27a12e28e5c8a90b86243c40781b681d7472c3c240e581ca03ac0105257814a07b292ac1a32345492e8b481b0a477192c2b78524a243088c8a251118cba088c8904e4ba412392c630911117ce316c91d8c7b0bfe17e4925524f8cb6064c10052458c8a05d48b5523b97ce4444630924f1c96482462d878b0cc231ec534864d225619b4922923b0465492e5348c7724963192929c17518ed392e6308e4b0c02494c63d4e4b98c249541ed924f24a619845f38c8118f619348958223045a19b45c291f7068227bc2aa83f51c96112c834857310ea31ac63888f5017603644008124a4ab444462d52538fa23202928c16f03614916113857f170a4914632524f98c2493690f8c82a29f1e3c3c6869a911b240c446459f8b1605d48b590870b3d20b6416914f0895488e911844a904721ec411524b80ca492632281750362459c8b5524787aa1eba922c5f500ca064c0dc90652281490e0d1821f00fe0752425c8fb1095490640e918f036148fe1f687aea47b1e242039060a477443c1ce51798cc6125c2ba9178a4731c4c3d85237863e093479f510f8cc610ec8875235818a0082919c58b0b3d48c605d81f4a45f064c916c1730c8a48ae3ad9138a4531914913c175227148960318128a447206c43852218dfe46d2888d20d0cba48846419111072d392e5f391f70dda31944f786d900c6073472547ff911a240c3ff522198c2487e3e68c80a43b1b64632521b87aa07ca90cc4930979485e44d87faa3b7191c8ed5215845a42a2898c6452261484e0bc9130a42305e40f9520f86c60d840f9520da41231ea905c82910b60de2904d20919011f6600188c70fb148263e88c60a40f064c0da45af8b2219442d7520580be06e2624c9e901763122821c65b0826410a901c661222148060ea81a7072d47fe32d840f208547f640d87fc915f234c457480390f6200a8fdd18f0ffd226e489889aa3f31d4c3c251f7865227ba8a5c02f018d06ee123914a836306ec2dd81b0a3eb10448f151f38c9a46ee32e8223237547c630c860b03e547be8c78872a3db162c2f481790eb619142d051758b2245d28f5c0bb0ab6049288cc591223147a636c85f300c6124c2af84bc8b57194c3d5447f88fe16aa8f3c1d703e54796078823ca35717ac8d551e3849a0de2842d167036920460d986470176204484281f0a3c31d4c3d751df8cc606b40f3821ca3bb077c1ef817303e5476e05d81f0a3b313a431c51d7830200828eac81903e9474e0bc86450eb644c28e8c77b22b1473e3118625079d45163319144a39b19748dd51cba11a23fa8e4c07500da00828e3c6610f161dec21187c2a38b07848e1c375075e470642c8863921e218a8dfc58b08de16728dec02f0195215e4898856a377180433851b98e6646d28dbc4931167244c45985c4a36b1dd43bc869aa3671ebc3d891b18dfe46be358871a8b5f)) (q (ReplayFast.packedGroup 6 0x4df655985f11b594dee9ae914ea6f34dcc684535d8d5a4d729bbcabf1a7649646d95375832e49b29b9cd030f96342a9b8c19703694dbe2379232a6db064c5d6536b915e214a9b4c407234d205642e881503694d9e0cb9365868a101c3b99363a47a47041ba535394fe429466d418d831a31da966c173036906360c68a6893d3206c0fa418d98c206344f48aeea55f064c96692d093d317ac0ba8229046219144f78b8503b2064c87b87530c9a463462d89e925a2209c414881b231e07c40d980bb00c231ac8348c6493d3320c8e389e8831b4abc5344189831a00240c45339a15a4c72957d2af26a631ea966d08f10514abe5778c6102ea191464191c7189e065c64091390eb630fa8d9c78b07d6107c99c918ca2931e2c22a845b236645643d787b10e2e1ac48da5137800e021a87bc19303b217ac0ba8645226e168445388b1215a208c8a481fe9893221c40c4c478ea649ba4f4c1750c8a08a44f48b7d032e2e1c89c875b16f527a62f581750c9a191411881d9032627a487b8c5318921e2c6238061226e1d4c3d783d5249543de0c981d902ea19148529139101a203c3a990ad1036463497081f318be0f5487b49e982ea19144f489f32272203c3c592ae98971d4c89c4c49832607642ff866d189215cc0f892cd18954abe3a9881b255d4b3606c9288a267080489985a09893312432590690cda311c2aa856f00c2312c24992cca6c302ec058847526bf221400148db814e236a4f4d0a513d14d7635587aca6b71c2c17c829aa6b34ad429f53578c4219b2726c6b11c9930ce8c781b2986330c43e58c32a6ab028414d53538f9632029a8c85710194d3e0259260a69b11ac31c534b81be07fa254c4a90f094d0620a9340a69318f433353478ea646328d9c78b08aa116c8d987c4a68b177c10e5343881e4d0606b8204a67f029c14d533d8812080a99dc19302ee06d489c880d0c1a42b482146e58dc61b9434d53398f621ac48ac92210f894cde3588766a66b1f2c62148bb9176220c23a5333a0c64b42998c797079d4b7e06c92df0a794cbe30b8502a65b0364090532b81b207fa968c1e125a14ca602f9190a64f1cdc398869aa64b45dc8b987ab03064c8e359848aa3c30f548f0532188de05e4486531f82f244f2989c7c10f861c741f793130a7d4c760ec9042a637226c29d531983b2080298bc4a30bc14a1e2ce92870a094c56321907d250e1672741c46f1d054c4e451882f04054c4640c90ad11364b9697281fea61f42b4101504f87de413a986c09d018d4c2e3cb87c8a613176c26e53078d8e415a982c4970a954c0e82a914f0f554c060ec81f2a5ff0bfc84c52fd89c6221a97dc5cd0bbe075297cc49322194bde24686b30a554bd610e92f381ee03ec010487b809e21ea82cc49320b1479e1ea91e6a5e3209433352ef8f0e4bb638987aaa5d70d443a848cf9142233a974c5a1211a4b9e4658666a5cb170429d52e38ab2443291cd2390a054b8620281e124e14b7e30b81fea5bb193496252db903607c296cc06103614b5e3c887b0a5ab176c2a952ad81764ab2969c43b042d12fe2378643097e48ca8c9d1930ccd4b46206924ea59f00dc24552cd832603640d992cba31e4a7a964c09d01954b1e2ef8216a26f44dc2d052c58bfe19c2961c46d02de16b294ec5f50ea616cc236929d09754b063bd843b0f914afe28192bd912e207a82cc0d920b14aee21a92b98f2e1f0a95bc7c30f820fbc38e82050a7a4ad6450882aa567149401b848ca563027401b80c6a55f491c0f952ad8c8e206c44981f12557185c27f52a9a0aa13ac292429385260f4203dc07b0902135a953c5c5215612f2952c1e704394a8e0188086a543005c0c2529f9052227c82c529d8b8206e22a3c7090a8e13ca94dc4970a994a662768526a52f065c0dc5295892614ea949c03309114a468458086a51f00dc067528d8f4218e2945d0ad03fd4a2689181fea50f225c456513d8c8611bc89e9232922f22d448b52858bf246a2941c1a900414a062559232a4ff1ad4245527d89d2152a93dc64d0ce549e630b853aa4ef0cc40ab5275835205b2939c7090e8149be38987aca4cf1e2c3e250df8c8e05d486f47d98fb222ea909c77b0f8547de32691f58bfe19b289bd1370365467605080cea2b719242fc866c900f1f4c403514d8e160a72892c78b0f8144362718538a207190493750fd8072122a86fc46f219748cc45887db23554306325866ca14b065c8d550a18c8a49bc466908fa31e46aa845c031006616b2841c49709ad13f627e85391136224282cc65724cd412637f871a9c831914909495b835a4672489c65b2249243e322915a8fbf17d43ef490d8b16422a485c6552105240e3b1895a92031dcc8fa48fb8cb6453247ac249221923ce35b910291e3197c84748eb8bd64122473c32323ed17b632a85ec91cb091c86048db848e432a46cc24721f9235e12290de8a5f091c29748d384d64282463c321214923161378e408407196c101487b848a41621a6c24306990d2e121834a84a308fc1284255847e0952147c241051d0a46120829088eb118c23a447788c611da2d1c58b0b4514ee32b853a8b43162c2d0459d8b161672103c65b040d07fe32d81fe840b196c10247bd8cb21ef229fc6570a7d14e632b85388a7b195c29e486990f621a242ac87b10a922d646988b49043) (ReplayFast.packedGroup 6 0x116c22a819f046207640ff81f10eae27fc98e864d11d6281a3abc10d021e38743c182831e29067e1188229033e29fc67f8b1726a62e7c502892d0c8a05d4406880f03b242b440d81ff03e2036408880bb021e33e467a856f1e25067e1148445116a1934475819f16be2ca45268b6d15ae4e9c2f58773082606d499d8f19231620320cfc92b125a24a43c8819f0c8a46ac407881b23ba345c3ab8d64833f34bc6da8bd71aae104c0cf4929925a1ebc3a9892f1a5e36d44948bd6925f191489c492d832e4db2495ca8714ba2b04494c4131e3224661f4818c91d745643c587750f5e4cdc3d848b5916a2d7c0bb8a4c916b05cc0bc8ab28b4706ac941409394262da41c783951426024c2d188b511d64b742f581750c8a168445887db24b2348496c8a1091d70e3c1ca8a13012622d42f581750b4619142d088b10fb6481c453858b19f623ac5f08d491a72065c32b8dbd1b1a1dcc8db48eba4f615dc6d248b5942636c2457c57724f5168e50985a31b6121a607882188b470e3c1ca93931426168c04948658c964e722d1c1750c8a1d4c32691a9258a46342e685cf2382168c69e8d211a2e336c0ef83df249621a4030840b081a284464f931f1759168e3a98d090c9a46a42e691c10b9e46340ba85a31aca0f7c1a2886510d3461477748659aca0fbc2028be5042e078c9cc45a3a352173c326918d258a05d432287570b460fbc20382171a8e075c31b88650f5e207490d45a3832e4b142f5858b033e351c2d190df1a99168e9628d470ee6065c339856f0b463542432c7730cb2065c2f5858b231e22ac3f2928111d5067e3b9819e8eaf1dcc0cb938903322ee40cfc34526c506660ba85eb03b24592049cab3149a2a1c04993b1149a29fc55981790c8a24ac497864d235246cc2e785e3158246642d08a5d2672229a049ca7f150e2a541a283df03be05e4322858b125224b445787530eae1d7432691a9258a17342f18aa723822b0432c8773247a1e24203886910ca219c45a89191162216c41087bd24660dcc1ba81f70d821be42388199033e024c3ec48af952a0d141ef81790c8a0da442988af0b42178c8d44a13872a0e3c6258a1327562e9455881790eb647b4458885515260f7c1b4834515092e961ca8a13174a46a42e7919914b52e96509839515624eac62591ed114e42b41ca8a13071e2e94542931d157d4ed62bb8672a76717a42f98aa0a7631d4c9d7c64d23194eb68cc85cf23514eae50993a1872a292a5d2c797083e1f0c2e691a89427284c5d28b5ca3831e2c9d04ba5871e312c509875b02ee2e945b58d4923814e9e0cb8193158d47062fb8b2715aa1db40cb865b036e2d2c962863b22712e96326876b0cb217dc9628b271696065c0db4a13974a284c625838f1a9234b46d981972352173c8cc91c11aa94c7e212918981e2086a6a4d2c70ce217342e79188974b284c5ea81d90bee312c0b99207101a42b492783ef14260e3c8d485cd22b234b498e8db29427312c0b985f7071e47b445887db1426481c8528baa9427312c1c78d49094a47b445887db0eb605cc2fb864d0ce619c42e685cf231246645098ba5032e4e6c0db86590cae28ec2bb8da6974b47b445888230fb6229c322875b0b162e945078d3b1a2a15f42bb865903be1e2469192fd1a4d284e2aa84a523da22c441187db0eb617dc2df876d0ed61e045d28a13263e15f46914d49989605cc1c7864d23da22c442a88a710c21d6c96286710b9a173c8c491991a3e4e9c6a493a9868a0f7c1b453a7a47a3512963c6250c4610a49638d0f88521f0a5d2c64502e643dc0d891dd00c2343c8cc8ba4a3834da48e0923ca74b109410d53a38cae46da44ad07d262a2254953c88d09731e0c25c4cfb8bfe15fc33a4c4b98962c52678c65709264a9a625c64d19fa4e4c1ca838f2746336453e86452352173432692c50ce6065c0ba8c4b19e2429489c880f19c21e0c40d81df1dea07c413f82831dd2046470c4cf182ea19142f4858b19e2342c67d87830b4133ee0cb876d274e229a678c1970eda15542f4858b274a48cc45388ad21564e9c6788a07097215dc2498cfaa74f19644598ced1406124c2bb8cf6a74b33b4501846f0afa33ca075c5e901d61682625c1750c8a1e2c8ac844d18961eba9d1d18d0ea6336453e92278c8a065c91353a18f5e4e7e2269158a73b15f4339539b8bee018494b539986aa3baa9c8c19d27212176896885ca72f037c9ac5395973e29fc9c18e4520ce4b829acd359040d4a1e321846f250d4e4e1ca8188a72310148d35165833a4594938538fa6d60da29c6cd53068a34aa9c5c5cf0ce14e26203841317714e1e9c38fa31d160a9c7c75387a70e3a241568f92a70f0a8c1508e8ea70b1a343b35381880a3d8268ccc9319c20a2461f4cd79a561d6c66b4a5f8bde4e0247fcd5309531f2c6ac41b78b1612a445388b1211a22cc3ed88ff036e12bc3c24a5994be1f2c52c4a9795221f2c54b4a8995061f2c54448fd9a261f2c68c485f8326459492745b58f1a1ec22d1c65909261fc442f837509570d146b044a98b1616d42d184ab036e20343ed88b3121212a2255c4ab096a22cc47e8784a70706740cb8a5ca70317a42fb8aaea6ff190c2d044c3899e130c2f046c58d8e1b142f0537d8c7a168289fc3dd227d2a8e9bf937d0bde17dc2f98aa2a6ff17942f585e71545))) (q (q (ReplayFast.packedGroup 6 0xd9e592817703261d6c89c8a5f0c764cec5b38935126646ca0cfc093072a0e3c0cf81d906ce297c3ab892f123222d40ce885302e606d48b2880f082642348f68dae90a7067455d8aaf0c8a05e4429492f916a067452e8a91245a354a48cc41f0eae0d9c0cf8093072a0e3c1f588eb0c76297c0ec88b512322abc3ad8e4107d2299a48cc19d03b205cc0da880f103642340f991ed07d231d245aca831a56335c0c98173125d1d5e1ca83670eae067c45a809314be07645588e4107d229a247ec359002e0a6a45ac75b15611d5e0cf8641072a024c1b38a5f03b2064c0b981b5101e206c84681f323da290a1b3c19f03b20e541c788b506ce19043ab8a871a5e064c2f88aa7036a49b468b880f231e1d4c8c6881b211a233432981f12466440c27d8d248eaf0e540cf81fb27060d9c32088b503b24e4c3ab88fd0be206d44078a531036486a47ec757072a067c0fd938306ce190445a81d9156617944298ac10f16246441388fd1036423455581f30b42194c8f04919872a4b848ff8a9514e60cbc8d24757872a1d5c55e48fd8bca190441390ad1036423446481f1246613ec333485383b21dcc209931d104e20a440d908d10b6168490783748eaf067c0fd839527060d9c32088b503b211142f881b5101e206c48c81f286cf024c6db419f81260e541c7819f116a1d5c52883d508b6113447e8bdd1a6a36b432285eb07d631f46ae834514ae1d4c1b381df135e26c4426885310c2208491e81f71b7603048ac878b258e1f146cc87790eea1eac52cc6ff20a5295e2d0936b227d23f6528844d08b2116c3ab8395033e22d49c9838f0be20f547748ab507d6295c50888fd1435295e52b818f032e24b498f911b18a2345c64f829705123b9a52bcee90be2190455381b517723174407918f103623340fc9103015e0a8c158855502aa3b9c77b80f1120929460cf8be10eae024c0cf8395116a294452b82251b6e065c2f892cd231e23348818aa71ac241146d88d9b125e194c9a34a57a726067c1ca88b514a73bb41f48c8094a30e3c9c98093033e0e5445a87571a6a34bc2f28a5107d23142528ceed08be08947878ab514211d5e0cf875690ab179432285670176199c48588cb0c2e224c8468503188e16823abc395157912a605b9360833f0e540498a5f071e067c3ab84a90852107c42a8bd317662e9c47ec197154d215632291ed11621f6c41191dd214a2e82254c38f072a024c0cf875708aa113452f939311fa1074254864523da215445887db104647748528d12895312a46958acd1aa512a60b98eed07be12a247ec09311fa2f643e58bd291fb0e3c1ca8093033e1d5c22a91ed11621f6c42a90a5175121568f688b10fb6429447e475794a21d5c20e8a588eaf1d5c3ad91ed02f22a244588a9710aa4ea2528c429083e295c5288a53169f1d6c8f6817907be0d149c74b318dbe01a447fc7ed11c5067e0cf83d5071e0e549c9809308b6116447f8a3582f21d6c8f68a0d916221541b548fda3da22c441181790c8a1d6c49791dd0f96063c47e9199175d23fe5068a350eae297c56683eb11fd2b360cb8aa726ca36ba553c1730c82271a506c3d514be45641f5877506ae2ac40b98a0d271a3baa506c1730f161f148ac85df1dde3ba47758ab5154e2e9c5068d1122364c7c1d487451dcd2a9e1a28d54938f42148ee419f938e067c1ca8ab0833f024c4e38dab071e0e54049819f138e05cc52f8641154e23ac3298acc963f15142c24acd9a5a36540cb856723252a9e4e38acd154d2b5e05091bc959b28cc1128bd4956b190455a81b1023e0464333908103f12ad6320880f231e206c46681f9023a440a553c9c7033e4e4c1ca8aa702e63bb4521c3e918ed271e9c9838f138e290c9c9839502f211140c683e91e01271e0cf839501264e4c3ad864502f22a9c8f6908d1196111447591590b9a176c3b4877501d6271c48c8f1e938f1b543298a5f0ece1ad455b934914b62aa42aa8563044a159c26a89c6954f296c96388ea948747b445887db214a05e477683e9189d067e1ca8093071e067c51a875b02f2191469987cb26ed28d669587cb1a61067e1ca8093033d281e3e58abe833f297c0cf8197259a203c84691ed1b661f2c6d54757955e1f2c55a419f957e1f2c55b4093a7260e541c7809308be116c22a8229033e1d5c5038a351756296c2fb8197259a203c84691ed17a928d64ff819f146a2a1451fc5f7032605cc0da880f211a47b46964a35833e28d40ec8445147e4c74413908d23da2ac251fcab50bd21d6c0bc8919226128d60ce81d9046211142fb92cd02e645944078413103642348f68a35031a0fa405c81ee940f1d5c1c783952726024c22f845b08aa067c1148a07148628fc5688ac715b217dc9d3875b02ee1db432c9139036e190c56590691599290e32d8aa71646290c59585e90eb605dc9d3876b227206dc3218b1f20d22c82553ca5d15ae2a9c5254ad78ea61d6c9d78b30954f17dc0ce876d0cb62d740bb933b227206dc3218b4f20d22d5252ed39110ba4b823abc7571629284e3c883ce8eaf0e543ab8a7c925318cc3e24757871e024c11489290eae33f2503c09308aa116c4ffc64d11d524ae0f483589253065c0c98b988eaf05d4322838f072a4e4c049845f08b611540cf85f7045206d489c880d101e42b440d8b9d071e0e549c9809308be) (ReplayFast.packedGroup 6 0xd141f583d522b2177c1ca86411526065c0b992cd101e206c0f9930103ae085c5db4eb99d720fac62d4ee784de3e0a75cd1c71b6a313c1a28c3e9c9b100c1268f42975b07d48fe8124973f3d541b78f3e8957471c1f584ab1b692ca658b8b37068a2ca2255cd390956342240acb9f102a2eb270ecd051aba0d1469a485983c24e4420288589bbf3e447dd82ab1d19376e0cb8aa78be22a9a6dad1c707d62d7c7954dad9f223eec1528fa09aa7005c0c547e78ef2177c2e6878b048a09841328733000a004400a804b236a07540c586510fcd34f669e82bb059a3f9a69ed00d05723fb205ac5cd1506335c8da8015016934c68208a67018d34ae2e68acd22e61acc66b4d218bd2474a688cc5d18a24e045c34cf58dfe148c06381ed19df2f6410d4cd7803a007c8da4bd9a63e03cc3a04ba78eb603aa559c03503152a0e005800d236925ae7468f9105463e8242cc85910c60eaa43dc647018207da0fcc6cf10f507be0f7860d03f1202626a828309ad02d60c2802108ce16b204dc09b016a2e723f3c7650f5502d65d38d0300860e544b180b5003e003423389690f9625ac21491590ca2173433bc1850b5902d605a8d0889cb14f43048666816b2e9c68187cb016a10a468540b5974e0e3c0218cd926f219448ac878b0b9a1f1405a86ff236a06663b286b322e502d63c587c50ca202d48d9915903321ec48da845b0e661c2c68c8c9308063d32257ceb90f063aca0d4c2891e9906663b2819881f317740d481ab01f21532256c42901c903e607c802086ef00dc964434780c22aca146c0a10191090e47186de82ff1a3c34a874081bb099c3bc86cf0f91026e04d8ba726f1026e25684af008619441bb8d09174e340c134809b016b25944b191b319c1026e31f819d0eda17bc2cc9157080a0784970816f105220ac85688c1231e216c46481b904860de41ba8667004e00fc1a385670ac601a43f387e90fde20c440488bf02fe2a0c3a987850d76231436f86770fa6037414680b509ca026a257c39514f912b61ca8a7d174e340c021865106ee0674684876d12ca258c67991b319c2455c20292e102de20a485688c9095a2a5c67644ad8bde463c0dc88c10ca2258c4b291b30f16195425687b10f5e1c6438b87530ec645248da869b0f0a1f0439c84af1a320a646ed87e4895b463c0dc865508b611346ef8b150fca12b48814377871e3362121c23f04860dda5d7c3cb079e07ac14d4ba780860e541c786490bf22e8422a82290462456c2aa8ba714fe336c58b8b9f125a28140ec8bd920d215cc5d78cf519f211b406c85ad03fe05bc5e94bd9940a2e7c53f8cef1c8a17d40dc9395101a338c856889b2686410c82c8c951a1a2f5c67c4baf83b21554834857319ea33e405d864709c613fc06c928b11212e9e5d08229173a2e9c1c7839500862e8411886490bf22ebc0b785ad08da33648ad845517b2280c414918f104e224c0ce8cd719da17cc8d68a7c989720ac45088290cb6312a66bc55520d215cc6798b1519ee02ec323907c97b3410c5ec4baf974208c41148455072a0e3c5d74c4b81b2124c3f28c478c2214ea5d7ccd9175e2e7453e819d0bee06d440690ad174e2f66970819d23fe07fc5ec80d914052f666708d0b192633dc5ebc73b20d52ebe5ce8baf14f92f4e41380bb0c8e4b6a5d7c4130bee45945d3c1d916292e962fb81b497434a140214acda2e62b348bb4b9988b619c25afc3570e9e1d343e14b5b83ce08d2592d17722e60594566c03903092aee311862507a12ad63289176956702ec2b28120955f161c54b8584955718d410e4a978bf6446254ac5910ca22a463c8863895130b0c7a24a878d161b9a541c651238217348bb4a67806a00dc2d640e5916a039252fc6ab050903960728a57916a086c10c81ab2125294e8da87c681db039c076802094a302740814a49a30e24be3e191b90f89067e3cb91348087067c1ca804314f92466112841d08c1225623784930c7a22523f9c6330a491d6623690ca8127079c10c40438086024c0cf8d02894f10a49b94043833e3424021819f19f90d9e46691028087067c1c7804319b106663c58a490f59010e0cf83670eb2246458a802b832e1db431e858b0be219540ba90a503b20664406880f231e103c85688b31036423446681ff03e248cc9a48535008602440158111094e13ec071847510fe1fca48cc92f1232067c5ce4919833e18f4214891902ea4294407881b14a2116c11288eb0ca6280c42a8cf294a31e2c68785df08524b1c10b91e711d529263d5845b258d03be24f80ef0a9924be0cf809326f10d9e1b381751233067c58a4367833e0e3c9ba8cd8833f0d9c48c892f0eb618f4524817724b20e3c0cf8b269493067c9d04a438d261d9a499cf2b1dca0d7c796492f833e2d7248cc19f16d122d60f181a9042d214e329918c902b0d145dc4367833e024c1b38b648eaf078c93a4367833e024c1ca8a49033e024c9c98395071e0d9c40a8b5b0eb605dc3c883eb164a2b4c0cb841d03ce44e41e7863b0eae463240acb5b02ee297c40a8853036a203442b8b2516ce4da45994853832e2c9240ac75b02ee214c1f7842917522ed40cb8815234d214e0bb9159164a2ccc3ba8197068a0d5c89c8eeb0c76116c47543678126067c1c78367164a2974599436781260e3c1ca819f06ce2d6a3abce4d0f61)) (q (ReplayFast.packedGroup 6 0x4d7405a87790eea176c3e291c708c2010c481826504c20044025873b229219343298abb06ba3c642c284dd180f39247db4bd9825e05142a647338ef20984132873300252cbe1368fa2814b082405280fe929f091c385894f053927ae4f58ae701763152594c51b01992a0e1738baf1b6926260f68638838b07140424013802600548da495f9f4a3f3c1578fbe929f006c8da42b58bca4ba205ac0b5129e0d1415a91c7189d253e15a8c3e816b06a41a180b5239e0ad462d49418442085a481c2f904c123ae1ef8e40908702ec09440b5868606a48ac85cd0f161f1447587b10dfe210c123896908ce16b405a89671b6902d60d4915908c2071c05a4843868606a41e591590f161f143d886ff0b9a23ac0838cd70f5e1de42e985df238e19844218969016a005400d846b0c7207b4110846104360e5446b82f3120626241a2897492071de4481895f129e39344a0484392c606a48e38343079625c41a28988856b0d0c0d491590ef2176c2e985df0b9a1e2c3e2866112ce0ad447587b1020e1bfc5418cd7165e210c50b83330e361d042b884e90c72153409a8bd924ad285e2309387044a41040f690e290871e2c3e281a9142e0ad41a189671e2a2ca45008b2f2002471c4218969048a3f8c1b7897090871e2c3e281a9142e0ad41a189671e2a2ca45008b2f270e471c4ba9001068a210c1b7894f05da3f8a597c78b0f8a06a43d886ff048e0a7400d896896530e8c1d38e911f2a0ab46da8fa4961f15bc3364a178686259c15a8988941708bc8d44989930a261c4b449799312030405c8a16902b05e442a42b592f2205432882b50686259c6708b35146a35524ebd35d0dd125e640a834312ce25e4670498b82ea21524c4c9d7017a2cba4bcc3e91669205632986510686259c0d49159238e20542308f1900860e6c0e68f1512f20f741d183e113a62c3c56d80bd064a3aa24bcc6530c9a176c2e6878b0f8a4e1c123870b053a3bdc00d873b236a16149ae84dd1c923f0a40ac6530c9a0d0c4b381a90f161f148e38db5102a3c544bc89890e760bcc176858513162804800836f1fc528061d48fbe931728041d48ead1db6262c8144a019d423b44801898b940204444ea498992f226241a2898b1d4228044ea80bd1641280606080b91415262e1d482891d5a2bdc0608c98931325e44c483a905123ab457a80c1191926268008ea11312030405c8a0093132bd42018b0692f30f741d183e1074e274c58780bd1d4520563c587c50686259c6da81a922b21de48e383350666098440a83451926100c14488431fca0f841268ada9087100c1449000902b194c4218b07190e33541f080c11029210e1ee8c9d05123e4a40ac28920023a847f1812f05b23b4215ac34312ce06a48e3881519b625dc68b897907ba25a459486510c9a194c0ef8d2f1a6a34940bc80c110aa21ec508881f1e32210c18a8333193e0a2415a48158686259c0d491590ef2471c40a83451312262c59b83e912d2194432686531aae38746a6817910aa286c78c83350666301c1308ca9049a3e1a78cc46104563c4e021839a92d306a48ac85cd0f161f1447587b1020e48824b3c1a922b217343c587c5079e0f2c8e781eb048e1c2c47591b3053602d423382e70b5a071c8d24815868606a44b48967102a473c8d94815962e06a48ac87790f161f148e38ce307c220546da8f13140a02e478a8ea107523ab278ac1a922b2174c2e6878b0cc203343298d3111d53c4e19a833317f23254130824d08060a247f2481599c60f8423088151dd7026c1cd481599c6077c110822b045e20545028e1d25c202e432089e993d2209a75ccc41068a3172695c70b21b12e2e2028403171502d62e6878b0ca2041c05a41a988b606a25cfd0412211041e3288765020e45ca05acd2b003602d23f3d08103e912ae40d92e68353471c5cf8cd908b2471c3c587c522b212ac5cf83d503521bfc3d287a90b9a25c44ba91b50d6645cc7898f1e8353471c3c587c522b2174c1f584ab1d722e7c0d4839b1dd60f543f38f150f561d4c4b889751e3e1d948da8733193a3c6468a4f1f964e34b48f6817914193c6675c82891f1e3e541608f809e2b471c8ac878b0f8a174c1f584ab1d722e7c77586510f4e3c4c7cf8fdd054a3ec2775c78b0cc21c2c86c8d190ca21ea43d38eeb1e271d6c6964eeb9d3a3f741588fb09b6b0b9c77b4d19a16e1c2c1e6863883532e7c75c915907d61e2c3e291c71a3206a41ca804312e225d469586ff0e163d547a682a51ee506a61978ef71a2a06a464e4d19a38e45645cf8db507d61e2c3e28395008625c44ba8d151a560ea43858f26973f3bac04d8eeb1b6a45641f587790f161f148e38b9f04c23bdc789836f1a323e02789c78b0f8a0fac5cf8ef71dd63e541f58d1899bf32441448cde9def1c2c14c4b9f9dd63ae46da915907d61e2c3e291c70bbe2fdc6708459173e2e742028f2e973f086c98f81f914060c945cf4eef9f4a09b47e64eeb9dd636d41a2915907d617348d48d5a9dd736d41f58eeb1ddd34ae328878b236a1d9469587aa9ddf0d1459a4eeb9b6a0d1475c91590b9a46a41f587790eea176c3c587c5238e3bac777845907363cbc794836f064a3c9412281f904c209943f3873b0e6600540258a59220e1c6c3598a1902ae136c2c04eef9dd636d41a283eb18093bae25585ef1b6a) (q (ReplayFast.packedGroup 6 0x1334293500d8f9635e27ffc7cb17c13ff66678cc71e871f2c6664dc39e86370a7fcc0a103750cae020832a918b08fc4624fef827a4d3a7f3c68b05353f86123829d0d2a00827eec00b019d3f4e05082969f9b0e0436482609f73370c6f682ad1be5308e3e78c229f3f07849274f9180fa08da7b9c6eb1eab1a2c38d4f439be60acc6fc4f1f95e61f345784f198a6e28c278ac04b0d9e0992773c4d101112d065a08b450f962d1a754c6c904c93a8e02580470619350e02582649797198c5c68bcb082a102c5d84bcb8cc2198c5e584091a8539465b58b630f962da26f2c6cf04c136fe16f87bb199d2eee027825e971b2eec5c64cad9bda37941358dbe972f32b406c89f4971b19843318b97195610045c64b978cc2198c1fa83f7172d390602582629c57012c12f4e1d8d92098a6fbcded1bca09b46fb4cb3a0c61ef2651c6610cc6328c5c7840d1965377e01f8d109777198433183ff07fa0fcc5dd4253807e094a6abc0d701b62f426a6c6fb051d34f635b86de9a4b010416e8d118d82094267ac65f0cc21d0a677c1d90c8207c266dc5611835335e2f2934899ab1b7c45fc8bf106d0dce36790c286e30dcc2e18370990f029c17b829a983f014c027854c98331c148734bf985fe0a6a195c2c3065642f41284479804e12cc23c8bd980d22a8e44287ee90d310944344a178c0208b48cb49e78926157429d4869844a21a24b4c0fd23bd0e2e2ef87c10f861b3c181838b04cd259e017812b2591253e4a78d810aba364a4a7c5590ac6360a4a4c55b2659251e2d0908723b523f62f3928691eb013c06e48258b6e1704333882504011cce0d68421044a086a0d4c76d0db21e1205ac13b0292149a015d1590eea06a405a87ad0e6600ac343878b19aa1ec21e3c2e7053502d605a8653078d02d605a83c78e6600ac34a86870e3502d63c586610e6600ac23591590ba618e434387c5016a253c1e38966816b1e2c0d486610e6600ac23591590ba618e43d7800d0d2a007c00d86870ef2177c3e291c7016a23f447a83cb19e923f6063822503da23d41e540b58f1606a4399802b22b21ebc34a8687016a1de48e388fd11ea353247ec733129200aa44ac6510ca6431a40ac247048a092469e8ffd1fc20b047fc47338e66251c12381a904920f2c34b801d0016006434480b522b21de42e985df0f161f143308d4d102a1ec438d8a17028233d240ac00b0032194c0674733848e092405a81a9056a35344a342b580160064063402b8f1606a466b8a830f8a25a447e84612292193439d91590ef22f6402189d709aa0ad42c0802b238e3c647248fd2856b176c2e682b489ab1acc35a87ac805706a447e846112d24524326878b0f8a1cec66b8a8322b21de45ec804313ae176c2e6802b056b136c26a81490b0900ae0d488fd08c225a48a4864d0f161f1439d8cd715061a745ec8043238e205415a822b044a2a8c3778c070e662d2c6c38aa51a3e00ac6c447338db22b846108c1b183a305c060856311290ad63c581a919ae2a0c47e84612292193431d8bd900861ccc8e3839b008607345d78bf7183a1d6c15a4815835223f423091490c9a1e2c66b8a8317b2010c39991c71e320e6c0e68baf17f2279c5718c191846205460f4baf99b609b41388e2a92d31e2c0d48cd70d0645643bc88fd17b2010c4eb8969190e1ebc3d686b3175d336e7738e2e975f06a4021846122b2176c2e691c7175d321e3c581a90d06010c23091590bb617348e386b10d6a1ec45d7cf190736073426d81a922b21dd43c587c5238e3c5466d8c07175e3bdc9c34c559f8a3eac1508f98985b3f144ffce97055a3eaa4b4cbd911fa06a48e389691e32194c4ff4bd98ca225a24ffc1a911fa010c23080b522b21dd42ed85cd0f161f148e3896913fe0e6c0e68c2d17b21eb2616c6ff19b63ee25ecc78b0f8a1e8c3b386b50d06136c66d8589239e407c8118e51204a3bdc62a84b318c90ad64f28ae11842307460b856702f20ad247ec78b0352335c54188fd17b12a0e32987190f6123f63998cd711fa1e2c8ac85cd020e06a49ae8683016a1de43ba85df0f8a471c19a8333190e2f9c3a08cef12d20e6c66d91cf15063444616921d00fe4992616cfff1fde407c81083a5059a30b266dc35906ae005c14d8aba980f2f9c90e8c8097b3335c5ec81a90f1645642e6810726ba02d42ed87c513fe336c35a8c0699b71e2c8ac85cd020e06a44ff935d016a176c3e287ad0d66301e692873b0b0a13546034bd997b206a48ac8775238e25a455d835697b3335c3c591590b9a041c3e282e71a4929662a6874091fb335c34181a922b21de43ba85db0f161f1466d8a590d621ebc31088fd17b2033247ec78b0352336c35887af0d0623f455d80b5238e2d7c6a6cf911f660a9c7464d2f9f860a9c74a48fd8f1606a48ac87750f8a471c47e4d2580860cea66dc683016a06a48ac87750f161f148e387b10c42336c69288fd95060b9c47e4d2595762d7c6ef4cdba2b21de42ed878b0f8a3c545ecc33317b21d0266bc1a922b21dd43c587c5236a1bfc3d887ad19ab19443b34c999f8e3a3c1558f92991b3a641538f9a990f1114115818c98ab3ffc15490268e6706a48ac878b0f8a471c62a86830dfe1ccc3d88651008531568ac91b50f1645642e681070f8a471c3bc8c5505da010c1304c558f1645642e681070352) (ReplayFast.packedGroup 6 0x4e5e24981e1272d50c624e85e0a85f0fa443d5063a0c6081aa16c8950f550a4e8698293004150ae1f08c60a28710ac8a152a982ea168200ec00b003a0612372d041019d1b8e329857b010245d423d876309b21b8c95486e4a18f15746b74c118d66431a605cc0b0f963042a14d12f0dce415c3d548fb8eb623ea93fc86d106d2a3e2d6927f22ed2a365478a8c81cf039c820814ea5db1d4c9765427833a0fec10254258c06060c01d54238866508689585cd22b1507e0ec817310bd4bae3b192eaa83b09ac6ef541ba15a450293bc08124ed506658c817716c1505e124824707951f263b187c8a7fb0f9c9fe541581de434aa09c82310f55046249855709752d1e219906a963b2d1c9018b1ca3c7067420791e2a417067420791ff049a482aa07c8a3105e07faa06d167240d502e38283cca813064c83381fea80f011c0105405817611bc48652f7a5ee149aa01c60903e950062be90b2a7ff19fc47b53fd8c8e03040fa53c3a786080a9fdc77b251710e43e148e791ce4a2c4f253f9817207d29fbc3fd07f62bda9fac04f01fd1676237859d25f100ee240908b14ce00ea97cc55725f11f268af87c8a57b429c4e54d1189c64af427f47d7807e1f5c68853f39b021b6460b53f18642280a9f7d0d30c714c3e987886ea6eb15f49ba53ed84ae0e7a988c0d909c64c440fa53eb8fce2b829f4c82311454f9e36c8c1ca7cb17a43ad93e4a57f02ec95f9184a7cb07640bc83e522614ec61fd8d148b3b4ec42ce53e388de16729f0c4e327a14f7e2b98d668b3b17a4321859ca4d31df493453d981b2138c9ec53dd8ef610bc98553db8bfe4ef29ecc205256a4f429ebc70f09e54f562ad907ca7a70c840924287850e0ec29e8c55b0a754f3e2e987c0a79b1a043a050f18bf243c29e5c5ff092e15cc26b50db88d2436a9e4c79107a20a5438d53c78ff604928aec56522b94f162b98d6e8f931dec21c87c8a78742bc09253bf8cb64efa9e0c77b0f814efe27180d90ab64a1c0ff85bd100a209a9dec5730cd91b9e35586e6a777331c18c8c7aa773331c18e8c20a76f1d948bb53b38aea41c29d8c8a1115922de45088b6a75f0ff41fa8ca4a757445413253a98d1e1a643bf9256a7431a1c34786e6a73b1b143734baf8d1e11a434a846b175d1a2634486910dd11ece52187b294c7011c07f49c994c6018c4e44f7788de3dda547c46f151d4e6626a8486a3f744bc4eb4127a3f6049a9cac6830d161ba29c9c4d10dd94e3e04e80fea71b1a2434b871aa717097c130805122294e262fc90f124fe1862245c4c72116122a9bfc0ad053d4dde85b86388a0b1c1414e45018a0218242824d139a2610342028d369a27357c2098d12a63f107c98f8670a6eb15dc279536f81b214ea909c42324254db62f485f715614dae35a8037218d4da60c9932aa6c71dec3e345c98b9218e29b0c6b10d6616ca9a9c70505314d263c587b0a1af197c24b90d6a68f1c4c47e4465814e0c42121c46504854d0e20f906a881310247cf533b8b7a14ea1a8c3510ecd4cde4b8897500414cb606c9312a63f173495c5301892e03a2974c04b01114b9e2a78553092e162296dc0612539290e3418a42a5a7035c10152cd884e00aa963c28907614a6e84581d4a52f001400380fea517239c1938be6a50f138c06c81ff25074ad429d528186b60e32915c643245549d63be849d214549b621c91d0a4b32e2463980d913e5495e23485930bc148ee5a586d915c148c633085910ca21e2c820522da20e1aac7aa52218b9a177c3bd8604941b28349bf521b834205b2907c047005e02228f3c60303aa020c1cb41a5834a01cc0ea51e18862024a8e7c219043618949c551bd8aea4a6a8dcc78b0f8624bc2e68106a36f1dec3ba8358a32706b421b821a8cdf15dc33785cb0b9e153431a8214a317190c9b749eb8d22091412386970e7a0c2a4bcc97913d521661a28858a30b191c918513d832e4b3225fc5e7097d328e2f3913c97972f2c65141c58062071203dc5fb00f5163e2fb9296892b1904980415f8b1e057a232c46509293fbe13a8fee97970adc5e551658d86441a481c6cf12052c3e3258b0e9283068c4a0438b80a20e2a1e3c70b078d455e2fb93b2a293089498f513f835a4b4a297c2f90a5d44e60d191388c3317e430c4a0b8c02282a6a4c2291a9111fe2fd847ea27308848cc50d78b22435a2a3c55d092614e2054c6390152151a27ec4e309f944d60f386630f22194c31c513383ce085288cc4e313cd439e0408580a1971f2c4e150bd88ce11ac91d50938bf219248b94f8b88d61a54234868f0aee153407a873f0a952ebe39f855291a718dc3d847e7975e1f9c4698f8a9a5f34bc7cb508582ea39ca840c3c30c7107de41181f6a047191481150458ef6411282cc07f0c06135a3f3cbaf1f5518f631e87e719ad414e0ef890ea08b069c2f0504387be077c0f95027885200aa812d10321024772811c17903b244ca703c3e51c0d408606081ee9c0f05e4322912689e3488c92240e981d213c42a646198c9216b21d6c43325710eae1d686190755243e2f5890e9c031b0c383869a9bdb18048954bf9814e1c2c5fc4de99bda37a41508df29bf302840dd841b10153746002800f019535de6f98ded055e37e2247c0370d66123a6bacdd11c0e166c7004d719aee35c43e58d748c4f189c30e84d1203f))))) (q (q (q (ReplayFast.packedGroup 6 0xf422ebc5d70b9617742e886c5050213143755005a00a3fd41678ede8dbb094445f86dca9c3076406c94089c6700a471954dfa50a071c878532f81764cbc48554dd809e0bdc12f54dba16e1c1487f829ca9b316148ba8586a9af092412383d2a9ab09f40ea45958b2a0d6aa69c27f0dd953460d18214a99f1db40ce84050be603640f082079896081aa66cccd064228e2a24d4491939532e5ce8bb7068a2eaa473c8e718c230341928a22a7630fd49d850458cc24112a64c2ab1f1d531e0cb913d02e60f94406880f1166206c309860703e51fc62c5924510461fc2a62c64d2399530e90194691dee1f02a60cfa31f8e0a947c954bf81e61ccaa5ec0cd0ca641028fdc78b23f552ee60c87aca6b3124c2af80d926b1506e2dd941b103148463229210a973087c92a5127844619d2754c3e50c82449a2cdc27b1d51009e01386a1096a166c23b94390dc107060e881c10bc143be9c5838721dd52de1dc835aa96b0b1439554b3892617dc3f887db21b552c620f802aa95f1db490554ad88aa00aaa55c1df07c24b1aa54c85b2099529e8d3935122794fa69f491dc840b0fe42259129040921661ee8858a94b46d489249c782e6271a938c82d24e1528e8458a8ea3cb085c8f2821c9177118c45d542b8536106c14e4aa187b650aa513d3610b6645dc29085fb259d278e17b86c9218527264e489e300ca017c51349c993922a82a50c4f9096611d233ac6010ce9524e37686ad02d21d2c37486c50bf61d9a7decebb1e5e0b4c793456b8a6e15aa79fc5cf070e0142784c14501993bfe1b18f3a9a0f187431487aa87470e9c7b183a307523d2a675d00d29250e9e1d183a71e99014686a826500a21782474cd0d19d61f446834883910623a438a4ec388b20d0275fc0a1078d27e608b853713f13af664b8c950f963242544cebd1eba2a247614ebd9d7a0b2c16e8f3e9d7b3afc1628ebc8113003c003808896272c6458b87cb16250d861b08eff1f960d8c7d94eff86be0d947de43619dfe3c041b08f08a93f003c00380849933078c0b64c8d9932323415982a91d11527609e949b805e426a267c4cf0dd90d2e3a4834a86ef0ddc4b384d6a93318dc10e54338802244aa12c22719f5081606f819d040947d62bf91f4a35b08b48e650db8bea46b2039c60321b6008403984d6a78f011c528529981b216dc9e35283845e4732688c89b215a0764a1948258c8e43c4849816f08da34440f7466f8aee19ba3dac0df07fa080c41292828ec301fc301864f08f62a5c2bd942509ae060486d80c3253105f60ae859b0e9205f43da8760a92f13bc2a954958022005c08154939afa36dc3e78dbca01b524c8068d7ea9271f343e88db8a9231b144eb548f800a00440c581a483ef07dc4585485a90a309aa46c19d26c9522e37487e6a51307649448cee895717bc32084ab092952266139487984252163e58c28a907089c8545373886a079c95c906b0bbe2fe410e4aa3954611d2253c4a700564dca99ad3351879520643183aaa8ff029c14b547d8b2e16440c5528d8f524a32a3dcbf70db233b294dc5fd03064a6aa3cc74b06ad51de01e8025021a01a29a2c6a3118a11d443f883291eb47b40bc88b1104607ba054c0a92689119614c8465053906ae0f3879722f62fe41e840dd81ba23d40d5821c807717ec01d54758e1a0a72a2bc56128ad03fe2a5854f093e03faa39c00f04c551c602082c304a1304ea388c131d160acc7d14c13855e304aa38cfad1d320ab47e3546f9e763b942cd8f30a8db445498b442b883610ac1cc546b8ee60de2a34c70d0531201e0b9891282f7201c0bd5467913642b4972521789c6156c06d853d242e47aaa32c6510f161eaaa1bc1630309478e3b691e29dd73bac1cc429fa4061dec14f870d0f8119be079866f044e1884312854d0bba0852985c561261613944649436a8c71e5c3e05461896a11d2a2fc35506ae0044346826691d7077c475470f8e1e0a6a99fc705267d51760ba885ea8b705d4489545983c20fd410154458ef61cec21c87c6a86f081410185bb286d16de44d90ad25bd139641584e5114216dc29f4f139e260e62337c2270cdd06a62f981a8a6fb17949be520f83d251128c5c5e723152f2e095920e834b180c0d24b8d971a2f2a9bfc70f26fd06de2fa81b6928f19144a34d318b2234c2992c6512649312e2af8c4aa1bf17ac86f53218bce4c8289dc5572275515e2b48d82a5ab4b543e354558ac23692a29d0550f61503e06c940f0a795146a2883cea56f1f0c1f780d90ac218342dd85b7256e185c9ac530b8ac2512a948ce35093e4a4276bc4332615304e1588e8e93c7278c0308c129cd739ac08c8ed6a8a3165c2ca8358a89f037c538544d9a4e037c64e53ffa7fe1d7a863d0c71acd512e44d90ad01b249e610282030b8249e2a24c321141d4f4e06b93d2a60315d4980534d8b264d321a8c351079d14a6296852909d2161aa23c5950ecd51161a7921aa88703d42b8944189d2153aa1fc327189d50f62b08d26a3b3197c8ec4483890616b2a1dc51b0a22152aa1cc87f11bd4b7e06c92df0b8214fa99ec1e1267915b6274856d2609233e219892e8c1b1f043e1871d07de1394101860d0c2e199c467853ca3431a6c84a91a0a86f183433354358ef6108c3e3543389c64b9606c92e489cb20ac85688a11192139299ec0d72679) (ReplayFast.packedGroup 6 0x440c466918f0b6205bc8398d2322ea53ca839c045150a2c9c88188d51006232c44988c9113602ec27194ef27a24464090846d0922347c02b85fb09ad16c60228a85164e50f488188cd231e223446588931192226c6938753104a348ca77911908da347c2fd85b0904b1d4c0228a8522ea193c94e44ad8bf220942568ded1a3920963a9909321e205bc23686490bf200e40698b27141e20940f7881f223e200469380fd29ea3474a2481250aaa19b26f6c229235120966f68a0e8957157c94a40398ea6283c25593d31a7200e468a882521e205bc3248b27141e1e446f6924703dd20960228a8500723454878816f212611b440e911f231e349c5d281b1031e015c03092a51a3e10d421890728073424c87880390c9217e459394f51a3a0f6c3e68d3b28ca19b428a93230aaa348c2b980bb104a349aa7ac229250953ce96c8d1e816302c40f744ad895a2c9aa78c55522b545760228a850922125c68f85f522b9447e40f8897103a22340228a85164e53bc69191751a3e17d4030855f223d53be32380bb27a94f4e9e98d3898931964322858b03be49143c48c48a7a74f4c69654ed80c249229e9c75b19b112ae5078d33095634b4a778a0f1a6642a49e98d15164e011454286410be2199c466918f047a53b489954efa15234b49e98d15164e011454286410be2199c466918f083a4a94a76c18f23554f4e5938045150a05d42f881df0162242a255cd3309564ec468e529d9a3e0184928929ca763409c3ac52db9a4645d468f516b8ca218e2255cd33141e42a45938045150a19042f88667119a463c44688cb1036111411e84ab1a2a079c10c843529d112ae3a98b27008a2a140ef83db22d646140b78d2322ea193c96d8d1e808b12ac02291e11a7542a685485691a3d19d611686748957347437c84aaa44b0c9491253a5834608849d250f388da05bc95650a98ace50f483a8d22882b105410147598eb234ea6f6c0b1164d2eb60b791da8eb31f2c69c46f99a7242a4022c0450df2409c68e46f9833e343c699419f808a066e1118dec808b067c6998045256e283a022c19f1a6618040228555016f19343364045964e1d6468e93d31a2a0f6c5d593b1033e34cc30081d9008a02dc64e90c11a46191c05d81f52622206469390ad0e76080c06993570a9d02de59381d9215e02eca764045964e1d6468e8bab03b2011485780b18172313a022cb270eb234749e98d1507b62eac9d8819f1a6607643db897312de2eb405b80b9017602c469185790ade347c693849301b2512ca2c8819104e20ac43188a10a7e4dbc37c86150c120ec41d7916b051e057441e88410faa21b402d819b21e601125d6cc9d189e1d6468e832702162c9c9e98d1507b62eac9d8819f1a661804330897112ea1e2c3268bad29de34b40838d3107da1ec475382f105de1f0473485db236a036438185531a4d53be1938b2707b60764322944da44607d25d6c78b164e07644b889750f8a46e439d8d2d1a4e191406c8baca7a72c9c5d587591a3a067c699860103b225c44ba8797289a283c326866d0aaa313c05c90af193a233c0838d391a5a4f9466c50afa5a642bc9e9543f90024f4a5d6cb27189e50fc05c8baca623076405d855b262153b6336864b1a45514e8348d22a89b067c69992b7845a37b23acc19f0957282c699419f975612ac0cf94ea8c1b0a247a5419fa24a514c66c92cd164e07644b889750e3a067c69c85ef0f16474c69685fd020e53b49938d27289a4adc3068759141d53b632887630ea245b48bb47598aba1d62a29ccd9164e0f7ca588d148eb3156468f87611a4512b61f28cd889572eac69c94ed1a5a12b4a298a0f09562c9c32081d919b252c43ac8d15104e42b41ef881b119207d42f680bb1a3e2a5c69154539a721f4468e9453095705bc66c8d390bb62c9c0ec802b29620fbc21387bf1a2a0f7c24a84ab10321554856820301a61544a2654538b9a177c69c87d11a3a08ac3ba877912e225d40ea807f0f16194401594a3089a514aa76cbab1a72176c59381d90fa2347401583ef084e1efca7688271196080c66b80d3289a15542a854ed964e42348f68cd8a5a70ff49694759805652c43ac5129889644a404754e98f9e34ea8f0c7cd1a7145e607891e0a1531f2c69d47599a2a109c99e8c9c895b1f4468e449b88fa25c48bc849b150a285c69984ad1756078c0c59242893725d44b891791a5a191423e81d70af605d42f5849b1a6612b45d581e503ce168c68a807929c6170c847449b8bd605d4322862512e225d485494830bfe08c45d58d1d032653a4869807109361d6426b54e98c8a34549d883db28b512b64b89179095a34b28bcc47d152e1d84a1b44ad895a05e466c44ad895a2a140c99179211f423c40e51798c82075c0f98c4f07d23362256c59908fa53ac1158d2d0bca25c44ba8cd9291e434c68a88eb0eb634e223ec6350c4a15ec23e84ac80f32c9c32081e71a2a18d40eb91791a4e53a433385550ab2348ca718819122201e4a75cd1d1a1f1f4469c44ad818a149a03cc63522f2349c0f38d150c6e25c44ba9149044a3274a738d3b1a1e12b42e685db08fa01e426b54e3a9c607caa74c1e71a2a2c9c46488cb1222206c8b58d1d2292409c64e8d3b29cf102c39387890f79539640d849529c70f8462754618a8a1d0a375c6a328c117760f38797086a)) (q (ReplayFast.packedGroup 6 0x4df4354854713ce02c404881b303224282048c091012a200a0d9c58b164e00e40858045150a25cc4b787d50fea06cc35e87d90eaa34e235ec6410caa1bdc390888703b203820d9c5f10caa1c9435e80e103261f92058c03d032a06ca03dc0f101ca299c845814e8073283c03d85550072456c69990a90ad2159ca1e8d1f1a4613a424b847b0bf6193c26b852721164c3201cc07b141e34b40588d330ace348ca1e84e9164e0114542803921ee2eac0ba8bad1a2a079c89a8189129208f46e54bad808a2a142f58039164e19140ba85a11162208c55ac1df29c525263c8913507d61074a2840b1808a2a142f58039164e19140ba85a11162208c50790f7175601ec2aa864d016234e43368d1d0f9a17349228d3b0d4b4aec68a436b8c8a4aa2058c64d00f61554352407b99b2283c0228a8500f6347459380b11a4602ec01c83e502e607bc40e885106d5251e0b988d5a48207ba058c07b1a3a02c401c8b27008a2a1450790691a3e336403083e502e606c4427c80f109e0daa454c8a9255101ee0588b27008a2a14507807b175a235469390691a3e01844a3822929c22eaa4a3cb27007201145428a0f250a34b469c8645255222b4855804323d22ffa46ac64b0ade1a9601c8a0f008a2a14593915b0ce634b411490f7175501ee59386a51a2a077c0588039008a2a145078d2301762044696807b11aa206440f90ad10020484a7a80d317562524927840925a2349c1f78c9d1a7624a639d892925a923565938647008a2a1443cd1dd19b101ee5938045150a222c0588a0f008a2a140308d1f164e00e43528d1503be348c4088d2d29ea2eac46a807a902305d42f589468d4b1a940588045150a21e45d58193175a2ad48338810956b283c0228a8500c22ad25d6c045150a17d455ad0691a3d20460588b27141e0114542803921ee34b432485f903b2064c99581ff1a4e034c2b790752522427a352cb27141e01145428879175607640c98d230d4a347c2fa8061156a2042352c8791756283c6918b27008a2a1401c90f71a5a02c432485f90d4a25249de8d26929302ec68887fb1291209632485f927791a9643c8bab11aa283c0228a85164e017c5ff86a500f701145428a0f00be2ffc02b8d23164e00e487b8d2d0162209405d81d923b620646888d270ae6445c9e5849700f603242d48e7691ab283c5938d23008a2a140ec819301a607fc413881b1116476a43cc0b100722c9c0228a85045246640c78879245234b243cd4f5016300e45938045150a283c69986410be2440c465881b211a4aa46968bad1a4641b443c8cd902e6409468a81e7083a235468f9175152e02c41ea904f8ec61e4474983ce91ab440c466918f25b121e683680451a66283c68e823d19b201145428b272206235443c88cd231e232c40d85f10c820f940b9902503de34540da81b10232063c827844aa0db2eb46918045150a2c9c6999103119a463c46490ad141e2eac0c981d9265607fc69380d320ea436c68f4bad808a2a145938d332206232c40d8a0f01762eb44458cee975b01145428b271a66440c465881b141e2eac5d68d1503be4ec48c283db1a392eb60228a85164e34cc32085f12206232c50780bb1126206c55a932f03de1c4c1ea92d7164e01145428d332206232c2f886410072423495486511a592ad60228a85164e222e0b98cd886cf10c495241dda2ee43cc8b94039964e01145428a0f0ea600e45d5819303b207741b380611a3e222c69986412206232446590ad103607fc086880303e234b40b785fb1569222e5078045150a0d9c0308d1f00ae077401c8bab0ea6514c59381d9008a2a1405d88251a5a05d42f5890d100611b440c93cb1a22349a412cb270176191c0ec8045150a064c84990f108da05bc95691db104e207c88f81ff112e349c06984ff09c241ba1b3c1dd164e00e45d581d9008a2a140c98753141e2eb469683671a46191c05d8825212643c4236816f255a476c413888b101e207c88f81ff0366225c69380d30bea13fc8ae8d1f09c241b2412cb2706ce348c32381dd00722eac0228a85032644746994367941e00e45d581dd175a34b40228a8503261d4c59391751a3e17d483981b302de43c44128d33111a0d9a839ca0f00722eac0ee8bad1a5a1d4c8ba8b2703b201145428193101a463c85688cd265607fc8818d2701a634cc84f856f21e2127c9518e34975b2c9c0ec8045150a064c32281750bd606cc406880f231e42b440d908d119a4cac40191db2466440c69380af1a4611b469984e910ab192c2b7852683bb2c9c01c8bab03b2011454281930ea6283c42a81dd1a5a05d42f581b3101a203c856881b03fe044440141dd941e1d4c2aa81dd22b634ca42acb2703b20114542819300c2046c08a8d1f03fe209c40d88031a5a07748ba8d331a462eb487848038c8a05d40f8403980724f4a2d8d1fd03dd12b60228a8523562c9a02cc0bb03de0f5442a40398072034c3a98b27008a2a1450784ad1a6616c407e8c9d03ba440c02c88cd11aa3474446918f1006512441281250176348a0eec5690ace4b6a02cc045150a17c42cc8b2712e625bc88188cb119a2354446918f1006209469180bb024a048418f805d00c201645ff81dd0d4b05cc04d41dd9126206c320932f255a476c352847703b607749af45b1808a2a146998753164e283c693943d29b2) (q (ReplayFast.packedGroup 6 0xaac15280899e5239ec55a8e1e80473c9c15582a50046129425a84b11e5239ec70f815f04fa02220b8c5fd22e5057e09e81451c49008e79382a500463ca2035c26f1189008e0af8abb1e4e0aac73d80231e4a01ac75d824104a605c416b8fbd1e72090e1c08de482e3094c36a846d04aa098c3678171089e0cdc09e824284ab11b4002800f0096032c121c1451e66136427c8cb482e33cbc121817084a7090c15b82e905da3cbc0b8cf3902e213e412941718d4e05c423a42438052387c09e80cc84833c9c1558e7b00463c9435384f504820adc17482ed1e5e3ce40b88475005200b470f8ee503923fba0b8c6f502e221f2120c4f51e4e0aac73d86a70dea090409e8e1f0052220c37542419576057c22c833682e322f4479406b825e0bac19d40239e4e0aac37a82a504821aec01181711c3e09bc12188c521620a2c168806a82e3008c35d8f27055639ec0af8abb0d4e1bd409e802f08b20cdc15b81711d76033406384f5293e09540e48ee484ab010404b8463048222ec23a874710fa20c43e9825502b60574795836d06b10d269868eba80473c9c1558e7b02be008c014802d1c3e3b9409e80c70392527a0afcf2702be00a427b827d1c3d057e79382a51e52057c35d834884a73c24799415f9e4e0a94794825302be0d261398f2484a709a412186a71e4e0aac858834911be238c43f87ed08ea13d429e8253007a01a408580cd1cf514f679384f7854a3ca21a4c269164d094e70f82751e49090e3538cd482bf09a40af88c51e4e0aac1528e1f1e5239ec75d8171805e04f4986415f84d21a9c79382ab0dea0a94120828b059e0b440358e1f0dbe237c43f847509ea3ca473d8ebb005e04f4964406b8d4e118c01f8b2711ba237c47188310cfe1f4c43f87ed04a61634a5086eb08ee01ac034819706921dbc27b85eb02e204943fd88011136057c29e860f04861712593c6a70dbd2aee3898a3e918b1aec25a86a719aa231255ac13d12e1012602481c301092a1600780c6811300bc04480c68a3f09fc1cf450f806e42442d4851f0a1e062c0b1879f0c7128fe7938f3705523cb2507c2f12249279e3308cea92e71aec36e497184fa3b0a36dc6a10f061b6a4b7ca2d0182276a4a4cf27054e3cb2466c8cd017202f45a94917819a244e4648f28919b28bc06089dc804f1e0c01348c99cf60a8c793488b85463d2a43cce81054239f2429c85305620aac7a348539e9e0a8c7ad47fd9cfe3a141528e7c8feb03640ec80b9064e04943fd87fd28ce206ca0147d9844e1a923eac22722891d668f7844a8eab0f6496347258bfe15cc9ab93048e43227441392788def308c61546bda27e18dc88746a581e2464a2a3c23d0472068c952453f8c8a05d41fa83db122512b6030855f0241126e2d185e0840f06743b98413040d11ce249855f0a7d11c63e787cd1a0906ce3e58ce8812b10c4888409187f610146a0407987ce0c64225407182ea48ca022c045150a2c9c4458039164e01c4699864d00f2347411891f523524a1433988651a72347c2f18d2d0aaa15dc69186451a4e462c23784e30926229c4568ca3113642ac44b86d90a76504483e8bff01a6015c0578335029d01e60388d330c9a00e40228a85164e478469d91f51a3e01e45d5822728424a1443284351a5a348c68a918b210e491203cd1e11a7601145428b2712e225d403c83ef07fa327469c91b9147e336203ccb2703b2011454280711a66193401c91f51a3e17d442f4071a9d601c46968079103242b40488d150eb201145429027005649ac5d54079808a2a14593864100f201c469680918ca225d44b891b30eb101c60228a850be22c9c3208071101e463c40d908d119a4df491991030ea602445d58cef1a1e13ec68e94e51a46214c68a409180e2203c846937d0ea600e46878d1d044a024468a918d07d6107448c81e7043252ec55d4091964e1904038880f10362ad2038c045150a2c9c320803900e22074256818f03262eac6878d1d044a466403cc8791a2901c60228a85164e22ac0388d272356197c5938641008a2a142f8923308da00e44b8897503262eac07980791a3e462c69186530ae213a42a7854d01de149c29286cd0ba203140618719229e466c31c4079807201145428193175603cc2e1818f0be201e410a822529d501c65938641008a2a142f888ab246611b49be87530b16195401c80951a3e01c40488d3b03663474256818f0b86064c5d582252292466464e8d1503be1e2448b94e6836753a4048c0951a3e22ac9be8753164e19040228a850be248cc23684711196206c464889b00e21aa424d8d230ab211cc85085c103220654971853b012206ca24dc78b164e19044b889750ca61eac3d787190e2e0f548da81f3092a077c3528baa88e31e2c5938641008a2a144b889752206156469186530f561ebc38c871707aa46d43e183ef28b62eac81394ea80e301145428b270072185c30a84e109c6348c329857b0936149c05780c50186313c4018819215a21842388d3b0cc21e2c31c85c70ba2165c26b8071266d11c60228a85164e00e43e78d1d231a34549688bab10d23274058c40b295502565938641008a2a14455937d0ea6462c2ae8d232206194c465881b012a185c0f98c4f07ce0f8468e918d1a2902560228a85164e157488188cb1036232444d84930c8217c4455923308e2) (ReplayFast.packedGroup 6 0x474a2e2c1d9049a52bc75c837110ba4c622dfc19d170d16e661a819d16f5150691e81df07be219c4109210897f01940ba84be875305e41d4439d8a7a06340ae8541088a53141ce454198c206340ae8a0b073514f6577815d1c9652b42a0853d1e3e318229ec53d031a05741cd822f15d915060ae8e4b031a0e6c11783828a7b19941c145358ace4ca21a4c15d031a06bc1cd41b997024a1429a418d8a1e471c0c6834903720e0a29acb890f962e0a25ec05f249506e632681b925890d26577818d0a1e0e448e38c8102ba2f9c1a48a6d188631a42fb81730db201941c181b9250a31e48f691cb07510d260c6850f0722471c640815d0ed60d241c143a98c8a2e9a1a4cbe70c9a29a42fb81b9250a19cc2aa9253187e48746328c7700ca1f7c3ad8784837308a45c2418d8a1e0e445348aef031a06e42878c8102ba2f9c1a487cb0ed60ea461f876b032617dc0b98ba50fb6242462d864d231a1d4c60387848753064c2fb8c3d18b2318c0b9922f0db22e9463a87db0ca224248fc918c8693064c64085f70a1e471c0ae8be7188631a462f8173245e1b640328ba518f2204c3ed8651215624248c687530f0a16fc25e855522b60e0a0c6caef190217dc2878391238e05745f38383088a19348fa92c513de063402f94e1104a31c20dcc50f238e320429a81b915de064c0f081fb0692310c0b9922f154e2e9463c8c7f101a192441291f5215a49640ff43498bee0784206885f02e630fa0dccc810a6a17dc0fd850f238e06e46348c3915d210341a441b98a6a143c8e38c8102ba2f9c0328aef032617dc0dc880d101e42b440d92d1188648bc55391dd18f231fc32392850bf231bc1188b0f075114d6287839114d1143e0ae84f79c962bba264d30f08950ede11893b4849f0784a04415d82ba093c1c78c6123a249321a6c64528b5093e1db839518c2487c0ae834d076e13dc888839518c213249268b85189e4ae43b485d320d61c741ea86010c9a19b48d6879118c2197413483fb033a093c287906915de27bc6328c7103b24d62287caef13de31ac638832b8c8e4c42127c19d18c20fec1ea873b0a8a1cc42a08c2f120e18e40eb9047105242b442d886f06f2112c12782b9118e0cac76944c9869a0edc0ae839518c2132492644f7876e0d3462784f7190a310c62f91f314ba2e2227bc15d069a0edc1ca83ed0993180432691a922c645643c5866d038e1dd43e287b10dfe1ac43b3871b0a2a186223ac3f12035110e1a291c4876f0d340ae83991e263bac015928522b608a41188b85076e32146288a6b15e227c4209938302e64c640ec8349104e17d440d8c6723b615e463643b7808a29a49428229170a067411885f90bee0edc57989f302e60764903880d101e42b440d932b23b631cc5878c6e876f17dc5c2841306922bba1d4cc6915e627cc639806129c10e1e852916724890d3663d920902ba00ac1c1415f98a21f2c629415d82ba026c1ca838f02be1154229834c870b250c3e5894c869b0d341c1cc8118f61f2c641434d94d24694813834d18fa31744968aa715e10d368138045170a297462d434982e62e14129c1d910bd067e32b94b2824f018409390da82bb48341298399033e057219bc5f31895067e63082b707de19348f991ad0886067c61f8b8515de27bc1f281d9064249c2129d20d18c205741c98383070a32043e68a6904a6428c64183ef085e10ec8928b8522b6150c248855503260cdc2bc857f18d631c49ec89ee866f1c7462d8c65272e31c2129c5f707de0cdc61d8c79085e10ec62b8b8103c2094c42f433798c20cdc621842f087630dc5bd853f15c90cde2fb83ef0eb623ec19b8b89085a317c4758af2866f10bc21d8b7f11d62b0a148c44b22a2335a145d2111032206c42b886110e20dc41d582b9089509562dc91c284a705dc0b98aea84830c84393921683fb124ca6341a58c8e201a0aecc2f02ba32040fe81a518c107f604d838f084a109c20d81fd189a2e0c52e8c5883fb1f2c6298b89036b297462f41a58fa231ea0aec15f18c2487c0ae415f80861154942415d888a05741cc8439190505761c98c8307de10cc0cf815d02be2b9c5728a5d15e1057e0ce90511052216c6408c3f234e316a0aecb85087a320a07fc3b5076e148a071c0ff020903866588cc701131f446664067806e43aa011c14501c100060118f2705560a943898a3f01123ca473d8f3100ce000479980e18a2e0332000c067000225c470f400180ce00dc34f86f50692015c0698097007a045400040678d3e1bd4085813d025e051470f8ebb1e66025c01e800180023ce416b853720ba090407140019c3e3aec25b815f1e4a09cc01e80971ba6375c6ec8dd505da1b3c6f2826306da0e241be83870702014c7958f2f1f7a17841d485e3052220f441f884b11c21fac3fb80e301c214d40fe81a50cf61ae41a688b30002057440681b500cd069601b84591bb2375436d8f3b0d6a16941cf850f034a12320afc6bb04de1b7c45f90b08113022473d8f3502be3cc2120c86d0ff1057e3898f291bb2375402b824104fe11640af850f29a61324900415f8d5e00dc0af424188b2147a0afc3ed0f2250b2011cf2705560a9455d802302be00a435386f51e5239ec79a845904fe090479994a110fa20e41a08339025e0adc75d809705220e841f64241828a0d020afcabb1e4e)))) (q (q (ReplayFast.packedGroup 6 0x3bc477a84b50fc927c6326865d13e127be81389ee8cef1944233800d003e19da5c2c1a322912dfe5bf842912812dfe8aa8b8895e7432c4d64aef8f9a26ca4f6c21f03462eb22dcc9bb16fe265c5778ba71272164c23485ff0b7227b44939045170927b629f87cd127e270c3bd89ec8b7301143e689c315e6249c0cb85b895df269c5bf8997137600342fd84670ca216b400f81850f9a270c1d08aef174d2eb621e918896ff2dfc5d5c997174f26ec5c0c7d113592dfe4cb8ba727420e844cc89bb15de24e40ef83db0be6003400f89271586269c0c3864502ea2e042cf924916fe267c25984b5123e15f47914ba7970e265a5c4c1a327512e1e4dd8b858f9a270a5c1c22710c92e06323846f0b3d2dfe030924a96fb191c95f4b7b8b2611a42fe90448a77155c271849325f214ec16e82cb05ae3f7a593c601045a46a2581c22728012bce1d08aef8cc219343c591f30b7d0e9e7b183a71ec11146228802a95db113401546a5844a1a92575cc8d02b92ba67d28f9505463a42573c193277d2b9640d93fc8b7316e449c4ac388ce003400f81850c312aee0ec8ab5a2d2481a534c79114d12a9e0308e1294db088c8954a6b8bfa16b2534c66303ce4d324f9c3eb0f22119c0068699003e1a1c3d781850c321d9a4f8cd4913df1e2c2df415f844a057a4f6c663035a495a4f4c1d917a64c624b8c62f0c5217824a6c705190d252e19e82570681250e51d8be301b2369a469c3e127f11cbe31288d28e5b332c1f98d5e8cf31cb433c872e925b19048124919a6f61ec2484d40d03dd241e1de86389203050c06647dd88aa00e421284290fba241c66347dd884a3332135c3df20c205e48f84039a5ba00e42128cb6807310942148ccf1202162c3ee826b0842109432c803913fa1dcc6668a0b0c9a29c43398197121232e42b794b31979242625c8b0092034a142128cc08fbb10742128ca68beb030405e89d08973077c2fa846f017605d4486426b884a10a46678901084a331c112886519f64a14337865904d610842128ded0c9a178c3398555008a333465e8cc1196e32e40cb87730b16124c23787dd1166423444484b927c509ae135842514e12406135842514e2240420e84250852242448c819719562a9c64b4919994e4d9c6494909884a2c02483c7cb199d2406210804484d71074212842904d632ac65487cb14163292135c421084a10a41358ca1193e282c3e58c9a84d710944838c950852109413589011605241e21289071212282c6484909920e109421487cb192d241e135842508522d3c582826b169e10943e58a0b15fd09ae21084250852241c484895304d5242665087cb193d09ae2148425083a241c1358cab0f9632a2135c919072a10942108429083a089448389090b22198c2fe938b03464ea4226845322a619444968c9717e60d141ef826b03aa45dc8e49479193109ae0e4916d1c9e402c1358fea925b241c2128f42923310a42128907160a1f2c5814909998a1f2c6614907884a282c6634901969e150466848e19c6209ac7c34051844a198c078917910d2452419988bf0c6207942e785df00a21a2c367829d061d22fe11280f122f221a41998309062207948a6415f83ce1e448cc841d07d608641e783d102be246245dc435284122a68c787ea913f1c248da488f886646e2441c78b285121761b580710d524ffa425c197209520fe0bb875b036d20f6179833c907322442814825806a46040c347f982e6476c8b387ea8fcb05d432285f3111e48643c188a8840f0364103461398961f94309932a8fef05dc90345bd8c8e076432c84e30ab64a1c995940f0b7a209c3dc88048fd717d48cf47df81b2157c24981932596436a3c2c64b25051e0637f93cd20911d1e3b68747284d1dbe32380bb03b227a48234747833a312a093c0db024d1bd6862946c8dd70764487401d801600749c446db83b2125489182008d7313442c4467fa0be0f4a33dc1971201183e3c690d121c917a632081d925e247fa2e2d2a7113d16e684792448a7b00a4375450f9fd23b541678ffa873b11bc89d4385860637921c1d2510c3106360ec85eb28b905a60cb920482bf05a4a5d415d873a0e0c287815f031a05745f38c810f024b34a588c2f070a313c62d81e124150e1628790271709057e0af8aee869309846f28779224906e689692e0836b09845dd825f0d1e001452b415f8b7205741ce8e4b0a7a06345f38c770b2219440dc844d08b20fac015839b02be17f41c281b50cc6068c45a85c525364ea41aa80e5069227b463f8c2f063e10447d241b5836a30f463f8c5926ca06745c145c58bfa198c0d193a525364ea49794385870a252a1a4cbe7271630c412683490f96104475c8fec8693317c621834508063fb20dcc39d06920e0a0dac1b5188232145c3948d18b906d63e581b9036a310a1a4c15d1c960d2453485fd0ca2164429e818d17ce19843c5802b29621ebc21384530ec64e2c1ab91fb0fce07244998c3e8b7f006c00f81ed269916e60ae839d1c9606345f385bf0bd216e461a815f0752170c2e245b98b7e17a40ae839d1c9606345f3876d0c1e0ea481385b90b8916fe0ae839d1c9606345f3838318fa179462890270b7e17120afc15f1899183e3b683a926691716015902729620fbc2138c2f0b8a2dec5c38b7d0eda0ea22e2c1d90b8a314461a8c4507be) (ReplayFast.packedGroup 6 0x1adc420886d0e5118be31793ce98830afc6a646dfa8721b7a61fc6bb28e130f6162941c98731eec4a14c378d5e135a61ac3811c55269625a89a498632c540ba8cfc985f1bfc3a04bff807a044c0344bd38a3624025d7c03528f9164e01785930b2e0274a0345c98b8e1722544c11509f22a225d0c6c11a4a49fc39542a397420ac41518f9a97433a641528e88970f1a04341873e97030a247524b7f85de115c09a833c95e7179c8df4aef83b24f0a574c379047120ee3568766888310fc9e08440851f1bec1688ddf10760a3a548c3c521012a264cd84b3110222942b549f983ce4cc24f9c713269127be25a84769367177c79f48cf8f2e233a4d4c2cb13f106ae21a81aa934b00a49a249a38bee4dc231fd4b113dd14d631f853480e317ac03849a18ef6530a4cdc6a72941263e06c930a807308a401c42438606090a4c6c0571c650dae2f5836a8f3309ec7e647778f321dda4c5cbaf0211261e7c5810892ff02b49eb470f815a1c3a4bad0bd021125b617b90c30d16321a254c4630951217e2fb885e92c317f4992495b8be2481a3bbc77725d525463be9142922b24542394945839a0a1249dd123230923be0b786da917f0f9c9fc486b805e4c322d2c289062e3d1a241cc1302b9105e01780a1027e031a1b9c30506e50eee1dd816b21710dbe1588e7a86bb193c241420f841e09a4226895506ba231414b88bf019a091c14e86830d161a4c00685a50ca624ec4a8435d889a231414b829d0e161c1437886930d0622fc4aa9475041e091c792844d08b2003449782b7116a07ec222835d02ba0dbc1928fcf128a3f6a1b7c00d125e057419282b11d22251474d435d9f4a3ebc36087bb0e5223bc435841706da0dbc1ae8fa092ab091c45a88c51fc20a5c00a80fb14ad25463b393029277193c24185cd0b9e17f41c6839a92473bf47378f0705620572490c3631fad246e2ac8a30918b091c003801b014e295a2d2c2470b4a0a5c14e84250d2622d41ad45a5801e001c00b801b12b60d520f2d47f052e079410c420fa16e246c45a892117f251fc05380fd01f603c415b82e528ea0a747f0868b0d261c144918ba10056198c1c780430efe164432886390f5600ec10784a30bc2169401d9057155e149472480cd02ba24ec4628f71128b1eec51d493b9d2a24d605e80b916a1248e49080a7053a248c94286930d061d9c6138c1d17ee1d6c79d48c59efa3dfc7ae82b11e4a39ec01b802f1c3e231479849239242029c14e8683123651fc07e810928ea091c49794889243246c33182190c4a18c431b81e51a320a5c22c83109237113c3ee842528fe3bdc54446998d323d1415f8f3c8d330b1415c8f508d2b2b6c1268b068d0f3d047a982c51ed916e6342925e84ab468c2ef917a84a70f7c1a2840503c2067440382530c160952101c0df07fa080a224c41b066611821bcc64d06eb19cc05b8601046504265e989bb02120dd4a58844913590dd6084818795e626ea084cbd302122e1c3268997141627ca084c10917a61a54347942322561d040bfc5cd224904265e985b9240625d449c8375030e0fec4dd876d033a2f4c2dc8b811522075c823882910b60de412590ad10de003400d863b08960c5408483bd076a41ac0ae817f15d20c2409680c682130dd44dd818717a616e45c08a9103ae411c856886f07f618ec225876d033a20a442d83790c9a1e4434a86870f6204241d685cd02ba1c6c05b83270afa247a084c18703f6268c34a801b0d1e005408489550e82037c1628ee28c770f9c0ae45b9970e0dd61ba899688931f444cb437593760dd43e58bd32962270a1bacbd307d61e440c389ad0c9a282c11887af1586249c49c891f0ea643dc4d341878b72261c490897f1316248c49f89bb001a1a6400f8687126a24c44d2818702ea0dd44c7863b228a10b48ef823d026a25843b3875b1e42112478b463b926a248c49889a502ea11ac2c99135133617dc4b69371101e206c4a283e720410dd64dd892112fe262c491893f001a007c4988187126a26940ba898d12da065c0f38791083a0fac1e78343204e26cc3b58a690c7611ac2c99135133617dc4d19371244e2034407875310ae224c1ba841112a221a448d855b1275263649889a508d6164c89a899b126a003434c801b0d0e451411289610ece246c064875b017639e24c5cbff127d26062ef92ba92ff24fc33181a312fe26044c5860122424ea24c5c981127e25fc89c892113762bbc4c74981927e25fc4908435222226b24bfc93f124216e44c08601044644ac2dc898d1376262c3e6897e9317198c300822316fe18949414921924224fa459c76d032e22ca49dc9a309c602ec93785029263194453445478a8e024a490c9bb0fa2265c4dd87cb0b722484813898c924326ec3e5846b0b2644e4813893b126244d40af8a6907d626844908651131626a2615c23119f52a4632e846b0b2619345484c2383b2080a603c15d0feb0f9c3fa4bff8c9a29a25e9c5b9130d2eb63938f749713064c0ec934a93e308a49d645b98b7226ea3f2c231250916fe11888648b7316e41d089a30b7e1f924f7c66113dd16fe2f787cb1272270c3309027259a471c3c5893f12aa01142df85e90ca615644cf47e58b72268c4d68a0b124e24e41d08467001a007c561864d13e2061c4d389c3255e24fc1148673258a15549d0899902ea)) (q (ReplayFast.packedGroup 6 0x3ec41568e9c9a473bf41b28fb09a3f17f40e494a28dcb164453386e499df33bc7e14d1d9b9a37bc1b18dfa85633a347d082b11f75344e3f38bea987f2eec715814e8ffb1ff40ae42c3858630fa687c1431e5930fe40b8c3e9a03099467fc005001e033a598c03f0d762cc236ec6a10f061b7267cd00905963b4223cc03f09f611e2677cf9705423ea2674cf2d1e520a847934cd988d211ac2a58108991f0574645d4c119160a841578f9a99173eb41548f8e97bf028440594750f612ea66898ba9176a101c5ef436f81420dba639ca810d352fee091815c97d307740ae4b1387d64b5a586c0a128552bce3218af2951b17dca0f4a8b951a2a2a56dd35328d21ec2540c6510f1a1d8c3d74a7f9f023e0c1508f8694f7460c5134a05940a07b253cc75311d5200e0ec8193211e200a53bc0191fb929be32b84e303be1e244434a6187c2414a52bc3e10dd5290600b8a058012033a152c2a51df9274e1618fe2939316448b549c592260572484c68d0efa4a0244cc17304a5048e091889914fa282c68187cb1a1122665768d0a83170044002818a9093084c05081dc83ef05e432281f723d91ffe9798a56894f21247d242199062377a091c123173a06bc77591c7089a336422d82191a150dbe01780ce8433103479742179a064a1467e41dd9e520dbc79b4123889a33e422d84591132086432692c5239e03c404d808d0246290458689d315b601941928e2082470864326845908b6026c6f685cf042e075c33985551132473c07e80f101a64b142fc8cf907aa048c0ee8cff1c8a31ca0eec09b0bf2062422d864d258a07740468ee91c4205d44e4412394fe29dc4e28a7914c202e4192806323d21ffc091421999f2409c48490271626340c66c81df1132116467c845b07d60f5432084a71196206c0f981f502de29bc10c820e894f116c8818eeb23261a9407e8a050f96129a502ccef140929be22d80af1225226622c8cf9204e336422d83eb07aa226453781e51d7a0a246744a6f87aa0fac22d8cd919f211642538899a04e29f46f685f9239e173c0c4947f0136085c0eb8899051229bc58c8d0117f605d418b8f0c913319349628be91132323c645806515ea19149254a6f8512102c7ca490994f6242454042198cfa198c46282190436026c14e86310d1626ca44ccc8f15ea05d453742a38546226267cca0b204e4de2253d027094e3432677c56119f133a62058f4c99b30fac6704cd58ca216ca639c64502ea492a625c6ff20ed226644c94c91d1505ae004816b21c50a9677d82a51e0d0dfe3c6837f28e9300600480869733005c00480c692131f2c53f4595800e354a018c03103090eee2ca83ba91931a0c342837f053921267e782a51f291cce1ab83550d26005c14e43bb877618e2228c0b911e90f360b985f71211077632683d519d20f3450583eb0c9a1ccc8d48ded016e08c4228855514fa2c546708a0319da2e7468585f703be10349278193255e1dac4138c4b19fa077467b856f19e51cce399809b18e51cce2e383cd07d6193432e82310e662e641f587a129b62322399c64d046219cc43285cf0b8e0f341f5865d062a04fc60087a118f2212437380cf01361ccc0028009217e07b48a4826319a930061f58b998f561e3c60043cd87d6193432e879f0f4a33645cc85c70bf2290c1e682a3208200bc06385bf019d2e663268b9899d317fc83491f527b637b45018b1519e633dc1958b9c99b31e943cf83eb0c9a19746628a4308b646a496286730b8e173c1e682a30e66026c37647338cba410418a809b18e604c42be9375019e18e4002800903da4524399825f19ab1f9c5fb4c7398e6280a662c45b250931ce1928bf698130c5408f81131cd5300679b800121b20dba0b3c01102ce4c5a5fec7390ef23b5a0bfc17f23512fce34690cc874f27942b38c1687470e9c1d18c73074a3d225f5cbfd17d62fb42038bf297fb2ff4205840318012ff65fe84111811330e613802b290d294e340868b14a524ee49d931c996b152c2a6871d01a6418c3de4cab8172489202cc56719ae05e4465881b00b12cde3cb83d291330a8c7d648218176208444c92ab23092c5e91188be87af2c5c1f283d7166d2c5e58b83db19c532861948a38889f113c0154c9d85361c3c14c81eb0c71326696694b10531214e0ec8d20879b0f349bb47fd90a61ff264bc16303153236820910a8153174c0544c838ca24eda640c1ad086e4bd263fd09321fa43c263ed087231527e621a89f88207029c0814c7b854e37c263cc6811ea9084e0008f36809b01341094089811232c263ac6530a4d29263d8865301911e56084874114921cf23c9c7930f2a457c5294acd8bf22b3261bcc370dd931ce1d18f5e98e30914123830a98df4c340028a50897b05cc25e4a9b82f205cc54d4c6d800e4a82635c17311ab018446a4c6982ee2cfa633c6af0d5a45ca0dcc405037241822f6c6410bd9319606b84c898c733841f98c9298bf4fc464946dd80821aec16186dc98bb47240ea4c5b825a314a62cd1f50465217e0b9885e98af0b3c16b8ff6834b0ff40d24c53a70e0572628d4c102b9313e430886e837306e443345958b2e1652626c56f09d24acc93147d385f651fa33ec2f728fd131e2639292847f010411f88310fa619f4a384c45801e1d12621c38106022eea620c6cf0606099a420c6fb1882) (q (ReplayFast.packedGroup 6 0x15d484148bf83b2414489188be9d7b366c8348d8c9d7741441fd882c9d73179ca024eaf84464952709d0ad10de384a752c55d1b1918f651c8d611b36077c1ed8567017618f2651c4930aae328a725ce4b1a2e0fe46544e339c660572650cca1184d3a7611386bc9d233a440544e998c9615bc9314e919c4a0bcc6e94e8b9cf22af474583ef1d1b06345f04e8ba3a24322474c7e711d13a1611e86bc9cf349748644e779ac201141c38abc9c970fcc1f88c9e9baf375c3734e279daa45f47fd4e25886a41aa709c07901c1378e3e387c50bbe52626f0c43d061d375e83a90489ba74aec21a85df254936ce21a81e707a50d1e2ad83469b63142c28c86389b5f00440d093169b570a8c0ae4d9f8532314261dc68d1875361e39d810922bd35561908b92994f0fc46534cfb86e20ae41d54ca787f2329a660c1d90c8a07cca0d913098ef0fbc2254c5991a60572623c46f1d5d30ee3498740983b01e40ae4bd58afa43025d9c19303b205d4322908f03e52b9e911904295630e1c02248398cae17dc9cd855f0926203444d8c4711651d661ed939b07e21d623fcc217033720e46b98db115621fe45d9819b15cd2ece6608bd51ae6076430080b70c9a15548d68a33171337ec8574ab19b62085c6b98ae710721fe4558819b17a92ac63fc8db1042e35cc41c8ab115cf1f346d94ab19ae60764326926d235a011451983fb18ee30ec193927095570c9c0ae49f381b611ca1b3c1a306cd27a60ef83db03e9151e21a85469073085c37c8db110721f346d988b78f16217e887839890731be45588db117aa076442f804507f620e2451cc592589217e6d887cd1b6607648e883ef1073217c67e40a983ce1e44326865d086a4564054906b0b9a174c3bc8b0f24e520be07e8aab20dd1fe637c8db10fa236aa37cc2171ae5112607e9074849f13bc3884217842e384c1274217842e282c6d5424f842e093c50590271ced093e12787b7042e282c73b424f9aaa085c505824f17aa36cc6608dab238e1be4725882910b6010c60e91e31b61093e10b92cd1416374c6d7421796ba22dc12789f1042e2ac21a3c0bb0c8e138c6888838842f093c45b864d2962085c6ca844914661fe45ea8db31982064c06b93410b7a20ac6cf880127b60d1c6c347f9842e365412788b7089228cc3c8864d07d61ec43d786b12962106c9e481d717aa36cc0c985bd1b3e4f6c6c387f919f9112632683eb296208c467d83b7089227a46c38d9f25f23304451882f17122f524f4cdb31d0a367a45bcd55049e27a4114864d258a361c55888b71466018402186ed011a389c9f38db0916f085c6ca8d49045219bc6cf84e30cae37b42e791490e86077c3238db30f123a1497c8de3116d04864158801024127a66aa8ab113e6093c10b8ae714662ecc5ea8193146636546d9840d1bae27a25d9c64d238e367c9ed8d871c4a36c2573c64d076e367a4f9cd5515622ecc127864d042e36543238de1146627cc5738db293e7156c05d84e30c8e4b3473c88191122461428183d513e539e68568e789bc3085c6ca84e30cae2ecc1278647046233ec8d4927b1d1636cc3c48bd525a2209c40280431b0e36c42678c1d0db23782745c23119f6085c6ca802b02fe0fbc6c3871d25f2228c4178f9f17a93a26114842501fa473a742c72719811a5e34886970e812b9e3c48ae717a92ece0ec81df176539de6e98daa88ef4b9c2c2400380061a9c44284769c8b18cc31a83ce9c33376c0224dcd8aa6313e310867b8c661eba127cb5d1b56093c5588dd3204e00ac9668bd507de33040c993191052216c6d8804523c6010c60e416982d24d4433d424f9b9a36aa10bc4f5189e085c3c28daa842f2ac45ae8e45049e2194519906909ea313c6c380610312085c0b98e771c3100e601c91ce849f093c72290691b0d093e1278e4504522f52127ce8509d2093c722864b04622c3c51985cb0bc6427c0698ab100c235663c885c903ae5022127ce4520d2361c7228229046241a4742856f09d22c3c2e585e3213e034c7448ab117aa28cc0308193049e35646aa8cb583c21e242068cb49ab31dac6d8424f849e3562744c653259a4a5c98692f69d0b39141188a3304522ac46cf87df17a939f606c84930abe4c4a48ad4e70e4e036c48a4e7780860232722c4f5189e36aa712c0451c9641949cd412983de47f40944c4f9c4a2d723aacc4f0ea938ce1938b169c4b38947228e331cee365273ccbd5267a330273bc6410742374c32992cd204e33040ae828907c22f5473b8a3311a6448c99e4e7780564b34115844d15b63d2a727c86120c1392e02292e117a9234e0ef88d29c8b38946e68e451c65374e6e98db29c8b39140224e49a5c20a24a4088269c8b2ac46ed8cfc9c6735547098e259ae61f446d84c3b87ce0f9461d4e218aa60422709cdd3296236ca6fdc0b902b937be9018cea9baf05cc67e452d806a14b26e6cdcd1ba71f2c6d84dcda38e36ca6e5c19307fa4c626a9c0c3246935369b985dc9a77459c24a4d39817207ba672c0b907d207d24c0c981234531a63cb80a983ce198c21a92bb015241aa612cfd91f8a0acc74b4c0f8842039237ac6f5222a1dfa54dc3bf077a25fc31c4a4586b20d82474d38717cd1bde54d8c69148911c661286f6836723a423881b319c9302e6058c0e984b1f443e68c249a5b29045594d279f96) (ReplayFast.packedGroup 6 0x111404487f904a617f468488d501c20fcc6db864107b6077c3c5910f008a11d40b7889f299a28e4225944d017621dc6cd88d1152e17b46c64475868a0fcc1ed8cfb08e923566db80890ff21e2c0838651136e2e9c8dc882d08722f84022819d20a23aa4414816f10b645dc82687630ed2361c89243af8f164f043bd81a70bfa041c2c8925b264e1d8c1d7489f8346087c30247938f2624ba1fdc0890ff2094c2fe84450f2e227c5f08ba71bde041c02283fb20a242b443789b7119e3074070489f8f2e198404487f904a617f42c8843503ce535c5d392bb1c4a041c35ec651113d094e2228ceb04a61af446a8445157a2f840708d6107e6372c856886f1839094e46a86bd07ae094c3208be11ac20fd455e88071a11094e04487f9136226bc55c8bdd1aba34140b98253237210e469a48d5888a21766f783988d7b1114675844510ba08f435e839890bb11146758db70f1621746b0910f157a3864684485d90ba02243fc86510f16198c2c881e7086a374c3e287c301e61c243bc874090bb02243fc843d174e26dc8dc482d887a46e23fec75306d11fc63238ab48fc7425433f869a8fab0fec93847719a76256a3afc82d249d0d2e55b834b1b711d262ab929486bb060c1ae43d1879624ac1e846fd87de201a35fd367008916ee430923c8a7f525482d44ad84464a12254cd8f0176235223ac3f10896260c437860b1c9d111e6b18ddb1a1510061139284875f3b0c4b0434b808a340c9b38d5a851f01146ad84751a0509362a6810883b709141238308812b334c644824d17e9022662684450112076c59383790aaa0254a668d8b18fa33345f08a3901ae07646fd93c283b72af4044844717c102261478c4d011247cc1d78dbd1cee0db404a94cd195235844da89b9157a28e40ba81db06950ebe626808923e6025414794cd0b32111419e8dbd199a2af451c83ff02ea199c022842d03123c42147cc4d0cde089c432828f189a02248f98dbd1ac236946cd8abd09c63122147cc4d0403079c11388650cde19743268791235219cc2e385cf0b9244cc8a9937512fe04c409c90bf0ff902661ed832a812b025462686450802026430091f3016e31dc2aa8d8b177235845f08a3907b634240bc921110322074856944b115612b48a04099812a080404a8e7706da10043228599086e12a46b089b513722af451c81df07b61e241fb81750bd64914624881910c224441d880990696076c4e384bd03120c9c65085c32492095c3de828f1e150d2e62483f70f12077c1ed9245103221841d886fd121e0ebc3a4881d1156244432285eb0b3e1aa432c875f10ba23dc3b887e30f7a0d2c35f81910fe112a604a8e77035a10dc2008089189a19142c58d65158228f40ef83db248a243c40c8753095253b46c844a98c9a17fc4179069016e36a46ce855509c634a49778b7c8803313432691ad012a313473b87d9040308045dc8e8d157908060448d65158214fc5f240959b163134322864d1a1205e41f284a90c0202548d680b717c228e42aa81d90802484440c881d215a512c4558201095b36942dd8b0f0ae648cc64f8d9a895334240bc8c4d088a2af42238be10faa28e40ae866709522aac05c8045103e25a48ef88011b4a034c8f584ad1d79362e0448dbc99530ffc1fb8ca88fab1f541cc4d298cae4bf2660c6252329327e2378d8c98fb0ffc2008b9497730fdc2008bb898ef07640ef8bb8989b02245c4c44519d5111e0ba844694f302ec53c4ae787da1ec2421c56500c6210a53ccc7d03dd260e1ed8ae68ebb0ffc1fb8ca4892b2e7450181d91711076e1f28645089621c4439881b211a463c922921103de0dac03891ab0362260c0ed875d032a125245fc8bf02b928460bc817514f9199e0ba90a50b63459c25441258b620492223c18d088e076432281f3103a463c8b7463d8c9631322b1c56f24f912a631d8d3902b9125603084a886cf03f41b34291832e437a145c1e708624792044cd09092a0f5c145808903b2484440d8871052249b48e894cd18ed0a46684829101133a2c04491f317c1125668483e505163a2c0448eaf088a480c1bc8555092a0764703921114222064856889b25a6327c219906b0e3a1cec96f8d28892b02247458eaf17c10a2e74592b70113022453c8d0907ca36dc0bc828b0f1611145f08d610c7a33043a98ec285170a2c0448d0907ca29e40bc85e50f163a2c322844517c23584703849507ea23ac0228819103a206c36d87532782226c45588cb0b823b0c38e92330cce366c971846d0aaa158c6d28d8d092e416253ccd09011229e2664c4eb0e8129e62228be11bde0a467038044851702243c58e8b0c8a11146828bdd02f20f9470381d91a6a484440c881d215a22ac1458d5d198245043a985bb27f633241018da31b163b0c6cc428b9a0a02245ee8e07240634d2044c089051636dc2f28d090f16111431e8d6114f23b0a044cd0902f236dc14584450a8e392c95d85d303ce1e2c88783e514720114a66808900b20fe46cd82910ca64764a2a4e4ba5761dd4712878b221e0bcc17f8a3902ba36cc19380b9236e3a4c5cc8e70851736dc3c5910f1a123a2c4f694b91c9611140228d6101120d141454ec38ca648fa145c1df07ca0a2a67dd0431032215c4308cfa9b17462c9198ec31b151ed627185590f690c76666831d184d3b0e236860300fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19240448c690f9a342a0fec7b507ca1d7c0b9808901e207f43e687f083fb12a43da875f011217dc07885f90c9219b42bb88210f1607f402293c123a21c741f7941f179e2f345e88bb70c8e210e9f492f89043111441747f1811217dc5f18d9d03b21fc2254c7b50ebe03c42fc8089088a08cc89584a88f6b17e4410875f011203c400e87b509531f3425447b587ca05cc04485f715861924634925d105a01143b6913d194e203440788571036212c0f78a190176352a254c3e502e636742548a3a8ebf29f418e87b50ebe02242fc8649088a296c55f8aa503b21e2c33685550aee2ab4249882f15262974022877b24da513c989482fa4060e623afc5f9088a08cc895875e8f6b17e43da8821844e46a23dac0f1003a2b0c2fc86490b221d7c3c5912b0cda041c2c18c7f0ec64c9c3e087c50bb646d4105820d11e103c683485f917aa11142fc80f10f6906c618e8a3a81e32c0c0d88a03104206c458189cb0bf22c3c92e8b031586111448e8045105a03c40fe482181122c0c0d887cd147506c683485f9088a042c3da90c924ba06c42d8c31d1a1506c6864882124ba05cc41780610b6206c2417c31d1b1d2086864925d0ebd1ed611991a883fb065c044876d0bee44f44068857209a353c0fe8d448ebf02243aec7cd157d07f632b81fc8e9353346be472d8d8252d20bec02d02f90dfe1e4837e8dfb00a454446a98d4627ba028c42500a107a632281e88c1f17544d9459f8ab6344228fc7971b65128e095886a80e3191403844818052266a23ad3e50111110e10b8b3e86bb17f41ae44158fa202221ffc40508850a4ea0b829282fb1aa40be43fd8bee22ca028c6a500a10fe63ae872c836b09140da42598c1e1eb20f4c5eb0b3d03b60f490d301da096418843f78a6e0b745d041eb83d613b48d043d791421d221a7c3f902510c763e6808884a741a49ed8d9d0656369a111c0d327c103de2fc8bd48113022407b87f883b70c840944125887a1e4a07bc25322b6155494285f903b6049411180f7008a2f8418e8d9b08ea1dba18ec253161e0d3a0edc253250a04941168a388253191c05d831d0895049607b90c881e302a420a407b81e2076c03d40f781121fe407b82530c9217e409484810fb219b48dd9069161e49742aa8da5147204941eb8d61157a0ff41fb8d8d03be01841ff412584a604a424087d90bf203dc51c86490cda15542c891df226a2aac06985070c7605742d680b902de04921fbcdbd07ee3582240c0f704a619242fc84450cda4a145ea8b0f0aaa2f8411988d1069f301c6d241a59aa6054a07bc253025206943ec8437035a19242fc85910cba111433691bb0aaa19dc6cd84a312d2079c8ef87910eee160c6d2863901a603dca6b8107019a18ec0ae926909c625fc27987030fc62334151834f1902422c01d84810a3e05bc26d81ef09224c6c40c44a384a604a40d2925d1b3619248dd87d9088a128c3af8a390dfa36923afc3db1ac11bf612985f90c9219b42aa8dbd09c602ec3238d61157a34241fe81df07ee1e244f488191306492c44d8d2902264cea251c649237617e433b8437035a03f4417927520b6007456690b90eca1d8c34d8735292e176c9f6838c87ff492c0d88609101a203c8c7889b103621cc94a81ef021e112a0d2c47504a6069422292850466192412988d117c207646cd832b230a369440f93db100236341c98ca11086309a18ec87110ee206c41092c303dd09060c0920e834b094c32491ad0c7604a493682411b7904a604487f9063a094c2fc83ff034a04a220ad12b17aa08ca0d2c25317aa1052094c63b063a0ffc09481a514e62e546688cbb192a474432386fc834b2af40d28d08882b094c3268445046619c20d2cd9b034a2f821ffc12924ba36f2094c31d02520ffc31d82530bf231f41298be1157a07643af8bd529990ffe666863b04a617e40948b03299a0ffc1298a39089621bc8348b0f11362352094c31d025218ec120cd9b17c22af432383fd286504a61208253063a17e408594cd199a094c326847502520ff655e81731a11090612985f90c9a28e411386708253094c6cd8abd017609046d2866d27b615546c6806102510c7612985f9063a1ed454b841523e61864326866d161e141c6de81678bf21644326865d24061e2c3bd9045278218e436681670946003c0f6431d84a6234412984450f6a47cc20a892b0c9a24bc18e85f9190643c430c85910cba19b447b848b07260cfc877889f03b20ff4632489f97ca2de482287e709824c1a20ac2530f6a47cc2fc889f152e23441298a1704a62c3c6668be11b1a39846d281d9082a1c9c95a8472913f094c8f9889e925f17e41c99215045a528c900492b87ca0f5c9018d0c91ef25645ca8cd112ae32ec90183af065632fa46acd8d0ee2369244fc31d18fa094c44f88d1964e28e244fc25329e233346cd8be101ae02ec577431d87260c723dac2530bf2071c8d447718e4e27ca3aac65f0efa50c23a4c4e30e9117b60d1821f22a63172272c1730ee101e60ef875500f1094e222825319d511d61f28d0887f711a42358e2084a702243fc82530bfa11141fd8ba71ac226dc3c581df1b6e342432088d501c20fcc23a8be10bda4f041d7871d1b4a1ed410180df131e366c2728a390ec23a922f6c78b1ac21114022843f033a41443e188290ed252a223ac3fb1ac2) (ReplayFast.packedGroup 6 0x2e0c6ce8abf1b1e11bc0f440a9803a089c054878b221e22ec3269483044e219400187f9152601146a282911a9502a66b18201003b06a400e80a900ba0352054c0a9032a49744f04195832a02a400187f91562272a0caca19015302a40ca926d03be0f6c00187f90c8a01141f88e32832b02a41ed80030ff206548e8925d07de35542788a5a832b000c3fc8ab103be0f6c00187f90c8a429c0228ca7162e0572054c0a924ba2eda054c0030ff202a4549401d80ba035400e41918ea64d1a00ec01d0f22193432e8445035210cc5fe9423075a1f1411985cd0ba61dd439d8a6903ce3a446348dd3016e18e497f94d720aa057428582a28153199c022401d80ba035402e8195003a06c40548191008a199c4f041b1803a06440228667147506a602e8d0a832b480c685419194b602a455f412988ea1fe204cd25d1e25017604480030ff20f9451a401d8ff2000e04487cd0006192409491ad003a01740c893db20d233845018cf3013233da0c8c649000600748d68a030bf21924001801d0cda02242228129235a076402e8ce1032206544b289631a160ebc2c14195811217e400e812903b20174670819107b633cc3b7804483232c3c6768d0b19ee1e2c0b3d4cf1cfa1dec0224129803a000c06ad1f31739007604487cd0112000c324801d235a076402e85f90b220354094878b0cda4f6c834855502ce28645188a5d008a41143bd926d0922137c98941678bf2192433685550f1607641f2805d000616440b38045208a1dec93691d109220fbc9968d9303b632f20b3c3e5032a0222094c0d50006192400e91ad07ca094c51d40d58112000c324801d235a01742fc859102521e2c336819102ce06c4044800300ba19248d6819101aa28620b3c78b03f617e42c88b0f143229740b341918bf21924336878b000646b42c88191035206c682293c10a86160a0d4c19107ca01740448045032b29743b78d4a83231e2c0fd805d000617e42c88b0f0322059e022904502ce49b40fe419181121db452e9051033a353c19b8d448253000c32491ad025206c20c7c20301be0f5c4154129831e36740018191003a0f9402e85f90c92358c6c783f50aca04a419483931851063e0018649003a46b402e85f9031e358c6c78b0f011217cc1fa81d903f60f946d389430abe124ca2c87210992512c3fa882b1036218c190888911424dbc23986150c12139c1d881f51082046490c41918112007402e8d6301ab2974022401d81aa000c324801d235a278206ac64901aa4f6c00180d520d201742fc8649095a2f445e78bb717c6191c05d912b13d2207c44b819129dd035604483e500ba000c2fc8649088a0354587801d127e2f3c5e68bb717c624f432380bb0f1644ac44189e9075e258440c881d10360114a65875310ae230443883f106e206a4225824b16ee0c544a240d58216000c22280d5095a160c1bc40d58212017400185f90b22111406a801d17c606543c5904502ce07f69e086cd19910356084805d0006192422280d5237606562fc864917c624f43c581071d861d8c6c387c10ef2415457340d5808a042c2228ca723762f8ca65843f172604145af8d571db1017600e8791000617e43248591011203543e6866d0ce246b4083855500ba01149018777034e270c68589bf14762f8c6ce83e503b202ec1299185215e160c40f8ccf0eaa225c34d829509de1cd438887130a02064623681c70b59017606a80890f9a192400191ad003a01744f08a03123a247c51d83e5111e06440ae405d81aa02243e685f90c9219b42aa8003235a007402e819503fa25944b18495111e324a0fec0d501121f3402e819503b20f943ea876f0642267c4ce888f197106566858d9d07ca1dba02ec08901aa1f342fc86490cda155400e8b9d127e2f3c02e83e5172635541a7419183b21f548288319104e2b944fb40d58bf20074324808901aa0114901818f0f9a19b45878be30aaa301c6d3418f8006285c0d840d58bf2000c50b801d01121f34587863b0212057406a805d031e28ec48e888e831f076419387d480bb01745f140d582ba18ec2fc8b0f0006285c00e8445067a03544f089fd146203c618c820481ab17e43c886490006285c32e8d3102ba18ec338866d0b220c9c05c8ea7038e537c30c87a50a0e241c151405d927a223a00ec4ad00071924222801d1146192400e9483000603c45618cf312c6280c32380bb00ba33842d883db03be20b46318c5f2899017607884a90007007432484451146192400e9483011203c40fe818f1cf21f340b980890bee0f9425285f90c9216644e089bd1b3a28ec6b186470176077c8ee89c72496206440f85c10322065402e889b112e19b49ed85551b4e138c9f093d50a060354001418f83fa0224324801d290603c456185f90cba31a43e681e702e602242fb83e508fe16444df8d9d147602ec0f7881d10a2463c89e8ba5008a063c934842d0eee1f8c1a187fd164907f6324801d290602241f280f11586272c55489250c8e02ec0fe875d1526497441681df008a4af4653944c83fb02243248c690eb900760fe875f01e217e4324844519e633b400e8b9d063a342c3c5912b0cda08cc2bb8cf7105e3384047882b11424be438e93c11dd500760fe8ced0ebe0224078801d158617e43da85b119c244ac92e882d044e011462f875914051ed60fe80f10953)) (q (ReplayFast.packedGroup 6 0x1f345b1837116d50f9651b8a390f9628ea1d8c11f1ecd0c96106823a8647044c71142bf99f20afc15e8ee2851b3e8c241832309de120c017909b18a1015e02b8c5109de0a32191c3e502ba0c8c18b8fc904d2314424180a111c2105c4b68ec909be257c3dd84eb064a0fe4a2184fd07623f0a27ec14308c22d0a192c15d07ca0c944ed44eb9f9231441f288e11c6209a44b68ec91f8e120c05080cd1e5a050c7e186fd251e3f0220bce3104e23f121f2c3e5082e13ac7188fc91f8613f4a2083b11d9113f6251848289df04ec79644eb882e0f942418c511f8e3f247e18e310de62b5c0958ec915c20fdc13c8f86882f120c1f28c51082e38c2146c28d005e38c226fc2f50f3113263e086d104cd0f967d18fc907ca120c628815d09be3f1c7e186f315c209ec7c382c507ee2c042778ec887cb0f947d143f9a12e1f1458243e58992120c28c850b0a2e13ac1f28fc91f8a3f041fc8ec889d71324241851709ea3f247e38fc10de61a9c27e8f87187a20cc461871487cb05747e48d7718a2120c05081311be23f1c27586f31f0e13bc1f2853118dd13ae33e8c870a06079c47c44c98906314427584c91f46137e66c8fc91f8e3f147e186f30d3e1adc25b8d3d11ba237c41888bd10fe30f42408f871f8200dc26f8ec9059614dc39544df848e19f464388db009e434c386837d07020f3a264c48309be31442418fc91f8a132476483f91f8200dc687828c87f312d41fc450385ee4fd2275cc510906028427385030906139c2758fc91f8e1bcc7e183f71d920b140ae8c510de613bc5804503a026405c0678b51006e13e480844fd84f62b82278c11f02263b72277c6c1056e0bec6ef883512bd0f960ae8c5109de40fc61e82c507ca20dc378886d053619e417d87bb12bd13be7e486f307c913ae570827b1f0d0c864ed8b0106422d0a273cd0f0199137e4808f52899304c406644ad800a099a254c6ff05ce12569a984758f223272239c6df0a7910fe181879488632a443e94415839a08f21fcc0290d462ffc47f8d3c87b713441ed43f3805e04fc77343f180522f6424043e7923628b21f2cc3d24fe1cb21edc14b0b110f5e35992ce876314dc5ac43af93b62d2c0308a4a870f311462043718c9a4d2206fcd5f1a6e100c66540db81b62e5c06b80df143d036e4ef8bc101b62e3a194c4e306510d9e85b85250a5600dc246868321b10d3e849851521650d0e4628504866f000c6be43298cb62014413889d25c90c7600189df01762efa000c0011ed50a4627590b728563912147c5f90c92456c9428bd5028605340d8428b864a3ca2129c57109d250548ec424b82ca2aca10fcd6708de35aa0f4c0030172030450e41b198264e1c0cc90ba834b35bc3938cb0815305d453c40899a42085a03cc425003b08a42304003803a01e40c98003088a0694054878b0ef605743e183ef0872384c98c4079882a00740d78003088a087c03c80a90f1602241f68bdb087a443c0f44089875a177c1458bda80f3000c04487cd049601e46488b91194a332c3c5910f0362326a03cc44504960fb40ae821f003a06bc00180790f1606944d0910f046e18345da407982ba0c6404487cd003a000c22281b307f2357c0b989830c1601e2125c01d035e111441780a880f30fcc03c42059eda0b447a542038eca1f220d8c3f1003a065c04485f7294d0696870801d882a0072077c4e90ae203bc0d2412982660c4200ec0890f9a007200fce47202612cc808401d843e0074094801f040a0e4c3bd878b2516007400181b10ff211d468141b18006340c00193b903b206c49d7907f10de42b466382031b422dec22289ab075d04a600f80a904a604a41254253808a000c9dd8eba84a3050409e81d48497011404480031ab62974681401f8006007c5ed4129800610cc5d389ab1a0646e4094421f87ca000c681401f81121f3400f41fd821203cc4c5405d9c8e043476a401f882a007c00e820500ba27b40018a3680bb007400f815d040a1e2c05c89ed07ce198c001844503fa0fb402e85fd03ea3a3a0fec003017207f402ec05d0ff108160018db883fb10c40f3879729ae0d9c084882c83d32d7c147401f882a007a06ec25124fe1ca200fc15d003a02a400f94b9043e0f9c22283ed1e59007e054815d0cc600743c581e9003e000c0fe83e7088a0cf41f68f53038e074478780dd1d4e02e451b40dd888a0fb419e800303fa0f9c7e981f51ff61fe40bc8cde803f480c92a81cd086a079c3c580dd088a535c19e8e2525764dcc3ba851f06b2007c29f8b99264e297c15141fd86320c9c4fd41f5819a193c69841e981521e2c88790ec83b7319c37441b1888a37ba0d4c59d0b8a4be2054c00317110176681808907ca23d200ec00301121f4455b40038c76000c32680a9235a017453e4003800600745d987f8815302243e680a8832b19143238d9481ab2e1c31e40a980ba280c05481a9003a07ec22283790aaa1e2c9e0926d03b203540ae89a1019a0cf419380b90fea245c8578dc5046619ac65e8543208903562aa801d03b215bc0ae80b90fea42bc65e40a9803a000c3fc80450c8a22fa00ec31d0c9a00748d680a900ba2e72054c64d003a520c33780a901aa1e2c887822710ca05fc38e86730aaa000c3fc86450c9a02240228387154a2ab4554849308de167497684fc81ab1934a4180030ff2) (q (ReplayFast.packedGroup 6 0xf1400f8fc9058a205c61e448980b200943fa8c5087e31a143568a44878b314438586c3001a199c639401fa02e404c808801f07e1016602c80250905016601280c9000633ac3c587ad0f62194c328936b00b20f1409f813b0c7635aa1e2c025074e0a1402c802519d61e2c3d886510ca61eb49b58621225e0f1482b4473857a20c21e2c0c900061f4c6b58d0f078a04b431d43c5a37a35bc2ac8fc280b333ac3c587b10ca6009406486510ff2000c3e98d6b0a1e01646734323821e3b0216cc67920250b5e1918f52804b3e1c2398025039f04d47964025874e11cc28381cf06620cd4085889d106205741348c2505ae0b6438583c71b6a3efc00380ab078a09f438a815d1b861c3c7188e8f004a37c45988c9d094a12dc25a8fc31f82144c4e48488839f0cc419a8831027a04bc0a281411d7e073c711860d1d81141e23985b115d511ce3af84730a0e0b9419e45078a0e0cf21fcc33707f1141e283850f02ba1a7c75a80b907f11a7e1d3847305c60b9c15b8507113a09a4450869f04fa143c1d382690e5600fc43989730472378c80648a19dbe0104450450788e622741d382691d7e426c19e802f056e0b94171872b007e141c81c88a1a0760b6c815447388e62baa44fc89f059a3a8408d9002913f40a408d8eac8f330b3c7504473913a11cc44e83a7113e3b843cc900720720b3c02085078e2a141c418489f8eba22741d3889f007e3f1434f833d0a0f09a415b8973019a141c806489f84fa38c216ec2dd12e5227613f83a6911f05047b5487793ea000c4e848739d020434760487190e23ac40868edc90e3046c08a8e6890d73b74167900290632c040018cb08c1b045430682b705ba0cf40a08f6c8c1b1834197833513f9183607083310a1f276c0018a22857b0af428743a7906221ac1d380c900063034a44886f29621832437cc0d0d0f52242138cc2874f21ac61088310192000c6068c272912330c2f79435259a409c9a483ef008a2fbc5bb86510ca606742f486db0ff20e9c34381750456299216dc6f30f760b6c06e486b9f0e20c4435860b10db2cbc80a486b90d620c42418df309de1bb42698df1005e0124a48486b9062212a428d21b2391212e4708fa280d300fc0344841906a394405d83e4906f154c2c348359b36365c3e58d9c90631d7c3bb42d985b60b647e48bf91d911bde37b8a749057000c5254821829a3cb23bbc77709d61ff431e4805800635aa3fec26f028f051c79647f5819a1fc63298b1317bd1f8e0a08f2c8fab30340018ae08fa735e43e4c00316c51ed6229802a8eef1ddc3da863d8c7a000c60647b589d609ba3ccc00102b911ce06684f509464c341378e31006e11ca3c6c26f0eef1054796475d8eba0572383ccaf00062bfa211c6cf1206098c00792030e89014e36783731bca098c211877b00a61f0c319870714b11dbe09e802f25d11d7e22f8f2c8ebb117c51f449b893643e2081c04f02051d662748c1e8e2338fc1668e52896312c438844739f8a3e1c7e087150d7612d423947359cae38440888e168e5b073c7f9472b9c76396c72e8e171ca61ca637987bb00820372390c4b120621c4625b8e5485a70b4c38844b1896212cc72c47158d3e3f1a2d8c1410b610b4e1698ecd059a3b42169c2d905a63f8a388cedb1fe20b3c800470d9f263e1c1678ec888e311c460546fd851a1b7e16a8b7f04090b7e7e48ec905be3efa137c26f1f0d1b767df84571e591b0612f8261001e3f9a30ac50305d2294c13245c58bb6525a137cfc504de38c2000c45f000108161028f4085ab171416a8ff7059a40222e2d001205a0b447f8459d8c5e19849b187c70b9a4e2a16ac2db05aa3f8a16bcfc905ba3b22146c28d1fee3f8c16b8ecc851b0a3462b82d11dc50a3680482dd1da1073e81a82dd1db903260e7864d0f621e4414686150cce03244ba86dd166a1e2c5b585c50e5e314424180a105fe0bf4360859d201d03261468615039e19343d8878b0f221cbc3338c510906183405082ff05fa403c06486dd16d62cd4360859d881a167456a46dd8f1a4d7470040c9801a261c06446c1805e42d414293ea8d6f0bf43c946a3856e0be47f48b2f008225ca33ec5cd0759017602e8ea68cf3045476a4615839e19343d8878b0f221e1c146871d166a2dac1fc8b690ed6282c525861515c219e403c8ad5081a4ccc3de467996021d0c18f83b713b518560e783f916d219343d8878b16d61dac3c88b350f0e0a3438e8679071e01e40228ad5080e185233cc1cf0c9a1ec43c8860d0519073e1fc8b691ca2409ca5891c715aa2cd40228a5d162906fe0e781bf0bc119ae5a0866b0fa21f3c5b6466b96ca1f345b34667848e314231ecae315ba1f4456f463b9ed63d9427c8f668c2b32cc970460d98a21c2c6cf408b801e001c045460b9f0e09b47e2423f9f0e08fc76445c5a0d21d0c5c3856f22b618f2209c40708262eda24dc663093516c6000815c8b3b168c10e4565934214ba15ec2bd1da20ae476642bd857a274a2b1c11f02323ac21d8c3b11c4513c62788e57022e385a191c3231d8114fe7c38ec91f8a1b747e540dd8d820372298c7df15a914ae2b185cb161d141e329934887ff06741ff4069804a01a2281c43926c50fe61fc8b4289fb449467544eba3f633aa089c1131c22043c70b41138226046473444df8f962daa1fccb690fa2) (ReplayFast.packedGroup 6 0xafc22a813708ca0c4423a42bf88c210c40a742058002004c38283e5040a11842328b5b15290a36222828d07ca054c053884b051a0afc0dd42d58002004c382880b1ff237e438d846106221444096913504690b463af8cea851b0a3416890130ac6395a168c11b023a391a15fc2b71f460cb44238f871f921f5c718428d9d4e158c70842058e0a37e4a1580a7007d05f6329867b18e904c60ac857b2459040605c8e50809340dc78d817d2039004e1028013051a0ec415f804902620402024c04900260814629828d0086449432892310b9a299c06742bf88aa499a0a3c12d1e5904c634c814681c7460c5208a448027004c1028c530092000415f8ceb026204b409586610c5e1e2c892828514be4f042e685df0bb64e7426b8521006e22543d783992122479a009c28d040a314c000801307620b44288851b02020af416a809d0852038a080c00118a6146c66c91250e2e1c644a991b480270a343178661040a314c00082bf013a499c3c591250bb60b4438b87190a4650ec009821102010dde2e683768763109c185430d864a0ec47a9428d851a33ac102830d1ff90a366758205051a0c2a168c20505a10c3616a814708aa1a62146c4551e5908160248205066a0cc41fb4205840a0c34146815d24ce108e22b83f8840b08141fb430d840a000419e828d061a027406685110a36409c071430d840a000419e828d0846146c933804904d20c32211c20500020cf4146804904d20344933830d88ae0c32146c205051a1b7c7fe428d840a0a347fe43f78dfa0382102c20505de499c024832f19d50e1e6f38c7b1b8d044e13e811281a311dc1fb86210c660342186cf6d1e823d2c1868f66840b0c4c024815d065e33ac21e8205070d0fde38d870308ed0e1e11c83f8856b288c51c87d1146d08161978ceb07f6000489287750ef2015e15a905501990126024838718a60fdc02b820517dd015e024868700ad0fde1c3804913ca314c000815d019a314c28d8cef184215a466d856d18290fce28d8f08861b1bec1fb8ec080930e1c629884b09de0e1c629884b005e032402b800100920c34064884b1be61a24883939308461b1c7e185931b9237fc702855113510c3675183f30619108e88386ed09a61b121fcc9491d010fc69c9901e87b7281c55e43878ebe015a186c30d06161094751809d1796040426984c50ada0dda168c0cd18a5015e31e805709d6032215fc2bd061a0382102c2bd025a08120a3cfe91ff60b4480c40c98c1621b47f4405780ae073c1a04057851a038431e8ec90192015c3fe40c98f1a015e0648056815f1aac2eb80ae81931f4c00187cf23f62daa02bc05704de051c3c640af87b61344284883680af3f240008341015e015c4108fc2815f1aaca2193b31ee5015e29b8d6e804b012c0e1839103a64eaa00fc2f5070d0006000848318a2028405780250192000c00f8057057e010c1c7878b07e20fe4a58874487f331443c583f10cc2120c05093430f821f149bf86d10852099c00881ed13910fc617c84270f890afe1228423057e109c28182f710de11843e387c521aa0fec09d81430b9a1b448c38c37082d015e0008c51090602bc012801f053e0fe41f880430ca2015c56d43f9a9120f1420b813b08c20bd461a40af8002120c6288ceb0192000c6bc8025003e0fe43d6872f0f1617bc3a987b10c42194c328936b0ff242d40018d6b0f160e2c0578d7904ee13f49e082f50b9a176c36880451962099c027804b0aa635bc2ac93150bd2087c5e384d702860852012c001004a120a211c2bf268650d447242bf85f2108a012c0250002007c85a8c50853f1b3c17c911284c70afc7134025800231443fa800119d6009400f8c5101420a7c27e878b0da212b4524402584c6007c012800118a20fc612d824505ee0fec02186510f5a1ec43b2914e84c7007c000827705ea3142012c01f004a1b3c1f8805904c50fc600f802500020be462840258002007c62883f109ce009427884a500bb012c02e926089e34d0c7e9402589ce0004628801f048a1b244f18e1d07f600946e844e787e20004628801f05ea118493383c50912129620b9488891307349a74417882e3e8a1f8c00118a2007c13b82f507021b0216cc4f105b2391a1d3c8731c45044e438873480030004139801e8003007c00082e102260e9a1e2c6c913ad0e9e00f800105c225b419c86c1286a3b247e48dbf0db9044e3678023a8e64d6a000caeb0002223c011405d872238aa029c77b0691008e00f875d0045009632989188047016419e894b0682096c46b4001803e044c00086cf05da008c19a814504c633fc367826300a61d643a14023803e0004176805c800316c400f8001022609140668fc9004638c47f7804b04ea1dbc251833b0ada0fec76482e9274a185401240239f8a008c02ec2730675008e7e486f3019a13d415b82e905d63efc02e88f3004623b47e088810a79044e00f8273022509de9338cea822716c41a0402598723efa000c15d0002009202ecfc91d923f0ca2081151e3101660028a84804b007c13b84ea803f3e1c012801f0905015e3288b12807f044c02e401f80b2007c01287f118a1007e0128057074e00941428059004a007c62887f109cd007e244810b00b200941d38c5100860e541c7809b0fe2314405080c9000609a45209183019e38c41f88037007e)))) (q (q (ReplayFast.packedGroup 6 0x180c18640c98002004c37f874120ea1b9a057c06f01920a1425180ae819301bc040800100661e2c0098521016602bc18387c30dce17342ed8808815f02040198001002602fc38c81bf0e76042412386b68103000403780af1ff202041428967016b02fc23940818002004c37f80af0e8201bc04080bf00661e2c05980b50dce03840008ff90a9203240e883770f8507462a4809d0f7e013419290d703a2123c40440c99e823d4c15c8f4a816b02bc05f806f01920002057c08100de02bc142896700de0a1456b80b3017e00cc18482b5087a02d44a2823a816b3d9c1488f528103000405f806f016602040578285027604ac05a88308103004c019806f01661cec0578285010204ec0c38f66837f0c24219843d087205563e9804501f204de00187d116d103e66be8bc71a82297467340b3800201bc28d80bf0066004c0598585163e1cec064cff902a902ce000801300de146c09f9171050901be629801317f201bc07c80bf015a0ad2037c0f900de00cc3c580bf0cc2000400986ff01922c7c15a803f0d7202cc15a803f0f46105409b8ea7095e1d220aac2bd01c103e600080130dfe00cc330878b00de032462980f9017e41245fc8ef714be05546a68f90830f253c6c48d970aae368207cc06f00661e2c330800100261bfc07c87410d860324873828482931fe45ae40f980de00cc00080130e6e15142ba86e7050a01f405f80e1057a00cc4d083988193314c3298df1193901be05f80330026000439d80c9056a03e42c2806e81f31ce439d86ff0e3203e43ca810f848e314a07cc2fd18a5032600980330e761ce405f80010dfe03e40878c53048e0bfc3ca935d0d6203240ae410f887a0c1c0aa8f9102a503e600980330e721cec00086ff18a6091c17e87950e32439c52f40e390d63fca06bcb9903d902fe01994ad1e5902d615e8ff902a902ce8d887ae815f00048b8801280df314c17f80ac808f0fe40ae40338002043c675803300de02bc0098cf518961d0c2a486ff0e7e1a3c34886cb0586011c0958284808f02741ca80430b220a14023802f010e17ec24d40af80de00cc00982ff18a633ac019806f00260c1c230812d0002043c0218395019a148428d80af051a0a12057c6ff0d861cf437385490bf62022037c03319d6043c009800100861644328806f19ea3ff41f882bc80ef061c34d406f99d600cc00980b518a60bf423082b7021e03e402186510b220e5406b844504d200040ae8fb901c6042c03780770292040472880af019202cc05f879d29b60a4c0ad8fa3065a08fc42240e38ca2164437f83e5015a038c28481290f3a1e448ba817d053904a609494da81c7412423f8588816b33ac08780430ca20e5406b80130002038c2908511051a02d479640e380862a0404d8395071e412435880e281f3035c141810e81af00cc087801300020a1452f86ff0d86375c39e40338026043c675832f000205743a18ffd066a0f9437f873f0d9a31e406b9461183213a432986cb0d221a3c67a8281008e128c293838700660fe40df80a5010e1474265897101f208d2140c013021e33ac197800102ba1d0c7fe833507ca1bfc39f86cd18f2035ca308c1917e6117c229838f01363d04140889f0e210a0604e8b9922120d6449940d789d2194c83a854d0a360cbc67a82d501720cd414082dd09520f1c6da8dc902fa44e406b8ad485bb108c16942d59d3e371c73484a90f310b0e5fc8c52853340cc72b84b5205d04a65ad8638821f004c0009165064502b6056810f025102be7538e9f015e3aca064cc2d270e0324693853f0f061a843518ed4851b00bc063817d18da2a5a126c39501c6026a080c46908d60932056c2c31cd1004e00980010e0a02b4080828d268611942138298851b02b4000801324ce0a3405382fb03750a3605681010002004c16a826907f61c1412391250eea1de48da815d20aa297c9ae86b106de0a3461642d582020b4627580c90c790a3616a87831a4d04a676a8111202504060568001002604049a188d924cd04060008013048e1c140568c1907f60404317866124ce2364171879728c60ce407081bb193a17342ed91b50ca641ec359827d09b61604396894f0fa5040635594a4815b33ac16880ad0002004c382815d07620a141ca838f00862a043288101014e011c094942b0a0a11843c88b5b231a0f3c358904f06b21c6c54b8c008203010c3288a810b220e5438282dd1f720fc4188845508360a3408043f18e0a12521d8c0ad06470b44064948885bb3fe46fc831085ab30b434e86b10a7e3fa480c8ed500820b72161cea7022e3ac2148c1171d810a0622f83a682fb003c89b413786463d4a080c09b071e1184a158007002e0d640c28360815f0b0c73440ad826e0a0c00086ab00261c1438d8653015e04dc675817d020204a405683f10dd904060008013015e04dc675817d02ba0f940808e8e82fb02840178129018d02be67581370002004c3828281220a194ca4e80af0666052c3878527099a1bb2057c013000204dc1408c190e0a44140578ceb293a1bb4266862702fa31d431684ed29260a42087c11d021e3b72094c705285606ec0948460857f2a44188428d8f3a536a102cdcd0b0104de00086ab002633ac168884b2912010c1ca859105aa0a344259489072a010c2c882d50ca20004009870502ba1c6c7dc8509040a) (ReplayFast.packedGroup 6 0xcec0138033003e004c1e2803b0092011c20b8de52912471c31e4049807e0e9c22f833e80770ad41f291c70691007e00982730002007c013804700760ad416b8bd305b1011e01980011ff2009c131804913f900ee0198001003e009c00986ff0d9e1d0439f91c7005631046e8851b0eb1007e00982730066009c000803f13fa0ad41f294b1003e4d4c131401f8026009c01f82b507ca471ca58802b003e314a019c03b002600cc0138273068100ee3af8033806602bc0238cea806711140578033004e004c4378417009600ec9308df31be2009201dc013000200cc0578445259a21bc01383e5082e012c05680b51be6314c17a8461038a0734046949f010a01dc01d86530a1214146f88791025100ee23b8621007621047289085042d02d617c8c52815f004c13c8027000202bc67582b505b200fc28d85850e760342057c02700024b341f282d9165200fa037c3e7146d00ce000803300261b24883404985b2146c068403384f6004a013c0490fc6009c00980b5015e014c05a8001004e004c37f86cf1c8201bc20b863d0066330a05ac027015e011e3308013259a1e2c1c580470c5e140c892863d09d6173420b804b2755011e3c592cd0026000437f8303008e1f0c9ae863d0ef63c5420b40af804e012400983c5291213bc20b406f8d9e441a024c049004e004c03780af24ce0ba402940af80de009c0578339015e01bc024801305d23f247df87bb016735fc0018b6a815f01bc024833308a60b7c7fe406f8092009c00980af00de014e0299124815f0124009806f24ce0bd4629406f99d60124013801300de02bc2ce943508aa30fa057c06f0092009c00994891ffa0f14040c4171c560e0416f406f80920fec0138013048a00040378427286a1e4c34086ab19860994025841680df01241fd802700260914000806f0ca61c640ae8c5305ea11846f88fb90456394403b808104ba453c82a87af29b62a043a99147042e075c487408184560e6a03bc3db156d01be0ae88351ca20304747404980261b3c00086ff004e0124176873f05da37943bd824322b10126009802718a6008e36782f9004500ce36783850606433a013c01304e6009a014c0290d51009e0138033002600043c5912524ce4f04368804900de0bd46f0843302a901be070826704c6003c0dd40498002004c0138033224a1b4412283fb0eea41540ae878b27824d0c966935304ce001400780cf270d011e36782450e7610fa019c013004e00cc0238565002609e400086ff0d9e009c01980470e821e2c1228c53175601243e1877b0eea099c82a8cfe8093004c1228bab18a60e04620801101de33fa023c78b00261b3c00086ff048a1cec17c83030f2a1f0c359935d0e3217342ed815d18aa09e426d8581016a33ba019c0130d9e000437f8027048a4b3401591c70e821efc620801500862a0432893270d624702013c0010026009c4c58033008e3fe41318ffc808f33ac0008013004e262c0198ffd04f2053c22a80471daa3b8c1648eda808f011c80c8dbf201d011e16582c7205900ce12286ff0d9e2e1c5f9869a804f33ac023803302ba000401387050e2e1c0c380830f084a106c6f48df1009233bc2a7818708aa49da024c143027e010c32889c901ce2812013c01304b6011c12b82450002009c024827908aa055a024c51b0e364394358824c808f057400080470e0a4e1a023c03307f6004c12d8245000209e402181531502194403b905503321ac423f85cb040900ce009825b00021bfc1228303053e314c675802788c20e54021814315021944080905500ee460c9b04013802602fc3bb8013017e0b42009c0bf002601bc0138033025e20f2019c001002600cc05f806f004e011c3c58101009204f404040498002004c01980bf00de009c02381010f160124040c33d0e720bc43e1877500ad0126000801300de009c75f83310282012427a8521015e02ca024c001002600cc05f80471d7e41248b886b301c2401405a80e2808f051428d85850e760cf2013c06f017e020419e806f0002009c60c8135008d009e040806f017e0cf4037827d004e040403780af010200cc3c586610002004c37f8113048e0f1c6da870f000e02ac4e480490ca61c640f592f70b921b3426e404980661e2c040806f02261c3c3308013078e02ac4e48db51a9a001c0138151021602bc13480bf000241243c08c110d6215342ed82370f8606bc0e383c106c204ac05a8049205d04ae8198ff51d663c7472c903108f240f2089c081017e1c3407040c99afa000c5b440b589b212c46b38d8d0fa23622013c03300260004040802700de1e04329814d0cc202d46ee84a8816b02bc037814b029a004c0008081004e1e0427a851501673b047b48f4b1e82388c7b282cf1349009e037814d029615c401980af02ba0004037801320921e2c35887af0ca21acc13483f9078e16547b48f411c463d947b78eed0d76009a057c27f00dd020603780330f1602fc00980010e760cc417982f1056a1f0c2e685db04fe044c2c285870a2a09f426d406f806602fc000801300de020436187370e723fe441882bd050a04ac9e3408180de00040578ff901020a1425180b481030204329806f006619843c5800100261bfc05f80af1ff237c4820852301661d0406481470dce038415a88c71fd23fec166900f0f7e0134108925b14c6)) (q (ReplayFast.packedGroup 6 0x1240778cc5146503be06880e3009228bc0a3803307aa19341f58a0b08b64b1450d815d139a03bc51541478192038e01983d501c61934019800301a2054c8d681510ff24a141138d6b0c8e000c1ea8a9d178e17dc0a38ce682a3054c019800301a220146bf86450b1619348fa91ad0006034454e821f00e2229c673922f178e19bc100815082cf166400181750ded054e024850e81df077c077414782e62aea077c46f02ea01c4843887a80672da401980d107aa282c22d91a9162a4a142f182170eb62d445258177141900ce0198b4280930124662804914160124077813d042e0344085818908b603340ae8123119a05e4736413d941603445a9810b0c9a116c93d8b15019a2bc410b8a4d03124b144668177169a01842378e0b098e39d2077c0491416012408580d107aa03bc1f5864d08b649ec0c480cd02ba085c9628555024602f43218133149647b40fb88ad0c2e077c44b8a8b09fd04ce09181771cdd03be02480d107aa365407780d11b2a0124085864d162a116c0c492c50eb6291c5aa8b4902ee19643b58061036e065c590838f011a386a024c0c9009235fc024813d0c020f548f980b71686051c0a98bc703b2461449d881f1002180405b855518c2359c0228cab0265051e024814682ab2e6c47a80ac82a715cc5e3832b1add04f609e83ec82a335045378d6e828f03446b5413d8192044c54e811301a20f543268c611ad602f45a185f719ce05cc4a383cd03de01845e38819103a359c44d918f27b644f45d28d6f008a170411191de8227012406440d1822603443c280c8822703443008b0f0c9619b42aa8785235a41a40898003027a051c0ec878b0a1e359c6b7815101b2480c095804482a3143c6b38d6f02ce35020a3c1130006034432591bb0f0a2f1a09ec11320d2192c06891ad0f0a46ec3008b0f02520764001866d0aaa143c6bf8d671ade17cc1038045020222248f4813387263032089c0d10f0a044c5a1412b892617cc32d819d0eda184c94f41138c9603443008b0f23761e148d6906900661e2c2878ad516962d6408980450ef6480c73e81e11669044e2f980d90e8d03c64298a7481a3034408980f110ca08c406a4113949603c606880f110ca08c406440f181a215f48ad812b01a2219411883ed01a215f48ad8bd50bc617342e38865044e08c4325906902ba03c437c8b0b15922cec0bb875b0cb6064c0db876b0eda2c72078c79107aa04cc90183ad25720fbc1da91d9022604f447d8b2315fa03c45ab413d960e2bd40788b1082274e9c04e8ac5015a2b1c0898ace82670f54099813d0f9a2d8209ec13d0eb61f3458c413d8f9a2c64a0c884f0fed04ce3e68ad882571fe44328231044e0f545d9812980062f1a093c4390f25044e3b68657107d04062db87bb2895039e52580d580062a72068c0d501a2192c2b7845b0ce5035606a80e7157903be0ae84510245035606a80d108b605749428123031205cc77240e781aa03441ea80e388b605749428123146a085a01cc229007103565258b6901a241a458a845b23524a142e6821716964e7c5ac89db00c2195c0bb875b16d61dac0db8197008a0e3c04686ed247638da068c64b20d21974068852b0ade13a4587867322b62ba42e385cb0b9a427c106820901fa456494680d481a303440018a9d0a1e41a406880e300c2000c1ea8c6119ce02e44a340e38006359a068cb431496034483489db169614c45ac40d19496276c06880c920d2456c5a585550bf2012492e878b020e042449b8b59008a04940cb8321024e20c2068ca4b13b603440648061009249745ac8b5d008a195c249858b07fa20342c740d1a0d22d2a05fc76b122902d60cb876d033d02be177833c815b2f0c0018ad0814b277c00189ce813b2ef40018aca812707645d840859dfe3caa040c683150d01765fc809280a722d43ff404d8e4e2ab2025c433166d012600180338f9a2daa013c6430739007e08b811d1c11004e08d8e66800300cc009801f00020bac01381cf067d00ce3af8000804f000413980128003004c013801f06e6012c0298001006633ac5dd804f009204cc052805d08aa0df46298a131209012e0198013003e009c1b9830104ee0bdc02481330912314a019c013004e007c1b9803300a6013c70e84a48067004c00f802706e60c0413b8027002600cc9669489078a105a019c0330026007c01383731776014ca448ffd07ca0c7c1c88e4700be01da019c013003e009c024812d0065012662184608067004c00f80270002314c17b89e3120a537420b84191985009e0098279004e004c00f804f0092012c9c7803319d61e2c88780808067004c013801f009e0124025938f071e099c36886d30d1e010c2c8809b072a198c528809d00023fe412290271ffa0f940198a810ca250ec04285890a9618cc62780ad08c2013420e911528be169c49940ad80ee115471e83d11ca201841a58d8d0f96363a042d0d70bf6299c2d1408183f21322025c01f028e012600f800118a6253400940478e420a6201dc003169500ce37f9100804f004c00f8301060a09dc013801304b6007c18282f70002010c6298a811652336402b40278026007c180830504ee0c0417b8c5b08c1007e009801f007609d40198027067500ee009801f009600cc01d8e411c3a1b3c029948901023ff201dc01304f2007e0198027003e) (q (ReplayFast.packedGroup 6 0x57c22c89330421057e332948900be0884079828b02b903ee02f91390cca03ec226816882ab08d410840fb80be02a489c8221034622d410d835501f611640af948502aa0b941d1812882ab199402281291c9a3ff207dc6652912017c11081a3128218940aa821b01fa27ac08488b5223603ec010929b042e03cc0549139008a0844094854105162d3c64241558cca5224079815500be02a41108665008a48dc7fe415580be250431886250442068c10d88b5021602a43318665048a06d4027815501fa166c9d5929b0c06072c10b94570b0e3bcc7bd8f571c6a05e41388bf683b738ac0ed92372911076e054804482bf0bac0da40f38cca0f9402f83950152017c0af807f170a07f411091390392074c07985ed137e1f2c4db415f80be44e4332815f02ba116400083e1033f0fa4670415f80be08840548b850cca52240ae81db128222d40cf86250c62057a0edc665089a00041f48210833f08840da87e682d308ec108415f8346198c37692430c061bb42dc86c503b61dfc55984c302b103ce0d1866303c61d5c10a835701e61a343a6819e81530e4402fc20502be1994054805f047a08940b4898103e5089610286650152017c74242058cca017c675416980be039a0afc00319ce017e813866500be0fac0a8c00103f2084202fc1ef00be05cc10280a902a2057c106815c82bf17c440e918f02bd054670c8a1880bf02a40f782051406011404d8d0b0be219045fb805f232214d40b485690ac233cc6498151089233da102c2110cca081410881ef015219941f282250477000411ac3df02510896320866507aa116c8aa81d7097a0e3ca4441278246049a111d05b06b508463329378841b0fa469c42098cca08161f58201800207e61f4815c83df409c1ed40a981521e2c0f7885e83e7000c70c8d4083df409c054c665015233aa0f5c00319ce057e89e804481530f6c054815f008a111c05483db02be01143e58d091bb604a2054c2250cca10843529145297e45540fe874307b63ff409481eb1a1626fc6d3892d015215742ac8d8f08fa20d20f5c7cb08162eb46d2407b844a10948a4807b10d1017612a805d0bb906562ab8194804b0e5401240d7813e035a0e8c48b098d02c63c480b0839f0be42b241c580660a3a03cc03300f103e63b280f8815b085c056410385ee040a0dfc5d90c1d06de29083d6835300cc8b140ed98e203b20b5c01702d5067e2cb8dae82cf1e6c33f415581fa04249794133a70e141460941299ac61f2c6b0412787c2000207cc48519a9022ea3f82971fa6022c0a740f1978a000c56940d180062b52054c225181d02968a981fd2391027612482470a3e25f203dc6250b9e01ea049c127288a0422024c0f5125100ce04980490066034404e82310fca085c32683eb14164b34227815d02fe0edc3c0818902463bdc0bc82a4813b00cc04980d10cba19343c583eb08b6113c0ae867102fe171c68c89168127193402480330f16000c06883d5012647cc8d6809d014a02a406ac0f9008902a60688093009200cc1ea864d235a180405b80f101520352078c093009247cc09440d581a2201402440a58b22180405b85550c9a46b4001865d0ef649b48e893c1208a0fbc38e84910a861b342c180db0e821304384861903ae05bc052864703e62064856889b184644345e040a5943a2efc9968d68813b000c3fc809d03b20cdc6908ce6813b000c5e4831d02a9024e3268049006603441ea80a523ea024c8ad92850aee089c1cc878b0006480c8e893c107de1c7407881330c8e03544038bb1013a210c5e0413380062a646b68a8d177d03c60018ce6812719348fa87f901e204cc8ab839902ce480c8e883ef033e1d6c001913111d6024a0cfc00317360d3453a40f19d3a0e62052c049000600cc06883d5033e08cc94294210ff20fbc0528133069a03c20cfc8b7006502a60ec92030a1e02a402291850b0620640a990ad23fe20c2054c60103b2000c287832b230a35bc40c93db0e4a41e424b90ad0c3e1cec06990451062308c2078044814b02940018bbf04662954054809d0bfe44aa0c3d0a5008904f60ec92112246308a099c00317922ecc54f4049806603443c58049026608c43f2864d259a05fc1db87810f56290c3a08681270904ce5a1813d0066012406881330c9a46b41cc41338c9a47d48d68e9d24da2c5456a8b51166a292c5a58b0103c2064c099818f22b615dc5ac413d8066012432691ad105d04ce52580c924562d72024c15d0092061c22d9285027a2772024c04901a20334019878b030e3524909819f02464b340998979017a17d44e789d505122162099ca0b08b64a140c48445088604cc525419f806652c40c3c50f1686012405e80d100660fb43268c6906f2155490183d5030e067c0d493f7089621d4a1f8b00835302f4219815320d61c7494c8b58833f00cc1f680d10c9a31a456a419987ea44a20cac46f0bce124c0d44187864e276a0a9c43317ad054667693671a89051e0018d7e81df000c6738a9d0d7e3502013c5e7004d038e4198d24809303445a8403381a20f5401980e3028e012461582310fca085c0ca858b01de19341f5927b076e05742aa8123018205e40a9846f231622b44588897104641f40a8942e82a736446c28d470cb2138c0ef87892826186a0a8c1df18ee19bc6a840ef81a2038c6cd4049828e) (ReplayFast.packedGroup 6 0x3ec68182630bf22c540ec821114fa096450181ff23b633cc8348b0f19da1f7c67b41ff832603ec6818819103a42b48c781ff26561fac0698cf720f233b2131cb1502ba07641088a7d04b2280c05c880319f9096658a815d01f6340c3f28231185633f4618886519da17ac679846f01822432108c0fb1416340a093c0fb1a0608446738a0b0422339c8e38eea81f7085407d8ce102ba19940938b1481f7084407d8ce6842b339c108c0031629042631187f2802f085407d8016809f097c61f804f19fe322c28d8156812b01fc03e813d0dda315200bc01704c60854054822b051e16442fe8291066a02549c58661042102560ae80a9012a04245838af5161209645c5828904cd02560ae86651e4a049c04a4291851e17f400b8263042a0e540ae81231bd216440548665271629fc04a812704b10a3e10a80f31629099e2298fe484b31a5457a401784c602ac1338215015205740918017162a0a3c07940ab8f2251a200bc1bb26a6005c055879108a60f3c874825906b1099e131821502ba048c11582670522304c99f814e852303ec7e94267801a05740918263048e0e54387807f00da1bb409e8c2d050202847fc836f0f220a6c6bb865304ce1eca131d2cd042208565938d028213199410a40cb8472084a006c9bb0196119c00685f9250a18640e38676819700345d589ad0f96194431f89c2803716fc06340158c9a4f6a006c015133e194c006801b1272000c4cb80f30c7e26b44c380c704c5005627a82910212119c006801b002a26b44d3864d27b6266423789390006265c0ae83b71416032c060891f010e2a9c49342918cca2eac0798938851b117410942638212119c235885484833e847d883631df908b628d90c0843706b4210821a8407264c0d9c003126d05c61c8839303660d040b841b3872219442fe8591235a33ac3be90450d9a44920c1c3e907ba0f8c5964171834e16442fe877d03061784366839102e200cc27e4183872205c401989e682e3069c2fe8591072205c488a825d07020df4314862b079e2e346fa417187260e442fe865102e2060c0d98cad1bee072426685ac83670e441c981710cc2197423841838cc2197423886ed1bed05c60b8848302e219440c1879117be323a0c1c17101f216442fe81a70efa178425086910d1e1a2c32890410042090414e8c8e82e303e41c883930b2217f40d392690d8a1df42f084a102e21a4434786510f3a060c0db904123ae16b20c1c0f907220e4c2c885fd034e49a4362877d0bc212840b8879d0ca206cc0c18d1f11d106ce348868f0bfa19442c881b30b5a147486994db270e13da0d9c1c7039247343f3863c82e31a0432885af02e206040e381c921fa1f9c5f381b3069e18f20d9c6910d1e304c6a98262830717f42c881a70eaa25fc3be86910d1e49a42f08639151e128405591d681f30a3432881a707260e442fe8a6725360d7407c815d045a0d040d840f9801600341ae818301f216bc1468203072206ca101c7630ca21e2c3bd87c104064c9c3c087b0851b0e4414683ec836719ac10081b2851f19443d8428d806637ba054c39101510a2e1548ec482ab398c1598eca82a339ec1598f368153471c3328151015239420a8c15d0cca05440008123238e394403b84e5013905460a891c70cca05520a8c1510cca471c728415187d6471c332815085072cd41ee8b14850331547e98c2c84f33ca41578f3684eb0fa4796426b862e3e947c782cd1f05099e2c8864f018a4fba131cc132136322a110c9491cf508161108dba83fb08140fe8b1a84b7193c0b84073a43601ca026c04d14e10826326927b258a160a0aace5126f205541044255955e085a126c64523da05e484441ef83de2ada0b6c18102d9037e06f84070816326a121c09d17b508fe5b98b710dde328c5ba423b95522a9436c8f76846b33c45ac42258f96297468542218f121dcc1ff4215a04e3942094c1291ab508261ef8d5a803b00cc210801c840b07f457b840b165507f60fe840308222ce20fecaf9080e2c120f9c23108c1078e2dc883a83b73ca470f82711e6906d62a6854f093a444a0b4c4df16c504f6a3d8d0881e704f410480f2827b03cc07dd4b1042103ce10b85e500be03cc3c5921301f600ac1f78bb7027a3454670819d0eb6408a09ec02b07de1e2c9098ce31a2e05e40ce81f90db503ee079878b2426085c02f80fb008a04f49708405259a209c414881b10c6216c1358d091926478c1ca8bf6827b2e745a78be081f703cc3c59213042e284402280fb25c2067420288290db6463c1ef8d09134629f207dc05f173a376c52d40f38252085c0ef80f31a160f7c6908dbc81e703cc0ef858b0c8219543c4840d0f9634240aa8179208604f436d88191036034c2e18911110e232c3de84e119ae1c7429985550a9e3692079c05f013b3ffc5f1405f81e602a402f86630006051c04e80fb03ce10d43cb81690b2217f493392bb020e24c435e4169836a02a400187f91afa339c8f688b1104605a463041b5828e017c07d80a90cca52e415a4147836a02a40a341b58152000c3e58d7c81f703cc05480fa82d305e4106415f863632c207dc0031a8103ce33280a907420fb455080008153409c0544053884a014a054c05f072a03cc054805f0442199407d815f0fba109422981da82bf017c07d81c9015244e411088b506aa))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc2df927b0aee010c10b801102ba29940ba818d047e27c4028801d0fba022c0278c17185230548c588a710c2226c058853b180500963938194802f3c3c4128ea680230e540088ae1002e01d4332801100be0094a4440758022282c00b8adf2912409c012d1c7008a4b34a58802516de2fc452e8bec804b00ac1f794b1180a05741f4834505120eac433912d25c22dda008c017004a004450582010f6a3942016cfc31faa0acc74a402588b20046115815d0722006400883d5006601bc226802502460fac3d2802b005a01042d7825b039214540ac40419ca2085c0798a351b6d00b60068e510456031429080e504b6090c10b80f3146a34d41028d5a804b08ac5f4800d002211340378019072209a4115815d0186009403f81c903a6070c09f8bcb2392165c1f5802b0ca6084c1b38fd31a561ccc2d7876302da0c44a21862b0de90096115801100de0e440ed800d003209a4376860300fe15ec3b0815903c6523c0208d530b36165c0d08cad0d8a1ba435781090b550046134822b004a1bb403f8011008204c2008c01104d200940ae8c13272a08ac5868460804b0034008801902ba01d4050802d1aee025c03f91c90b2e00940528095165e3e1a052cfc51fb20abc7d540978456076a04ac269027a0fa40364075802209a4115815d185a01d43f3896d029d01d6134807f027a09d4036c26924762da2016c00d002200641c8822b10160284016806d00ea47248698597014a0f241a980951bee05aa04ac07f036e074c0e4839104d2025c6a1861d0d0216b43b38017042e35d46fe83651b9d00b613487e712da055c28d8c791a0100461c8826902ba37a49c38c8f008200b486a8097082e025408390e518f2005c0df826104ca4b340088deb0efe0d642f08fa103960d7c77e410784d205749c38c8f1bd200b404b83910456146c02781570602118204bc00d00320e44134806d004a350c2cb8d5318f1025662a8271082e0a84716402d82ba09a49c38c8f0082315453f826d00590106883922d0dda1264290851b20b100b6134815d14fe42746479387072206bc62a87e7165e01fc0e4809517963e3c1f481b71dfa041c7638fa706be00b43588041012e118c7d090e90e96056c3b3859902f5013e715804e820f348c7d140a5801a07244284093a18e35e2044c1511e5901be5fd83eb0126022403780a5006629041ad90b906aa1d3c8e387ab0ca2085c696845902ba068c1524093811201bc86c8693148252da044c019020e01bc39988c901260db485b80a500660f5403d818b08b60dfc0b481df033a1944044419d8f5637641dd409381262682083c0a5020e05720c5c033015236da083c28d054501ee0198d150152356a037c06f014a057422d821280df01bc0c5810708b6376400680a121b23f4c22c90b7019a29040ce81ed00a201ec021419d9392290a083c459020d062e22d8459014a08440ae4107814a057422d81dc80df029422d806f0ca21eaca3a8459020d01be03780a51a0e00cc2ca829d28ea1a0c34587ab0c3e11642268189031606740e581bd0392010c1c893ab291501be22d80a5006611340158245042e01bc124839103463c0c41a8e51175206cc02241a382f23942037c15d014a068c134844d08b2116c85b803303ca083c028896d0046033497384770562248c037892084931134015845b042e08540bb8ee4848b116422d824502b9068e22c845b02ba068c122c6510f560846424947483471134019819d8086330a083c84902b902960068019006605741f587a10f521e94091845b033a0294382940b216e4d4c282871b1932172400388c9020e014c10b8595089a068c1c8821502ee373c68e94da83472ea479740a584220e4487283eb033a0574091803306ae1164052896b1ab60d1469940a5842231e41ca9107089a11641f58aed033a116c00c8033019a290467f8265048a2ea40d18051014a344a122c0331f123bbc6614215806601da108c45908b605743d287a9122629ec696848f03ff51bc10b419d889a00ac0ce81d1806639420cec0a9008a1e940ce83eb21ca02a41ab845b02ba048c22681b380be03cc0ae802b03a20d146ed81b3270205bc2d78a5a83a3017c6b184131e5d06ce02f81df068a50bc9c088190b762f8a0cec033033a365c0548044833b2d440ae81230f4a0fac01983d51b2e352c079805f1bb62f3c554819d080a23bc2d740c7926a25ba037c0c700de156c2b08d96818f36841f385671b25006e0199160803306cc4c9801b00660574123800b0032092422c844d005607fc4b58815018e3ff4123824503a107fe00d844d00560fac0ae8123006608444d580a903fd08461a2898483ff25ec3e58976803707fc090845302ba091c9c38c8b271a006c100893683ff07fc1238249079626120ffc12102ba09241ee81ff1f65006e0058019003507fe0ff812102ba0f7450041ff824205741ee82471f2507464f580f50611048610a81d114fa04845ce80fb1a0600cc0ae8229250a27c46708b15031230c41f08eec83a304845ce80fb23e6340a090c215024e342c07d8d03162a07641088a7d0326096450182630c92048467693db20d233dc2de8cf28243098c07d8d0303fe05bc87886190d6a2c548ad85550bf219240ae81d9042229f412c8a03017201840908cf7161e03340e88e0c82430364090936883ff) (ReplayFast.packedGroup 6 0xe4029807b0a1e02cc0468071178e100403240718b1619640468b43178e089c337942510ca35bc6b3821f1ad6124c06491f3032a039c0d280710fb2229c1fe8044811b1f34064407b8166143c03d8065019219343e691ad16862a74917812080f707140ae406583362d7202cc72f0322330201cc053002f023401c801700b201ec032864d019a00cc0ae80c71d0201ec09081731ce6025c0c4408d807201d40ae407b845e057403a80cd018e00cc7404065802e0164066815d018e00e40198abf13962aa403d82170c9a019452d822913e24b145498aa527320f846234065955205740ec8065155a00545528a111d7101ee55489cb02ba1924942915b0452155452d8065155a4f6c552807b215a4c74022838f14ca02340318e0c80f70764323815d0ff620649128ce501362992032c59f068e0cac06c87fb055e47aa02cc039002e1e148348059157e272c5528abd0be601942fc915b161e37b42aa8aad14b607641038101008a22241c791e914c9019601c87850ff2057400b8059139602e455e8065155a15bc93d822914b6076403cc24d0241019601c815d00ea005c3c28059139641a4552855f007219140ae80b9157e019454989f114b6076408091d480cb00e40ae80170f0a01644e580b9157a077c0fb812080b341a401c815d00b201940908193017205cc1f4820d079a20744548d8c80cb057401c8059017241a43c2812102e60fa4106881d115601942fc8ded18d62f32032c15d02420fa401987f9031247b4776822917c1016601c801702ba28ec51c805913c208a44f8928514321fe40ef83e11a42048202cca390ed641a451485f302ba064c090817307d248bc5d28abb042e203430385f927462c3c518405182e6048201cc01713b62dac0198b691416016483483af00ca08a46f689f1250a49ec59a805116021f7401c807905ca010c267923b011a390c72f83a51cb101968348b4b14160ebc52585f70c9a1dac4ed8ad503261f7c5ac8b0f0ade13a42e5854d196a034c6ac8b3480b3282c525801700b22b540c9815d018e03340328b511416292c3268b69006601ec04bc5f908be06c203dc4450df248ac090406596a219342228033250a4b1437c8b4b27323a0a02cc017019a05740638b510c9a1114019822913e24a149628209166a1be45a593991d1211bc5808adb1701014e0ae812116c60fa400087d3089a1f4c0ae812116c60fa4015800107d600141ca838f069501462b7857916b202fc5a540419bce37ac1508df0805f41a438d4005805e001422d83eb008a11340158f2f08262f8c2028d62805f001422d83eb238e02a4019844d1ab6090c797840d1b71001622c83eb01e601bc329802f08b6041c813801902ba00cc0208005089a22d404b80ed00a21e94513852103fd014606f84a6800b006422d800500b211340324041805e0fac22d80f3020e409c019815d06da10847fe807b0b4a330a017c45b07d6109445a802f00820df41aa404182ba048c22d902701e60144066801900a600cc1ea80fd06ba010207ec15d02460fac22d902701e600bc22c8051019a194c00c8053006a00dc08380330736455410d838904ba085431a863701fa0424152852502ee0952084c7a50ea2015a017c45907d6116c0798107084a0c2407e830b02120064029802f204e00cc39e86c30fce5222084c3eb01e60144066845b020e057438b8212820f00647e990d90142014c028868b22120014084820e81e711641f5845b020e03ca084c96d04360992083c15d03ba0d0c212935281e7116c4e240df84be2fac0fe826b00be037c65240ed973200d4884930d030a027ca68407384f23cb2006c00d00e5014e006805280af003402b40eb801a094a072c00d024902c600680ec814b00344164097801a354a04ac00d0f25022e00688ce80ff0034371406d801a434a032c00d01c9013e0069326809b00348a74027801a46d2012c00d20a90086006869a803b00340104017846200cc008801706660cd40128c2b004e013400e804f1b06306c03286ed1b4a1b6472c814b24f500760ae801d07c21f9410b8011002e0ccc0128027009a05d46158645066a013c6c18da71b4a306c6a786d90c9a1dac8c6875301d5013e00e87e5042e004400b8333004a009c026817518560cd402787271b1e30a46de86d90b7e328c6ce404f996e33345f786d90b7e328c65c404d809a2afa013cc2b002e0ccc0128743003a0cd4376815d0fca08c4019927b0b7e4e640a2814b1efa3de47148e87096a03046c04025846222ba00ec231115e16fc6158b6b002e0ccc3f2821716022da45a58b51004a2d6200bc017003a1f940088a4f00660624a0c8f01002e007458c87e500223c4c019815d07ba2ce420c81f2803b005c3f2804315c230ac00b806d04621f9402186ed1eb2005c03687e50086085c2c582310022057418b8b0116d2292c9b68b4b00a21dac0328ad5032649ec2aa85770469005e3f28043042e08c4019801102ba46a493d85bf03e617fc376855527320fbc00e804f031a005c18b87dd179a2f3c37784be802f00cc0f983ef0fca085c00882310b7e46a42ff80430dda49ec2bb9399003a013c0c6815d004e005c5e793f313e201441404017842e05d40ae80c1002e01d61f48120804f366c6c68da501820194013404f84762af200ec03303e60fbc3f282312352)) (q (ReplayFast.packedGroup 6 0x1e7c01983b302a63afc13b415393ce36c40ab8bf904ed053e3d287a71626057401980191bde33ac1cb866102a6022c1d686ad0d6a174c4ae81650662053c6d582f70509059601985291536084a0b1c08b19d505863d287a7162600643b2808b01a502fe3d287a7162602fa018c7a50f4e2c4c3cf8019039200c40c4816102ca1d943b1816307320a544a8802082c7058c0c0842b07a5061e7e980ab012f0ecc1dc83bd012d061606683f3028219ca0c1ca430ece1c6c2da417b9f863ea41578fd482e341ac3e181118dfe009a03cc17100f204444ec91f302f501e608885f900f228940c18a6d00f5060e0c1925d1411060e0d7836d073105ee51982b500f606a43a9836b114e42b49138a0924da480c92e89f5142a10244ef417383d205ca0bbc7b102eb1e44a3a413d827a38c20b9c9d9017a2cf206fc247052a037a0b8c079144905b67cb82ab1d2905ae25a88df11c621fc3f6853d017a01a20b4c03302d2192c0b5851b269105ae0b4864b02a2430433985cd0b9e18040a08233067a10f43e387c3107a52620b4cf09019a050493d415182b2054432594ad0ce6146c32586710b9a4a14021931f10ca00cc8ac92cd15b6437462941679cce39a41508e6481af04cc02080d70a45056e6e08df1055a37aa032c00300c90566019837080cb2f1c03d818d00c905460a8815902b6117c22d8c5282b305640adc705193200e20aac1551f910566037815d02a208820aacf9d054e3a6a0a8c14b02a2057403784551bf233a20a8c453029700ac01c41478632288a00ec5d50ba2165c00e40558b96173c02a4137826e3b2209fcfc31faa0aa47cb413d9c5a0aa471c413785163b2a098cfc51f320a9c74b412b8e0646bc62740b58066193405a41278e1e2a44387946921fe0a5a077c1551d9102d605587b0804710bc011401180224882058c445016902760088604803f0cc4058401d80aa0072009c0131c6a03bc00f8e148027027400941259c7238bc1578e3082473ca473d82ad1e59045e5a2805f1af500a643f8028803f302400f41138f8633aa02ec43500b902a60c180a907c20f6458540fd81fa3232088ca2100be2762084d37319d5041e1df947482031eac2d580fd8ca234b207dc3d5016601ec0328b430dd62f1a07cc02728c503ce1cb839903920a12077c1170222383a04ec1150139004e735811f0025021611c808481cf039c7814085810a3b9205ac0b500a503b63bd838c81cf3f441b18fb481c73f5c7db83631e09037e0138ed681b300cc059809281a700cc67540bf8066217205dcf8d1df20d8c7c240b58fa20322011d3dd0ef6008c59b40b3826e00cc3e44023834e0e341c9802281532c240018cdc813b3024735810d1d55026e69f80031665025e0b38c9c811b1c2c14d407b80f6296c03c8abf01ce35240f7407b80f22afc093807b008a20ac54e815d29624b340158a9314e20fbc1ee83451c9101ee03c8abf238e039a03cc7b7007301ec03c80390cca394203dc15d00ea01e401c8665000201e401c80fb028e02a4022866507d6027409481b9044a1e246de4079822602cc6be87cb00c101c6a6d831280c300e4012c05300e20184059808d168607ec085803306f2155403c8d6b0ade35bc0808819114e009400d87ad0f2214546a0815d2126234c3228064804b042c0fd83790ade35bc06c90691ace15543268203006601ec03292851502025c11980c9017e04ac3d8804502e2009203dc753168619142f385a102f2048203cc10b00c207ec1bc85550c9a02cc0468b4303b200cc05d864700f21d4c04d80650b1602d438987b10f0e0ca46b7857300f6359a05ac0bb0aaa0d1c47e93df1add026e0fd8b4303b21d4c04d810b06f219341018033012e02fc3d88713016a0d1c9e240bf8f2201340b880d4816b07ec5a181d90ea6026c32684f5239a042c1bc86010176155438981c70b5a4e2423680f90a02011499c88908137042c07382331022026a03cc10b03f60de45a181d90066006c3d687910e2635041a38d6f0ae6359c03c80e7046612e404dd28500c901e60648b430176537c03c806480f74c840904061816602345a18bc700c237ec0198b430c9a47cc073809b02ea19140f8807b1039026e2cc81d703be35043c887af0f621d4c358836b11621f6c0c3842d06a101ee5a180c9115647b4090406180ca19248dd80e722b616445a180b3019201ec6b585790ade359c6b780610136182427091351a82316440e888d231e037a04dc6492376456c2aa80e70af2359c2b78d6f0136124c03080b501be222444d8771095614e465880d30f7610dc05f40df892617dc8ad8555097611b41c140bf968600cc8ef8d4115423efa05ac1ad09262d0c406881310c2226c8558771095614e48f48cb101a61c743dd87b90faa10dc8ef8257043a350418981d715420a1a04dc49300c217dc4ca8991008a4e6c41c8197016a203440986110b1a215c44d90ab0a7247a490c87bb0e461c7c36b946b1172038a03dc0970c9246ec07380c90bee00cc540915b0aaa17e42c88b430406026c6b385731ade138c32380bb237600cc32e8121017e037c07781eb0f22079c4078639112601ea06fc1ad24d102fe019865d004201343d8815d0e2642fc1f481d716f9026e5a180bb0c9246ec0738061024207e44a34097806613543b2909280f71384319923880e3) (q (ReplayFast.packedGroup 6 0x8600285cd0cc21e5c00a80210cfa1f040288669025a04ec00d93490d6241242e585c7018a427c2918697185e01b4367805480a31e5c2e687c1002a013e00288650c9a006c8d893488043001418a80150f2e1984087864d00364d248d68d4d0d62022c0b8802102b60fc2010c3ef02c2019200ac015009e1e5c3308051019a194c02c82391baa52f45cf914b25f60eb419e80331ff2008202cc0051732151c4fc91b7035501460028d4d000a005411c82b5017201d47404015800a013c3cb86011d5e193400d80b726921ac402e8b29000a006c32693490d6204a400280b70aaa19349a480030cc201441f88015161e05840b9812b0ff218e46b380591ad501760028433282e022a028c00500060cf406d810507e2059c0a980b9028e21da027c0050f2e1984027805103f608cc326801b06f2508c8d4817f28424d2435885c7024e412419e851b029d0146002804f00061e5c901801b1a9a1d4c1198a5517464a140cb92290159013e0028003047a01745e3807b00a6064c0ec82b5017219042f8805103e24a24485881d022a30ca025c0050472048a024c0050142027c6f480410a4500d60028de9139100ce11c8029800a33a2011c05f15f50086002823900e500460028088801b0004002c03902ba00145768033016204841ea8d7d1ae628d45a1400595da1e2c00680190242194400285af0f5645dc2d9839926c217342fd93c122b20dec8bf804f2092036428a80e2800b2bb400680050f4a00442e685df0ef60e5c1cc802129aa008c0a6806e8047003457687a5002217342ef877b0732008401a80050f161d9400c802700460e5c13e827f0066026c0588028806b0014128806e805315540b5809280471cc4127402195da00443bd83970ca200342e685ad0eca1e942c8878b0cc2001400c80331b56299c1f6806f00421b9404580eb094e01fc28b80e10162024c7d482bb1f2d00862c8878b0cc20fb490183b50732019c535401195da00643b287630f161f046c3804f22b21e9432885910cc200141f69203076a0e6407686cd0382084a006caed0f16198400c83ed001a2ebc07e8011020203fc38c817080231e941f692030732071c0028212801b0fb49018399038e001400687a5042500363c583ed24060e640e38011039200cc058800d0216480c1cb82690cc2001409080331226084c73d8f271baa09fc139833101823c940708f3b1e6a387c16680290f063cbc7988d6d076a1472008c0b31cf602e4006c033006900160028021001a1164008400d800a008c01083b305ce41ac006402380421e9c00683bf0766198404b87c2801b0034069402187da003622c800580720014006804b0032008c1d99203257241ac29787790eea1c2c01086ad01e5001602583ed001a012c01c87a5000a0484491801900660ecc95c906b0ef21c2c0ab80b100ee2d0a006c04b001900160258005001b00441f6400580fa0034521800526a90036006802380960fb2006c0a1020e012c01983b3001a174c089400d80fa0ecc0258a4326aa00cc4f387a7077a028408380670c7201242858085001a1d4c0198ceb1bde4ae42e685df01f6075404e914a801b0ecc02583bd0772028400c8033047208dc062813b001a33ac9338023110642d41424085809600cc084404980660334279804919d501f62c8804b00661d943d389e7030e0064019816307d9012e226814a802300cc6f780a502ba0ecc01983970732004402580f30a5e09da025c03319d60ee41d9926726e6073c042807d050900461d9801101760b9c0254011877e0ee4090803307aa16bc07385ab002202149b9866b171207a46b888f5022d00461d983310072499c95c8011011a176c3bc814d01d24262073c3b30f5200e493386612572174c25440bb877e071c05d87050f5206ec0038dd928fa327205dc70f077e0ef41d980331a0e27242ca808d04ed029605286d50766006401980bb01a64ae404587690d56519405880f1019102ee1cb827b00721c3c1df83bd07720ecc09080330cc2499c4e4808d0b2a039c12080bb058203820b5c5cd2611009689a8232802f005c0124165806619340bb401782a2005a012c665004905862fc80330cba1e2c0e281f5067a314a014c6a10051021609080330109025604a833c82af1d8c3b2802082a7059c76782a71da9053e0a78153055a0a9c7a3415391163d4a0a7c8791cfd01de0bc87f880470e7c0118396805312d403b80690eb600a43f441298b22511a078c12116860ea43fc40eda4e630ec2c88766812f174c04b40bf887602fa059c0b31445032e8ef8222817f06b407640a584fe0e5a04dc16d1fa901de25a86bb02d61b82037c07707da00cc065854700de0cf203bc3ed006601dc9018dab173243a428f80ca80ef0fb43c88dab0b560332037c2f305de012e933803880871ac404a40318d6202540138a0e800b00c487a87a70f4a0484019804b013602940ae844d08b611640028043072a0e3c2d4806f00ee04a40228345113236b41218955216e14b2052c0d30137012c00180310f3e048401983d500321d4c0b792cd27f602fc04d8d7b1a360d145a783690ff221340528857272203c205fc00300be0352025c03303a24b3401ac0b1168500c60b08595017e071c01887a50f4e2c4c019814f175e00d41258d2d2212325c0a9804b19d5054e3d287a71626) (ReplayFast.packedGroup 6 0xfc0a1804f00c1018e002805d016e17fc3734001801a00fc03180cd000204ec0724001802a0c9c0a780010071018e02e8b29007d017601f805d0006022c05080cd0a32022c0ba80ba80bb000c00a8021007e044c0318105019a4c34045810f006e017408f80bf016615b4240810318de21f4032807d056e0862031c03b020a000c0318015023e043a031c015022600fc958813a80bf47dc006403f800600fa02dc57f00190126326800c808347d4006403f802a00fc020800d0cca036438280a717f24cfc14e8b4700c1011633281a900c1010600a803f1b562fe40108075008201cc022800d0cba15e474c864b0076040c031805b0092017c17d812680bf01e408c80ad01821eec02f407981660b6c0424075802a00fc03a8dab014e05940064075802a00fc06c8705129a019409e8a5f0e3501ce044811901a501060208075064e02e40a74067801a19940b480608093019c03e811901ad0116022807300f2046c0244073823e046403b4045808201cc08e8074800b1364002803a80370364073812507e100560b58003816200e400c864d0132006c8d680eb07de036c01c801901d6024421c8167085e19348fa803b235a01ec00d80d103521d4c022801500062cd40f0808f031e209c028908d0aee2bcc8ad814881d705640d486b122b2044493340db80f603440a78a8d0241024632691ad02a9011601c80b10036034406d80eb008a024404c8a1700f603dc0a488fb024103ae06d80390162006c0688a1700f603ac0a481a924da05743a9816701f2000c18c8b350506066207cc14f14ae04fa075c0f701610346068814a81b702c406d80f70291036e01c8797016200642cc804702b206a406d871701d61d9c61d80f881d713a42be87970c9619cc5ea85c70b9617342e480eb213e1f0c1e180c5026a0362028c05102a100565a8800302a5000600080148097000402540258002009204ac001012902a600080a8815f0004057416b8002143a0b3c0011061058e000883c81230004048416180020d020afc0010671056e000833c82af0004119415580020e620a9c0011ad505460008d6e829f00045a1414b80022f1a0a3c00106e9051631086330175050600d803881cb41a401d40c9816200e4021c1a90086056204cc0010191006e05891f3013200040d481590d62193400c80e50036057209fc0011a8100ee01d80011acd011e219815903521ac4023413d80021f5209dc079008212cc05f413181da436404540938002024c0018b4b16b2157402940b1816204c209bc3d91ac104ce0008d7c82630484006800103f22d0a000c14b000200e2097c023019900060a8841f0001011e3cb8170800b0014023412b800a0552094c00504dd0496002815a824700140c14117800a04f2077c00501dd044e00282d8821f0014092410b800a04fa084c0050255041e0028bde820b00140bd402d800a00b2080c005021d03fe002813281fb00147e2403f800a00fa07dc005184903ce0028d2681e300144a440ed800a120a074c005026d039e0028fb881c700146e140e1800a34ba06dc005150503660028c5281af001474f40d5800a3e1a069c0051b8d032e00287ae8183001475640bf800a404205dc0050f6102ce0029018815b001475b40a5800a3f2204ec0051d1d025e0028fc0811b0014718408b800a323a044c0051bfd0216002900e80ff0014701407d800a3fa203cc005202501de0028eb080eb00147084073800a395a037c0051d99019e0028e3a809300147534041800a391a019c0051dbd00ae0028ec8805300147344001800a00040148b35033e0572014c005000205741ee83e11629009e3c58038804700e4011802b08a6008c0ae94ad0051008e002815d0046314c647851b0082009c03386750731009e00280270046323c629851b02ba0de40194041804e008c020800518a60574647878b0092198490180d6808300140118c8f0e32314c28d878b02ba0104901926d0352013c8ad8bd5015204b43b385cb00f101060ae9203000a01ba013c00502ba008c0208c8f0cc21e2c62985230bba02a438b80190e32009c28d865300e619cc006407384164562011c15d0046019e0028001016201d45a14023804600640ac81a90e2e00c419e8a170731008e002815d00ce49b4039807702822bac38c8023046e480c0d480f717aa02a43b385cb00f9008e002806700ee0504575871702ba0534697926d067209fc098813504e609f43c582270bba10ec96081ad017e416c054890905a6032c03e8e310e821c1c2e584b724ca008a03bc06700ee013e3c5804e80ef00140ae926d067209cc13e827f00e6019c3c586610032194c03b80c3018a0514097801d1e6628fc2918521286e136403f809301d601ba03fc00509b2000c090893307c60dec02382d315f501de03b815c80fb1e2c09a8079800a1dec88787c30882000484f8c3a80ef0014110404f809e05fa039d26d07260ce2037c0a90001019e3c593fb0679017e379805e80cb0014425405f858a037202ec00517f2323a02cc00515d5015625984fb154651da028c00316b100860028fc6803700142c8866126920fc40b04015800a0c543269349004202dc594810f22561e2c00d86b1002a239c02882330726000c06a4051800601e4072815e8043000c2fc86010df200843c5801b0ea6000c6a08a6100f5)))) (q (q (ReplayFast.packedGroup 5 0x26c2c48159007100b601580110052000c066802101c216249c680390e76010c0d49125015e17140184029802200ac010802d01ea15d49808029019e026a016c0110056008406680e10ae602c2008c02b00320b9417182e105ce091c32f800d0aa6174424f8011004e00cc31c4011805600b4784824705ca0b9c171801100564b9c33280eb00c100ce0368070805700ac2b780b0805702c4332803280431554010803b000600542b4855f0056056c028803380c21cec05b87e102fd00b617382e50a9d00ae010803b002a15a40294029892e0034838854d209218cc35880ca804302c42aa91f6803304240a2400d8c9a02c2002c0a9000300140338000800b02740468005006a00aa002c09d011a0064000800d056e0bac0028139002a058405e809701aa269413f80fc800b00140008c19013a0234070811b002900360028001183202740ad813501e100160468019131a000404b800d000a00b404e8021090222143f784b300b2046c01480ef05ca43ec0af80d504d201a2014c11b0902220445284b309f21a9c2b58055014a09a4173815e801b0234000800d0022016400a815b021a0b94077400d801a034c01980e300b20004014857f006e19340558081193900de19886ec80530164010800102c2056c13480288067027407d808d0032008404b84b500760164000805b02b60b840194035821a0052019c15b05ca0adc00a8033021a01ac0374033802a056c08682e50065007e00181608033023400f801900b200d4006801f0002000c0b082690032008405a8029856e0b8417182e705ca035c06080ad0e5200a201ac01f0002000c00a8019021a00d407782e502b500d600c8059003f000c00e8517006e006484d8015022e042c08a930d01d1007600180cc8023053400840198006000401c878b007e00e43db800102b60adc0b08269002a00d400e86b30032008c046802b20921c6c063801f007a04ac378870308ee037407582e901ad00fe0b180af0f8900d63598001048e00d40ad82e3012a00e201ac0350d66000485d847b0a1a14540248c190b2200fc1f8865d0cc2010201fc00105c20cc401f404187e206d4049807e806b1acc0008035091a121c00380230e0a0a6c173829d01be00e201fc13d0dda04a201ac6b300be14549c68c79009a012409180ca803f04540868076803b14840db8c7921ca01240208056800300fc02e8001006e1484359848f14ee033c8ce809f014631e402680348003003403980050cba000402e803f0092018c3488c790d861b2406280c30a22008c0328ff9101605d409e801d025a0bec8cb801f0b91007600e82be80c7018c039c6650002) (ReplayFast.packedGroup 3 0x9ca6d4011800a03b40088509001a006c0928101000644d4004804a802302c43328005001a03b400d80d9002a004c38c80a701fe2fe406f8060801704dc09940058042002c002801100463c240854011800a002c02c40058016008c0024009808e00e2002c00b00420034058818501c2001400b815b029a013a002d38d001200140b040098662007a002c00b001200840068331019a03842c28583258a00e40758047087a00140ab400b80160b8c12380c8800b020c00240098012002e001815a801302c401580110012002c003865f001a006401c81410f161cec023862f131100460158021002200a400180cd005a)) (q (ReplayFast.packedGroup 2 0x40400480b080170004001949b00460072000c001000a003400580bb011602840ba400b8002000c006800b020e04ba005c0b10002000c00680cd0a3614441168673028e449c2e380248003001407680d90e0a004438d86b101e6000435589ff001a032c3c187910015004600280ed01b2039c092800d0022) (q (ReplayFast.packedGroup 1 0xa74003800f0022021c01786b1008900460068003000200240058705053a00440e68670802317fc300817c8017002c00280d88013003400580050036) (ReplayFast.packedGroup 0 0xae8001000a003405d878f0f2204c2000c0b100060004004800b0e0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32966 : (runProg 6 (evenMask 217) (s32966,get4 s32966 0) p32966).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h18 h56 h64 h78 h82 h86 h90 h92 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32966 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3395,Z7597,(R u1 Z5 1)⟩,⟨(R Z747 u16 16),(R Z4830 u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1582,Z5362,Z1582,Z1582⟩,⟨(R u107 Z2275 107),Z6576,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z186,Z3635,Z186,Z186⟩,⟨Z1034,(R Z4990 u90 90),Z1034,Z1034⟩,⟨Z1772,(R (R (R (R Z5503 u56 56) u86 86) u120 120) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2506 113),(R Z6923 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z348,Z3860,Z348,Z348⟩,⟨Z1191,(R (R (R Z5111 u56 56) u78 78) u120 120),Z1191,Z1191⟩,⟨Z1966,(R Z5642 u90 90),Z1966,Z1966⟩,⟨(R u113 Z2712 113),(R (R Z7193 u18 18) u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z489,Z4536,Z489,Z489⟩,⟨(R u92 Z1391 92),(R Z5216 u86 86),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R Z2096 u120 120),(R (R Z5792 u56 56) u120 120),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u64 Z3057 64),(R (R Z7398 u18 18) u82 82),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3456,Z7707,(R u65 Z34 65)⟩,⟨Z809,Z4863,Z809,Z809⟩,⟨Z1604,(R (R Z5408 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u109 Z2315 109),(R Z6767 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1097,Z5023,Z1097,Z1097⟩,⟨(R u107 Z1830 107),Z5531,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2524 49),Z6962,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z375 u16 16),Z4048,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1209,(R Z5130 u78 78),Z1209,Z1209⟩,⟨Z1988,(R Z5677 u124 124),Z1988,Z1988⟩,⟨Z2803,Z7270,Z2803,Z2803⟩⟩,⟨⟨(R u107 Z542 107),Z4648,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,Z5247,Z1466,Z1466⟩,⟨Z2178,(R (R Z5843 u56 56) u120 120),Z2178,Z2178⟩,⟨(R u126 Z3193 126),(R (R Z7423 u18 18) u82 82),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4908 u78 78) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1622,(R (R (R Z5440 u86 86) u90 90) u124 124),Z1622,Z1622⟩,⟨(R u45 Z2333 45),Z6810,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z267,Z3738,Z267,Z267⟩,⟨Z1153,(R Z5055 u124 124),Z1153,Z1153⟩,⟨Z1864,(R (R Z5573 u56 56) u120 120),Z1864,Z1864⟩,⟨(R u49 Z2588 49),(R Z7059 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z393,(R Z4264 u90 90),Z393,Z393⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5152 u78 78),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2025,(R (R Z5713 u56 56) u120 120),Z2025,Z2025⟩,⟨(R Z2836 u120 120),(R Z7311 u16 16),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u92 Z597 92),(R (R Z4719 u56 56) u120 120),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1503,Z5270,Z1503,Z1503⟩,⟨(R u43 Z2223 43),(R (R Z6042 u18 18) u82 82),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3258 u128 128),(R (R Z7454 u18 18) u82 82),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3589,Z159,Z159⟩,⟨Z984,(R Z4939 u90 90),Z984,Z984⟩,⟨(R Z1675 u128 128),(R (R (R Z5469 u56 56) u86 86) u120 120),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6860,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z321,Z3795,Z321,Z321⟩,⟨Z1175,(R (R (R Z5084 u56 56) u78 78) u120 120),Z1175,Z1175⟩,⟨Z1890,(R (R (R Z5604 u56 56) u90 90) u120 120),Z1890,Z1890⟩,⟨Z2652,Z7141,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z434 65),(R Z4452 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1314,(R Z5182 u78 78),Z1314,Z1314⟩,⟨Z2058,(R (R (R Z5747 u56 56) u120 120) u124 124),Z2058,Z2058⟩,⟨(R Z2971 u62 62),(R Z7345 u16 16),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4780 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1527,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1527,Z1527⟩,⟨(R u107 Z2241 107),(R Z6273 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3337,Z7490,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,Z7602,(R u65 Z21 65)⟩,⟨Z752,Z4839,Z752,Z752⟩,⟨Z1586,Z5372,Z1586,Z1586⟩,⟨(R u45 Z2299 45),Z6713,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z190,Z3652,Z190,Z190⟩,⟨Z1044,Z5001,Z1044,Z1044⟩,⟨Z1779,(R Z5510 u90 90),Z1779,Z1779⟩,⟨(R u113 Z2510 113),(R (R Z6933 u18 18) u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z352,Z3864,Z352,Z352⟩,⟨Z1195,(R (R Z5116 u78 78) u90 90),Z1195,Z1195⟩,⟨Z1972,(R (R (R (R Z5647 u56 56) u90 90) u120 120) u124 124),Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R (R Z7200 u18 18) u82 82),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4542 u124 124),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u92 Z1395 92),(R Z5221 u86 86),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2101 u120 120),(R (R Z5807 u56 56) u120 120),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u45 Z3121 45),(R (R Z7403 u18 18) u82 82),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7770,(R u1 Z39 1)⟩,⟨Z813,(R (R Z4872 u56 56) u120 120),Z813,Z813⟩,⟨Z1608,(R (R Z5414 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u109 Z2320 109),(R Z6776 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1104,(R (R Z5032 u56 56) u120 120),Z1104,Z1104⟩,⟨Z1840,(R Z5539 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2530 49),Z6974,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4109 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1218,(R (R Z5135 u78 78) u124 124),Z1218,Z1218⟩,⟨Z1992,(R Z5690 u124 124),Z1992,Z1992⟩,⟨(R Z2809 u56 56),(R (R (R Z7295 u16 16) u18 18) u82 82),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4692,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,Z5253,Z1477,Z1477⟩,⟨Z2201,(R Z5851 u124 124),Z2201,Z2201⟩,⟨(R u126 Z3204 126),(R (R Z7428 u18 18) u82 82),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4916 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u64 Z1634 64),(R Z5446 u86 86),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 Z2356 109),Z6821,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3758,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1157,(R Z5063 u78 78),Z1157,Z1157⟩,⟨Z1877,(R Z5578 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2605 113),(R (R Z7073 u18 18) u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z397,(R (R (R Z4356 u56 56) u86 86) u120 120),Z397,Z397⟩,⟨Z1270,(R Z5157 u78 78),Z1270,Z1270⟩,⟨Z2041,Z5724,Z2041,Z2041⟩,⟨(R u49 Z2902 49),(R Z7321 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 Z605 92),Z4745,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1510,(R Z5274 u124 124),Z1510,Z1510⟩,⟨(R u107 Z2227 107),Z6134,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3263,(R (R Z7458 u18 18) u82 82),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z164,Z3596,Z164,Z164⟩,⟨Z989,(R (R (R Z4962 u56 56) u86 86) u120 120),Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5480 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2474,Z6892,Z2474,Z2474⟩⟩,⟨⟨Z330,Z3816,Z330,Z330⟩,⟨Z1179,(R (R Z5093 u78 78) u86 86),Z1179,Z1179⟩,⟨(R u109 Z1918 109),(R (R Z5614 u90 90) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7176 u16 16),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4460 u90 90) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1330 u28 28),(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2067,Z5761,Z2067,Z2067⟩,⟨Z2999,(R Z7365 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z663 109),(R Z4801 u86 86),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1536,(R Z5327 u90 90),Z1536,Z1536⟩,⟨(R u43 Z2245 43),(R (R Z6300 u18 18) u82 82),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3352,Z7503,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,Z7653,(R u65 Z25 65)⟩,⟨Z764,(R Z4846 u124 124),Z764,Z764⟩,⟨Z1590,Z5381,Z1590,Z1590⟩,⟨(R u45 Z2306 45),Z6722,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1068,Z5007,Z1068,Z1068⟩,⟨Z1784,(R Z5516 u90 90),Z1784,Z1784⟩,⟨(R u113 Z2514 113),(R (R Z6938 u18 18) u82 82),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z357,Z3880,Z357,Z357⟩,⟨Z1199,(R (R Z5120 u78 78) u90 90),Z1199,Z1199⟩,⟨Z1979,Z5657,Z1979,Z1979⟩,⟨Z2731,Z7230,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4573 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1445 92),Z5230,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5815 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7412 u18 18) u82 82),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7777,(R u65 Z63 65)⟩,⟨Z823,(R (R Z4885 u56 56) u120 120),Z823,Z823⟩,⟨Z1612,(R (R Z5428 u86 86) u124 124),Z1612,Z1612⟩,⟨(R u109 Z2324 109),(R (R Z6784 u18 18) u82 82),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z249,Z3715,Z249,Z249⟩,⟨Z1111,(R (R Z5043 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1849,(R (R Z5547 u56 56) u120 120),Z1849,Z1849⟩,⟨(R u113 Z2553 113),Z7003,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z383,Z4120,Z383,Z383⟩,⟨Z1233,(R Z5142 u78 78),Z1233,Z1233⟩,⟨Z1996,Z5697,Z1996,Z1996⟩,⟨Z2827,(R (R (R Z7300 u16 16) u18 18) u82 82),Z2827,Z2827⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4700 u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1490,Z5258,Z1490,Z1490⟩,⟨Z2205,(R (R (R Z5857 u56 56) u120 120) u124 124),Z2205,Z2205⟩,⟨(R (R u126 Z3208 126) u128 128),(R (R Z7432 u18 18) u82 82),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z959,Z4925,Z959,Z959⟩,⟨Z1654,(R (R Z5451 u86 86) u124 124),Z1654,Z1654⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6834,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3762,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1161,(R Z5067 u78 78),Z1161,Z1161⟩,⟨Z1882,(R Z5585 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2616 113),Z7098,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z401,Z4404,Z401,Z401⟩,⟨Z1293,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1293,Z1293⟩,⟨Z2047,(R Z5735 u124 124),Z2047,Z2047⟩,⟨Z2942,(R Z7329 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u92 Z610 92),(R Z4754 u78 78),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1516,(R (R Z5294 u56 56) u120 120),Z1516,Z1516⟩,⟨(R u107 Z2232 107),Z6200,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3283 64),(R (R Z7466 u18 18) u82 82),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z174,Z3615,Z174,Z174⟩,⟨Z1008,(R (R Z4975 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1746,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1746,Z1746⟩,⟨(R Z2484 u128 128),Z6905,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,⟨Z1183,(R (R (R Z5099 u78 78) u86 86) u124 124),Z1183,Z1183⟩,⟨(R u109 Z1931 109),(R Z5624 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z7181 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z463,(R (R Z4498 u56 56) u120 120),Z463,Z463⟩,⟨(R Z1381 u28 28),Z5199,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2079,Z5774,Z2079,Z2079⟩,⟨(R u43 Z3016 43),(R Z7371 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4810 u86 86) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1573,(R Z5337 u124 124),Z1573,Z1573⟩,⟨(R u43 Z2249 43),(R (R Z6314 u18 18) u82 82),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3366,Z7531,Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3451,Z7657,(R u65 Z29 65)⟩,⟨Z774,(R (R Z4855 u56 56) u120 120),Z774,Z774⟩,⟨Z1599,(R Z5394 u124 124),Z1599,Z1599⟩,⟨(R u45 Z2311 45),(R Z6748 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z213 1),Z3677,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1090 u86 86),Z5013,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u107 Z1818 107),Z5524,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R (R Z6942 u18 18) u82 82),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z365,Z3886,Z365,Z365⟩,⟨Z1203,(R (R Z5126 u78 78) u90 90),Z1203,Z1203⟩,⟨Z1984,Z5662,Z1984,Z1984⟩,⟨(R u126 Z2777 126),Z7257,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4608 u56 56) u120 120),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R Z5235 u90 90),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨Z2155,(R Z5829 u124 124),Z2155,Z2155⟩,⟨(R u109 Z3150 109),(R (R Z7418 u18 18) u82 82),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3517,Z7787,(R u65 Z70 65)⟩,⟨(R Z827 u78 78),(R (R (R Z4898 u56 56) u120 120) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1616,(R (R Z5434 u86 86) u90 90),Z1616,Z1616⟩,⟨(R u109 Z2328 109),(R (R Z6789 u18 18) u82 82),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z261,Z3721,Z261,Z261⟩,⟨Z1149,(R Z5048 u124 124),Z1149,Z1149⟩,⟨Z1858,(R (R Z5562 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2577 49),Z7007,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z389,(R (R (R Z4176 u56 56) u78 78) u120 120),Z389,Z389⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5147 u78 78),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2017,(R (R (R Z5702 u56 56) u120 120) u124 124),Z2017,Z2017⟩,⟨Z2831,(R (R (R Z7304 u16 16) u18 18) u82 82),Z2831,Z2831⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z4711 u56 56) u120 120) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1497,(R Z5265 u124 124),Z1497,Z1497⟩,⟨(R u43 Z2213 43),(R (R Z5865 u56 56) u120 120),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3213 64),(R (R Z7439 u18 18) u82 82),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨Z146,Z3574,Z146,Z146⟩,⟨Z968,Z4932,Z968,Z968⟩,⟨(R u92 Z1662 92),(R Z5459 u86 86),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6851,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z309,Z3767,Z309,Z309⟩,⟨Z1165,(R Z5072 u78 78),Z1165,Z1165⟩,⟨Z1886,(R (R (R Z5594 u56 56) u90 90) u120 120),Z1886,Z1886⟩,⟨Z2648,Z7120,Z2648,Z2648⟩⟩,⟨⟨Z405,(R Z4412 u124 124),Z405,Z405⟩,⟨(R Z1304 u90 90),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2051,Z5742,Z2051,Z2051⟩,⟨Z2960,(R Z7338 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R u45 Z622 45),(R Z4758 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1521,Z5302,Z1521,Z1521⟩,⟨(R u107 Z2237 107),(R (R (R Z6236 u16 16) u18 18) u82 82),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3325,(R (R Z7479 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z180,Z3619,Z180,Z180⟩,⟨(R u92 Z1023 92),(R Z4984 u90 90),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1756,(R Z5498 u86 86),Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6915,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z341,Z3848,Z341,Z341⟩,⟨Z1187,(R Z5104 u78 78),Z1187,Z1187⟩,⟨Z1955,(R (R Z5635 u90 90) u124 124),Z1955,Z1955⟩,⟨(R u49 Z2693 49),(R (R Z7188 u18 18) u82 82),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z478,(R Z4504 u124 124),Z478,Z478⟩,⟨(R Z1385 u28 28),(R Z5205 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2086,(R (R Z5779 u56 56) u120 120),Z2086,Z2086⟩,⟨(R u107 Z3042 107),(R Z7380 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z697 u16 16),Z4819,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1577,(R (R Z5349 u90 90) u124 124),Z1577,Z1577⟩,⟨(R u107 Z2269 107),(R (R Z6336 u18 18) u82 82),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3390,Z7567,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3399,Z7599,(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R (R (R Z4834 u56 56) u90 90) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1583,Z5366,Z1583,Z1583⟩,⟨(R u107 Z2277 107),Z6580,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z187,Z3639,Z187,Z187⟩,⟨(R u92 Z1035 92),Z4997,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1775,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1775,Z1775⟩,⟨(R u113 Z2507 113),(R Z6925 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z349,Z3861,Z349,Z349⟩,⟨Z1192,(R (R Z5112 u78 78) u124 124),Z1192,Z1192⟩,⟨Z1967,(R (R (R Z5643 u56 56) u90 90) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2713 113),(R (R Z7194 u18 18) u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z500,(R (R Z4537 u56 56) u120 120),Z500,Z500⟩,⟨(R u92 Z1392 92),(R Z5217 u86 86),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R Z2098 u120 120),(R (R Z5798 u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u64 Z3063 64),(R (R Z7399 u18 18) u82 82),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z35,Z3458,Z7713,Z35⟩,⟨Z810,(R (R Z4864 u56 56) u120 120),Z810,Z810⟩,⟨Z1605,(R Z5409 u124 124),Z1605,Z1605⟩,⟨(R u109 Z2316 109),(R Z6770 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,Z5024,Z1098,Z1098⟩,⟨Z1833,Z5532,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z6963,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z376,Z4104,Z376,Z376⟩,⟨Z1212,(R Z5132 u78 78),Z1212,Z1212⟩,⟨Z1989,(R (R Z5683 u56 56) u120 120),Z1989,Z1989⟩,⟨Z2804,Z7278,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4660 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1467,Z5248,Z1467,Z1467⟩,⟨Z2179,(R Z5844 u124 124),Z2179,Z2179⟩,⟨(R u126 Z3201 126),(R (R Z7425 u18 18) u82 82),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3531,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4909 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1623,(R (R Z5442 u86 86) u90 90),Z1623,Z1623⟩,⟨(R u45 Z2334 45),Z6813,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z277,Z3739,Z277,Z277⟩,⟨Z1154,(R (R Z5058 u78 78) u86 86),Z1154,Z1154⟩,⟨Z1869,(R Z5574 u124 124),Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R Z7065 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z394,(R Z4350 u86 86),Z394,Z394⟩,⟨Z1254,(R (R (R Z5153 u56 56) u78 78) u120 120),Z1254,Z1254⟩,⟨Z2028,Z5716,Z2028,Z2028⟩,⟨(R Z2837 u120 120),(R Z7312 u16 16),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4720 u56 56) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1506,Z5271,Z1506,Z1506⟩,⟨(R u43 Z2224 43),(R (R Z6044 u18 18) u82 82),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3260 u128 128),(R (R Z7455 u18 18) u82 82),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3591,Z160,Z160⟩,⟨Z985,Z4946,Z985,Z985⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5476 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6886 u18 18) u82 82),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z323,Z3799,Z323,Z323⟩,⟨Z1176,(R (R Z5085 u78 78) u124 124),Z1176,Z1176⟩,⟨(R u45 Z1892 45),(R (R Z5605 u90 90) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2664,Z7142,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4454 u56 56) u90 90) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1317,Z1317⟩,⟨Z2060,(R (R Z5749 u56 56) u120 120),Z2060,Z2060⟩,⟨(R u126 Z2978 126),(R Z7362 u16 16),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4793,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1530,(R (R Z5309 u56 56) u120 120),Z1530,Z1530⟩,⟨Z2242,(R Z6281 u16 16),Z2242,Z2242⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3418,Z7634,(R u65 Z22 65)⟩,⟨Z753,Z4841,Z753,Z753⟩,⟨Z1587,Z5377,Z1587,Z1587⟩,⟨(R u45 Z2300 45),Z6714,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z191,Z3653,Z191,Z191⟩,⟨Z1045,Z5003,Z1045,Z1045⟩,⟨Z1780,(R Z5512 u90 90),Z1780,Z1780⟩,⟨(R u113 Z2511 113),(R (R Z6934 u18 18) u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3866,Z353,Z353⟩,⟨Z1196,(R (R Z5117 u78 78) u90 90),Z1196,Z1196⟩,⟨Z1973,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1973,Z1973⟩,⟨(R u113 Z2720 113),Z7207,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4544 u124 124),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1403,(R Z5222 u90 90),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5808 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7406 u18 18) u82 82),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,Z7771,(R u1 Z42 1)⟩,⟨Z820,(R Z4873 u124 124),Z820,Z820⟩,⟨Z1609,(R Z5416 u124 124),Z1609,Z1609⟩,⟨(R u109 Z2321 109),(R (R Z6779 u18 18) u82 82),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,(R Z5033 u124 124),Z1105,Z1105⟩,⟨Z1841,Z5541,Z1841,Z1841⟩,⟨(R u113 Z2549 113),Z6976,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z380,(R Z4110 u124 124),Z380,Z380⟩,⟨(R Z1224 u56 56),(R Z5137 u78 78),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1993,Z5693,Z1993,Z1993⟩,⟨(R Z2810 u56 56),(R (R (R Z7296 u16 16) u18 18) u82 82),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4694 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1487,(R (R Z5254 u56 56) u120 120),Z1487,Z1487⟩,⟨Z2202,(R (R Z5853 u56 56) u120 120),Z2202,Z2202⟩,⟨(R (R u126 Z3205 126) u128 128),(R (R Z7429 u18 18) u82 82),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z936,(R (R (R Z4917 u56 56) u78 78) u120 120),Z936,Z936⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5447 u86 86),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 Z2357 109),Z6824,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z296 u86 86),Z3759,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1158,(R Z5064 u78 78),Z1158,Z1158⟩,⟨Z1878,Z5580,Z1878,Z1878⟩,⟨(R u113 Z2612 113),(R (R Z7078 u18 18) u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z398,(R (R Z4358 u86 86) u124 124),Z398,Z398⟩,⟨Z1278,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1278,Z1278⟩,⟨Z2043,(R (R Z5728 u56 56) u120 120),Z2043,Z2043⟩,⟨(R u113 Z2928 113),(R Z7323 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4747 u56 56) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1513,Z5276,Z1513,Z1513⟩,⟨(R u107 Z2228 107),(R Z6170 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3270 64),(R (R Z7459 u18 18) u82 82),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z165,Z3610,Z165,Z165⟩,⟨Z995,(R (R Z4963 u86 86) u124 124),Z995,Z995⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5484 u56 56) u86 86) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2479,Z6895,Z2479,Z2479⟩⟩,⟨⟨Z331,Z3818,Z331,Z331⟩,⟨Z1180,(R (R Z5096 u78 78) u86 86),Z1180,Z1180⟩,⟨(R u109 Z1924 109),(R Z5616 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u120 120),(R Z7177 u16 16),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4468 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1333 u18 18) u28 28),(R (R (R Z5189 u56 56) u78 78) u120 120),(R (R Z1333 u18 18) u28 28),(R (R Z1333 u18 18) u28 28)⟩,⟨(R Z2072 u56 56),(R (R Z5764 u56 56) u120 120),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u43 Z3005 43),(R Z7366 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4802 u86 86),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u126 Z1549 126),Z5328,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2246 43),(R (R Z6302 u18 18) u82 82),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3353,Z7513,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3436,Z7654,(R u65 Z26 65)⟩,⟨Z767,Z4848,Z767,Z767⟩,⟨Z1591,Z5384,Z1591,Z1591⟩,⟨(R u45 Z2308 45),Z6724,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3672,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1082,(R (R Z5008 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u43 Z1789 43),(R (R (R Z5517 u56 56) u90 90) u120 120),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),(R (R Z6939 u18 18) u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z359,Z3881,Z359,Z359⟩,⟨Z1200,(R (R Z5122 u78 78) u90 90),Z1200,Z1200⟩,⟨Z1980,Z5658,Z1980,Z1980⟩,⟨Z2734,Z7232,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4574 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1447 92),(R (R Z5231 u56 56) u120 120),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5819 u56 56) u120 120),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3143 109),(R (R Z7414 u18 18) u82 82),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,Z7782,(R u65 Z65 65)⟩,⟨(R Z824 u78 78),(R (R Z4890 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1613,(R Z5430 u86 86),Z1613,Z1613⟩,⟨(R u109 Z2325 109),(R (R Z6786 u18 18) u82 82),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z255,Z3716,Z255,Z255⟩,⟨Z1115,(R Z5044 u124 124),Z1115,Z1115⟩,⟨Z1850,Z5550,Z1850,Z1850⟩,⟨(R u113 Z2554 113),Z7004,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z384,(R Z4170 u78 78),Z384,Z384⟩,⟨Z1235,(R Z5143 u78 78),Z1235,Z1235⟩,⟨Z1999,(R (R Z5698 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2828,(R (R (R Z7301 u16 16) u18 18) u82 82),Z2828,Z2828⟩⟩,⟨⟨(R Z587 u16 16),Z4708,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1494,Z5262,Z1494,Z1494⟩,⟨Z2206,(R (R Z5859 u56 56) u120 120),Z2206,Z2206⟩,⟨(R u126 Z3209 126),(R (R Z7435 u18 18) u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3569,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z960,Z4926,Z960,Z960⟩,⟨(R u92 Z1656 92),(R Z5453 u86 86),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6848,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨Z1162,(R Z5068 u78 78),Z1162,Z1162⟩,⟨Z1883,(R Z5587 u90 90),Z1883,Z1883⟩,⟨(R u113 Z2617 113),Z7099,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z402,(R (R Z4406 u56 56) u120 120),Z402,Z402⟩,⟨Z1299,(R (R Z5169 u78 78) u124 124),Z1299,Z1299⟩,⟨Z2048,Z5738,Z2048,Z2048⟩,⟨Z2946,(R Z7334 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4755 u78 78) u90 90),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1518,Z5298,Z1518,Z1518⟩,⟨(R u107 Z2233 107),(R (R (R Z6233 u16 16) u18 18) u82 82),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3317,(R (R Z7474 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z176,Z3616,Z176,Z176⟩,⟨(R u92 Z1020 92),(R Z4976 u124 124),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1749,(R Z5493 u86 86),Z1749,Z1749⟩,⟨(R Z2485 u128 128),Z6908,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z335,Z3825,Z335,Z335⟩,⟨Z1184,(R (R Z5101 u78 78) u86 86),Z1184,Z1184⟩,⟨Z1939,(R (R (R Z5628 u56 56) u90 90) u120 120),Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z7182 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,(R (R Z4499 u56 56) u120 120),Z471,Z471⟩,⟨(R Z1382 u28 28),Z5200,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2080,(R (R Z5775 u56 56) u120 120),Z2080,Z2080⟩,⟨(R u43 Z3018 43),(R Z7373 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4812 u86 86),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1574,Z5339,Z1574,Z1574⟩,⟨(R u43 Z2250 43),(R (R Z6316 u18 18) u82 82),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3384,Z7533,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3452,Z7697,(R u65 Z30 65)⟩,⟨Z775,(R Z4856 u124 124),Z775,Z775⟩,⟨Z1600,(R (R Z5399 u56 56) u120 120),Z1600,Z1600⟩,⟨(R u45 Z2312 45),(R (R Z6749 u18 18) u82 82),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z218,Z3680,Z218,Z218⟩,⟨(R Z1091 u86 86),Z5015,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R u107 Z1819 107),Z5527,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2521 113),(R (R Z6943 u18 18) u82 82),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z366,Z4032,Z366,Z366⟩,⟨Z1204,(R Z5127 u78 78),Z1204,Z1204⟩,⟨Z1985,Z5667,Z1985,Z1985⟩,⟨(R (R Z2783 u86 86) u120 120),Z7259,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u43 Z530 43),Z4632,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R Z5237 u90 90),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨Z2175,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2175,Z2175⟩,⟨(R u109 Z3151 109),(R (R Z7419 u18 18) u82 82),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3519,Z7788,(R Z87 u82 82)⟩,⟨Z828,(R (R Z4900 u56 56) u120 120),Z828,Z828⟩,⟨Z1617,(R (R Z5437 u86 86) u90 90),Z1617,Z1617⟩,⟨Z2329,Z6797,Z2329,Z2329⟩⟩,⟨⟨Z262,Z3724,Z262,Z262⟩,⟨Z1150,Z5050,Z1150,Z1150⟩,⟨Z1859,(R Z5563 u124 124),Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R (R (R Z7053 u16 16) u18 18) u82 82),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z390,(R Z4188 u78 78),Z390,Z390⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z5148 u78 78),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2018,(R (R Z5704 u56 56) u120 120),Z2018,Z2018⟩,⟨Z2833,(R (R (R Z7305 u16 16) u18 18) u82 82),Z2833,Z2833⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z4712 u56 56) u120 120) u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1498,Z5267,Z1498,Z1498⟩,⟨(R u43 Z2214 43),(R Z5867 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3220 64),(R (R Z7440 u18 18) u82 82),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z148,Z3575,Z148,Z148⟩,⟨Z969,(R (R Z4933 u56 56) u120 120),Z969,Z969⟩,⟨(R u92 Z1663 92),(R (R (R Z5460 u56 56) u86 86) u120 120),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6852,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z310,Z3773,Z310,Z310⟩,⟨Z1166,(R (R Z5075 u78 78) u90 90),Z1166,Z1166⟩,⟨Z1887,(R (R Z5595 u90 90) u124 124),Z1887,Z1887⟩,⟨(R Z2649 u56 56),Z7137,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z406,(R Z4422 u90 90),Z406,Z406⟩,⟨(R Z1305 u90 90),(R Z5178 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2053,(R (R Z5743 u56 56) u120 120),Z2053,Z2053⟩,⟨Z2962,(R Z7339 u16 16),Z2962,Z2962⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1522,(R (R Z5303 u56 56) u120 120),Z1522,Z1522⟩,⟨(R u107 Z2238 107),(R Z6241 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3326,(R (R Z7483 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z183,Z3620,Z183,Z183⟩,⟨(R u92 Z1024 92),(R Z4986 u90 90),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1768,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2496 49),(R (R (R Z6917 u16 16) u18 18) u82 82),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,⟨Z1188,(R Z5106 u78 78),Z1188,Z1188⟩,⟨Z1956,(R Z5637 u90 90),Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R (R Z7189 u18 18) u82 82),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z481,Z4510,Z481,Z481⟩,⟨(R u92 Z1387 92),(R (R Z5209 u86 86) u90 90),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2088,(R Z5780 u124 124),Z2088,Z2088⟩,⟨(R u107 Z3044 107),(R Z7383 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z724,Z4821,Z724,Z724⟩,⟨Z1578,(R Z5351 u90 90),Z1578,Z1578⟩,⟨(R u107 Z2270 107),(R (R Z6342 u18 18) u82 82),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3392,Z7569,Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3401,Z7600,(R u65 Z19 65)⟩,⟨(R Z749 u16 16),(R (R Z4835 u90 90) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1584,(R (R Z5369 u56 56) u120 120),Z1584,Z1584⟩,⟨(R u45 Z2297 45),Z6590,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z188,Z3641,Z188,Z188⟩,⟨(R Z1038 u82 82),(R (R Z4998 u56 56) u120 120),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1777,(R (R Z5507 u86 86) u124 124),Z1777,Z1777⟩,⟨(R u113 Z2508 113),(R Z6928 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z350,Z3862,Z350,Z350⟩,⟨Z1193,(R Z5114 u78 78),Z1193,Z1193⟩,⟨Z1969,(R (R Z5644 u90 90) u124 124),Z1969,Z1969⟩,⟨(R u113 Z2714 113),(R (R Z7196 u18 18) u82 82),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4538 u56 56) u120 120),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u92 Z1393 92),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R Z2099 u120 120),(R Z5799 u124 124),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z3076 u28 28),(R (R Z7400 u18 18) u82 82),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,Z7718,(R u1 Z36 1)⟩,⟨Z811,Z4867,Z811,Z811⟩,⟨Z1606,Z5411,Z1606,Z1606⟩,⟨(R u109 Z2317 109),(R Z6773 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3691,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1099,(R (R Z5025 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1837,Z5537,Z1837,Z1837⟩,⟨(R u49 Z2527 49),Z6964,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4106 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1213,(R Z5133 u78 78),Z1213,Z1213⟩,⟨Z1990,(R Z5684 u124 124),Z1990,Z1990⟩,⟨Z2806,(R (R (R Z7293 u16 16) u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u107 Z547 107),Z4676,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1468,Z5249,Z1468,Z1468⟩,⟨Z2195,(R (R (R Z5847 u56 56) u120 120) u124 124),Z2195,Z2195⟩,⟨(R u126 Z3202 126),(R (R Z7426 u18 18) u82 82),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨Z113,Z3545,Z113,Z113⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4911 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1625,(R Z5443 u86 86),Z1625,Z1625⟩,⟨(R u45 Z2336 45),Z6815,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z286,Z3741,Z286,Z286⟩,⟨Z1155,(R (R Z5060 u78 78) u90 90),Z1155,Z1155⟩,⟨Z1873,Z5576,Z1873,Z1873⟩,⟨(R u113 Z2603 113),(R (R Z7069 u18 18) u82 82),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z395,(R Z4352 u86 86),Z395,Z395⟩,⟨Z1255,(R (R Z5154 u78 78) u124 124),Z1255,Z1255⟩,⟨Z2032,(R (R Z5721 u56 56) u120 120),Z2032,Z2032⟩,⟨(R Z2838 u120 120),(R Z7317 u16 16),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z602,(R Z4738 u90 90),Z602,Z602⟩,⟨Z1507,Z5272,Z1507,Z1507⟩,⟨(R u43 Z2225 43),Z6054,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3261 u128 128),(R (R Z7456 u18 18) u82 82),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z161,Z3593,Z161,Z161⟩,⟨Z986,(R (R Z4948 u56 56) u120 120),Z986,Z986⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2435,Z6888,Z2435,Z2435⟩⟩,⟨⟨Z328,Z3800,Z328,Z328⟩,⟨Z1177,(R (R (R Z5089 u78 78) u86 86) u90 90),Z1177,Z1177⟩,⟨(R u45 Z1899 45),(R Z5612 u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2670,(R (R (R Z7173 u16 16) u18 18) u82 82),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4456 u56 56) u90 90) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1326,(R (R Z5184 u78 78) u124 124),Z1326,Z1326⟩,⟨Z2062,(R Z5751 u124 124),Z2062,Z2062⟩,⟨(R u126 Z2989 126),(R Z7363 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4795 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1531,(R Z5311 u124 124),Z1531,Z1531⟩,⟨(R u43 Z2243 43),(R (R Z6296 u18 18) u82 82),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3345,Z7493,Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,Z7635,(R u65 Z23 65)⟩,⟨Z758,Z4843,Z758,Z758⟩,⟨Z1588,(R (R Z5378 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u45 Z2301 45),(R (R Z6716 u18 18) u82 82),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z192,Z3654,Z192,Z192⟩,⟨Z1056,Z5004,Z1056,Z1056⟩,⟨Z1781,(R Z5513 u90 90),Z1781,Z1781⟩,⟨(R u113 Z2512 113),(R (R Z6935 u18 18) u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z354,Z3868,Z354,Z354⟩,⟨Z1197,(R (R Z5118 u78 78) u90 90),Z1197,Z1197⟩,⟨Z1975,(R (R Z5651 u90 90) u124 124),Z1975,Z1975⟩,⟨(R u113 Z2725 113),Z7215,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z4552,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1412,Z5224,Z1412,Z1412⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7409 u18 18) u82 82),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z7773,(R u1 Z44 1)⟩,⟨Z821,(R (R Z4879 u56 56) u120 120),Z821,Z821⟩,⟨Z1610,(R Z5420 u86 86),Z1610,Z1610⟩,⟨(R u109 Z2322 109),(R (R Z6780 u18 18) u82 82),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3712,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1109,(R (R Z5038 u56 56) u120 120),Z1109,Z1109⟩,⟨Z1844,Z5544,Z1844,Z1844⟩,⟨(R u113 Z2550 113),Z7001,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z381,(R Z4111 u124 124),Z381,Z381⟩,⟨(R Z1226 u56 56),(R Z5138 u78 78),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1994,(R (R Z5694 u56 56) u120 120),Z1994,Z1994⟩,⟨(R Z2811 u56 56),(R (R (R Z7298 u16 16) u18 18) u82 82),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4696 u56 56) u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1488,(R Z5255 u124 124),Z1488,Z1488⟩,⟨Z2203,(R Z5854 u124 124),Z2203,Z2203⟩,⟨(R (R u126 Z3206 126) u128 128),(R (R Z7430 u18 18) u82 82),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3563,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z941,(R (R Z4918 u78 78) u124 124),Z941,Z941⟩,⟨(R u92 Z1652 92),(R Z5449 u86 86),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6826,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3760,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1159,(R Z5065 u78 78),Z1159,Z1159⟩,⟨Z1879,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z7086,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z399,(R Z4366 u86 86),Z399,Z399⟩,⟨Z1280,(R (R Z5162 u78 78) u124 124),Z1280,Z1280⟩,⟨Z2044,(R Z5729 u124 124),Z2044,Z2044⟩,⟨(R u113 Z2934 113),(R Z7324 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u92 Z608 92),(R Z4748 u124 124),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1514,(R (R Z5281 u56 56) u120 120),Z1514,Z1514⟩,⟨(R u107 Z2229 107),(R (R Z6174 u18 18) u82 82),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3271 64),(R (R Z7463 u18 18) u82 82),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨Z172,Z3613,Z172,Z172⟩,⟨Z996,(R Z4965 u86 86),Z996,Z996⟩,⟨Z1731,(R (R Z5485 u86 86) u124 124),Z1731,Z1731⟩,⟨(R Z2482 u128 128),(R Z6901 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z332,Z3821,Z332,Z332⟩,⟨Z1181,(R (R Z5097 u78 78) u86 86),Z1181,Z1181⟩,⟨(R u109 Z1925 109),(R (R (R Z5621 u56 56) u90 90) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7179 u16 16),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨Z1360,(R (R Z5191 u78 78) u124 124),Z1360,Z1360⟩,⟨Z2076,(R Z5765 u124 124),Z2076,Z2076⟩,⟨(R u43 Z3009 43),(R Z7367 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4808 u86 86),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),Z5329,(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u43 Z2247 43),(R (R Z6304 u18 18) u82 82),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3357,Z7514,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,Z7655,(R u65 Z27 65)⟩,⟨Z772,Z4849,Z772,Z772⟩,⟨Z1592,(R (R Z5386 u56 56) u120 120),Z1592,Z1592⟩,⟨(R u45 Z2309 45),Z6736,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z205 1),Z3674,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1083,(R Z5009 u124 124),Z1083,Z1083⟩,⟨Z1807,(R (R Z5518 u90 90) u124 124),Z1807,Z1807⟩,⟨(R u113 Z2516 113),(R (R Z6940 u18 18) u82 82),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z360,Z3884,Z360,Z360⟩,⟨Z1201,(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),Z1201,Z1201⟩,⟨Z1981,(R (R Z5659 u56 56) u120 120),Z1981,Z1981⟩,⟨(R (R Z2755 u56 56) u62 62),Z7233,(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4575 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u92 Z1456 92),(R Z5232 u124 124),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5824 u56 56) u120 120),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3145 109),(R (R Z7415 u18 18) u82 82),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,Z7784,(R u65 Z66 65)⟩,⟨(R Z825 u78 78),Z4893,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1614,(R (R Z5431 u86 86) u90 90),Z1614,Z1614⟩,⟨(R u109 Z2326 109),(R (R Z6787 u18 18) u82 82),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z256,Z3718,Z256,Z256⟩,⟨(R Z1116 u18 18),Z5046,(R Z1116 u18 18),(R Z1116 u18 18)⟩,⟨Z1853,Z5551,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z7005,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z387,(R Z4172 u78 78),Z387,Z387⟩,⟨Z1244,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1244,Z1244⟩,⟨Z2003,(R Z5699 u124 124),Z2003,Z2003⟩,⟨Z2829,(R (R (R Z7302 u16 16) u18 18) u82 82),Z2829,Z2829⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z4709 u56 56) u120 120) u124 124),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1495,Z5263,Z1495,Z1495⟩,⟨(R u43 Z2211 43),(R Z5861 u124 124),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R (R Z7436 u18 18) u82 82),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3570,Z139,Z139⟩,⟨Z962,Z4927,Z962,Z962⟩,⟨(R u92 Z1657 92),(R Z5456 u86 86),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6849,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z304,Z3764,Z304,Z304⟩,⟨Z1163,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1163,Z1163⟩,⟨Z1884,(R Z5590 u90 90),Z1884,Z1884⟩,⟨Z2628,Z7109,Z2628,Z2628⟩⟩,⟨⟨Z403,(R (R Z4408 u56 56) u120 120),Z403,Z403⟩,⟨(R Z1301 u90 90),(R Z5171 u78 78),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2049,(R (R Z5739 u56 56) u120 120),Z2049,Z2049⟩,⟨Z2949,(R Z7335 u16 16),Z2949,Z2949⟩⟩,⟨⟨Z613,(R Z4756 u78 78),Z613,Z613⟩,⟨Z1519,(R (R Z5299 u56 56) u120 120),Z1519,Z1519⟩,⟨(R u107 Z2234 107),(R (R (R Z6234 u16 16) u18 18) u82 82),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3321,(R (R Z7475 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z178,Z3617,Z178,Z178⟩,⟨Z1021,(R Z4981 u90 90),Z1021,Z1021⟩,⟨Z1754,(R Z5494 u86 86),Z1754,Z1754⟩,⟨(R Z2486 u128 128),Z6910,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z336,Z3830,Z336,Z336⟩,⟨Z1185,(R (R Z5102 u78 78) u90 90),Z1185,Z1185⟩,⟨Z1943,(R (R Z5629 u90 90) u124 124),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R Z7183 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z472,(R (R Z4500 u56 56) u120 120),Z472,Z472⟩,⟨(R Z1383 u28 28),Z5201,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2082,(R Z5776 u124 124),Z2082,Z2082⟩,⟨(R u107 Z3037 107),(R Z7374 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z695 u16 16),Z4816,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1575,(R Z5341 u90 90),Z1575,Z1575⟩,⟨(R u43 Z2251 43),(R (R Z6320 u18 18) u82 82),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3385,Z7534,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3454,Z7699,(R u65 Z31 65)⟩,⟨Z776,Z4860,Z776,Z776⟩,⟨Z1601,(R (R Z5404 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u109 Z2313 109),Z6752,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1093 u86 86),(R (R Z5017 u56 56) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z1827 107),(R (R Z5528 u56 56) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2522,(R (R Z6944 u18 18) u82 82),Z2522,Z2522⟩⟩,⟨⟨Z369,(R (R Z4034 u56 56) u120 120),Z369,Z369⟩,⟨Z1206,(R Z5128 u78 78),Z1206,Z1206⟩,⟨Z1986,(R (R Z5668 u56 56) u120 120),Z1986,Z1986⟩,⟨Z2787,Z7260,Z2787,Z2787⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4634 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (R (R Z5243 u56 56) u90 90) u120 120),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2176,(R (R Z5834 u56 56) u120 120),Z2176,Z2176⟩,⟨(R u126 Z3189 126),(R (R Z7420 u18 18) u82 82),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,Z7789,(R u1 Z89 1)⟩,⟨(R Z829 u78 78),(R Z4902 u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1618,(R (R Z5438 u86 86) u90 90),Z1618,Z1618⟩,⟨(R u45 Z2330 45),Z6806,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z263,Z3733,Z263,Z263⟩,⟨Z1151,(R (R (R Z5051 u56 56) u120 120) u124 124),Z1151,Z1151⟩,⟨Z1862,(R (R Z5568 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u49 Z2586 49),(R Z7054 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z391,(R (R Z4238 u56 56) u120 120),Z391,Z391⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z5149 u78 78),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2020,(R Z5706 u124 124),Z2020,Z2020⟩,⟨(R Z2834 u120 120),(R Z7307 u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4717 u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1500,Z5268,Z1500,Z1500⟩,⟨(R u43 Z2216 43),(R (R (R Z5870 u56 56) u120 120) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3237,(R (R Z7442 u18 18) u82 82),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z152,Z3578,Z152,Z152⟩,⟨Z980,(R Z4934 u124 124),Z980,Z980⟩,⟨Z1665,(R (R Z5461 u86 86) u124 124),Z1665,Z1665⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6853,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z314,Z3793,Z314,Z314⟩,⟨Z1167,(R Z5078 u78 78),Z1167,Z1167⟩,⟨Z1888,(R Z5598 u90 90),Z1888,Z1888⟩,⟨(R Z2650 u56 56),Z7139,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4424 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1306,Z1306⟩,⟨Z2054,(R Z5744 u124 124),Z2054,Z2054⟩,⟨Z2966,(R Z7340 u16 16),Z2966,Z2966⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4765 u78 78) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1524,(R Z5304 u124 124),Z1524,Z1524⟩,⟨(R u107 Z2239 107),(R Z6258 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3327,(R (R Z7484 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z184,Z3632,Z184,Z184⟩,⟨(R u92 Z1032 92),(R (R (R Z4987 u56 56) u90 90) u120 120),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1770,(R (R Z5500 u86 86) u124 124),Z1770,Z1770⟩,⟨(R u49 Z2497 49),(R Z6919 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z346,Z3858,Z346,Z346⟩,⟨Z1189,(R Z5109 u78 78),Z1189,Z1189⟩,⟨Z1964,(R (R (R Z5639 u56 56) u90 90) u120 120),Z1964,Z1964⟩,⟨(R u49 Z2700 49),(R (R Z7190 u18 18) u82 82),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z483,Z4514,Z483,Z483⟩,⟨(R u92 Z1388 92),(R Z5210 u86 86),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2090,(R (R (R Z5783 u56 56) u120 120) u124 124),Z2090,Z2090⟩,⟨(R u107 Z3045 107),(R Z7389 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z741,(R (R Z4822 u56 56) u120 120),Z741,Z741⟩,⟨Z1580,Z5352,Z1580,Z1580⟩,⟨(R u107 Z2272 107),(R (R Z6344 u18 18) u82 82),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3393,Z7580,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3412,Z7601,(R u65 Z20 65)⟩,⟨Z750,(R Z4837 u90 90),Z750,Z750⟩,⟨Z1585,(R Z5370 u124 124),Z1585,Z1585⟩,⟨(R u45 Z2298 45),Z6596,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z189,Z3649,Z189,Z189⟩,⟨Z1042,(R Z4999 u124 124),Z1042,Z1042⟩,⟨Z1778,(R Z5509 u90 90),Z1778,Z1778⟩,⟨(R u113 Z2509 113),(R Z6929 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z351,Z3863,Z351,Z351⟩,⟨Z1194,(R (R Z5115 u78 78) u90 90),Z1194,Z1194⟩,⟨Z1970,(R Z5646 u90 90),Z1970,Z1970⟩,⟨(R u113 Z2718 113),(R (R Z7198 u18 18) u82 82),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4540 u56 56) u120 120),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1394 92),(R (R Z5219 u86 86) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2100 u120 120),(R (R Z5803 u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3105,(R (R Z7402 u18 18) u82 82),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,Z7723,(R u1 Z37 1)⟩,⟨Z812,Z4870,Z812,Z812⟩,⟨Z1607,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1607,Z1607⟩,⟨(R u109 Z2319 109),(R Z6774 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1103,(R Z5026 u124 124),Z1103,Z1103⟩,⟨Z1838,(R (R Z5538 u56 56) u120 120),Z1838,Z1838⟩,⟨(R u49 Z2528 49),Z6973,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4108 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1215,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1215,Z1215⟩,⟨Z1991,(R (R Z5689 u56 56) u120 120),Z1991,Z1991⟩,⟨Z2807,(R (R (R Z7294 u16 16) u18 18) u82 82),Z2807,Z2807⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4680 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,Z5252,Z1471,Z1471⟩,⟨Z2197,(R (R Z5849 u56 56) u120 120),Z2197,Z2197⟩,⟨(R u126 Z3203 126),(R (R Z7427 u18 18) u82 82),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3547,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4913 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u64 Z1629 64),(R Z5445 u86 86),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u45 Z2338 45),Z6820,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3756,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1156,(R Z5061 u78 78),Z1156,Z1156⟩,⟨Z1876,(R (R Z5577 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R (R Z7070 u18 18) u82 82),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z396,(R (R (R Z4354 u56 56) u86 86) u120 120),Z396,Z396⟩,⟨Z1266,(R Z5156 u78 78),Z1266,Z1266⟩,⟨Z2038,(R Z5722 u124 124),Z2038,Z2038⟩,⟨Z2893,(R Z7320 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u92 Z603 92),Z4742,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1509,(R (R Z5273 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u107 Z2226 107),Z6066,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3262 u128 128),(R (R Z7457 u18 18) u82 82),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z163,Z3595,Z163,Z163⟩,⟨Z988,(R Z4961 u86 86),Z988,Z988⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5478 u86 86) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2457 u16 16),Z6889,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z329,Z3811,Z329,Z329⟩,⟨Z1178,(R (R Z5091 u78 78) u86 86),Z1178,Z1178⟩,⟨(R u45 Z1905 45),(R (R (R Z5613 u56 56) u90 90) u120 120),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7175 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4458 u90 90) u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1328 u18 18) u28 28),(R Z5186 u78 78),(R (R Z1328 u18 18) u28 28),(R (R Z1328 u18 18) u28 28)⟩,⟨Z2064,(R (R Z5757 u56 56) u120 120),Z2064,Z2064⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7364 u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4796 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1533,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1533,Z1533⟩,⟨(R u43 Z2244 43),(R (R Z6298 u18 18) u82 82),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3351,Z7501,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,Z7652,(R u65 Z24 65)⟩,⟨Z761,(R (R Z4845 u56 56) u120 120),Z761,Z761⟩,⟨Z1589,(R Z5379 u124 124),Z1589,Z1589⟩,⟨(R u45 Z2305 45),Z6719,(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z193,Z3656,Z193,Z193⟩,⟨Z1065,Z5006,Z1065,Z1065⟩,⟨Z1782,(R Z5515 u90 90),Z1782,Z1782⟩,⟨(R u113 Z2513 113),(R (R Z6937 u18 18) u82 82),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z356,Z3875,Z356,Z356⟩,⟨Z1198,(R (R Z5119 u78 78) u90 90),Z1198,Z1198⟩,⟨Z1976,Z5654,Z1976,Z1976⟩,⟨(R u113 Z2726 113),Z7229,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨(R u92 Z1444 92),Z5225,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5813 u56 56) u120 120),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7411 u18 18) u82 82),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,Z7776,(R u65 Z62 65)⟩,⟨Z822,(R Z4880 u124 124),Z822,Z822⟩,⟨Z1611,(R (R (R Z5427 u56 56) u86 86) u120 120),Z1611,Z1611⟩,⟨(R u109 Z2323 109),(R (R Z6781 u18 18) u82 82),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z247,Z3713,Z247,Z247⟩,⟨Z1110,Z5042,Z1110,Z1110⟩,⟨Z1847,Z5546,Z1847,Z1847⟩,⟨(R u113 Z2551 113),Z7002,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z382,(R Z4112 u124 124),Z382,Z382⟩,⟨Z1232,(R Z5140 u78 78),Z1232,Z1232⟩,⟨Z1995,(R Z5695 u124 124),Z1995,Z1995⟩,⟨(R Z2812 u56 56),(R (R (R Z7299 u16 16) u18 18) u82 82),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z565,(R Z4698 u124 124),Z565,Z565⟩,⟨Z1489,Z5257,Z1489,Z1489⟩,⟨Z2204,Z5856,Z2204,Z2204⟩,⟨(R (R u126 Z3207 126) u128 128),(R (R Z7431 u18 18) u82 82),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z954,(R Z4920 u78 78),Z954,Z954⟩,⟨Z1653,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1653,Z1653⟩,⟨(R u109 Z2360 109),Z6830,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3761,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1160,(R Z5066 u78 78),Z1160,Z1160⟩,⟨Z1880,(R (R Z5583 u56 56) u120 120),Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z7095,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z400,(R Z4372 u90 90),Z400,Z400⟩,⟨Z1292,(R Z5164 u78 78),Z1292,Z1292⟩,⟨Z2046,(R (R Z5734 u56 56) u120 120),Z2046,Z2046⟩,⟨(R u113 Z2937 113),(R Z7328 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z609,(R Z4751 u78 78),Z609,Z609⟩,⟨Z1515,(R (R Z5288 u56 56) u120 120),Z1515,Z1515⟩,⟨(R u107 Z2230 107),(R (R Z6176 u18 18) u82 82),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3274 64),(R (R Z7464 u18 18) u82 82),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨Z173,Z3614,Z173,Z173⟩,⟨Z999,(R Z4966 u90 90),Z999,Z999⟩,⟨Z1742,(R Z5487 u86 86),Z1742,Z1742⟩,⟨Z2483,(R (R Z6902 u18 18) u82 82),Z2483,Z2483⟩⟩,⟨⟨Z333,Z3822,Z333,Z333⟩,⟨Z1182,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z1182,Z1182⟩,⟨(R u109 Z1930 109),(R (R Z5622 u90 90) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7180 u16 16),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z459,(R (R Z4497 u56 56) u120 120),Z459,Z459⟩,⟨Z1371,Z5194,Z1371,Z1371⟩,⟨Z2077,(R (R Z5770 u56 56) u120 120),Z2077,Z2077⟩,⟨(R u43 Z3015 43),(R Z7368 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4809 u56 56) u86 86) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1572,(R (R Z5336 u56 56) u120 120),Z1572,Z1572⟩,⟨(R u43 Z2248 43),(R (R Z6306 u18 18) u82 82),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3359,Z7517,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3439,Z7656,(R u65 Z28 65)⟩,⟨Z773,Z4851,Z773,Z773⟩,⟨Z1597,(R (R Z5393 u56 56) u120 120),Z1597,Z1597⟩,⟨(R u45 Z2310 45),Z6739,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3675,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1089 u86 86),Z5011,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨(R u107 Z1815 107),(R Z5520 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R (R Z6941 u18 18) u82 82),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z363,Z3885,Z363,Z363⟩,⟨Z1202,(R (R (R Z5124 u78 78) u90 90) u124 124),Z1202,Z1202⟩,⟨Z1982,(R Z5660 u124 124),Z1982,Z1982⟩,⟨(R u126 Z2768 126),Z7236,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4576 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),Z5234,(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5828 u56 56) u120 120),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3147 109),(R (R Z7417 u18 18) u82 82),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,Z7785,(R u65 Z68 65)⟩,⟨(R Z826 u78 78),(R (R Z4894 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1615,(R (R Z5432 u86 86) u90 90),Z1615,Z1615⟩,⟨(R u109 Z2327 109),(R (R Z6788 u18 18) u82 82),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z258,Z3719,Z258,Z258⟩,⟨Z1148,(R (R Z5047 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1856,(R (R Z5555 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2576 49),Z7006,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z388,(R (R (R Z4174 u56 56) u78 78) u120 120),Z388,Z388⟩,⟨(R Z1248 u86 86),(R (R Z5145 u78 78) u124 124),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z2006,Z5701,Z2006,Z2006⟩,⟨Z2830,(R (R (R Z7303 u16 16) u18 18) u82 82),Z2830,Z2830⟩⟩,⟨⟨(R Z589 u28 28),(R (R (R Z4710 u56 56) u120 120) u124 124),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1496,(R (R Z5264 u56 56) u120 120),Z1496,Z1496⟩,⟨(R u43 Z2212 43),(R (R (R Z5863 u56 56) u120 120) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3211,(R (R Z7438 u18 18) u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z141,Z141⟩,⟨Z967,Z4931,Z967,Z967⟩,⟨Z1659,(R Z5458 u86 86),Z1659,Z1659⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6850,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z308,Z3765,Z308,Z308⟩,⟨Z1164,(R (R Z5070 u78 78) u124 124),Z1164,Z1164⟩,⟨Z1885,(R Z5593 u90 90),Z1885,Z1885⟩,⟨Z2642,Z7112,Z2642,Z2642⟩⟩,⟨⟨Z404,(R Z4410 u124 124),Z404,Z404⟩,⟨(R Z1302 u90 90),(R Z5172 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2050,(R Z5740 u124 124),Z2050,Z2050⟩,⟨Z2956,(R Z7337 u16 16),Z2956,Z2956⟩⟩,⟨⟨Z618,(R Z4757 u78 78),Z618,Z618⟩,⟨Z1520,(R Z5300 u124 124),Z1520,Z1520⟩,⟨(R u107 Z2235 107),(R (R (R Z6235 u16 16) u18 18) u82 82),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3322,(R (R Z7477 u18 18) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z179,Z3618,Z179,Z179⟩,⟨Z1022,(R Z4982 u90 90),Z1022,Z1022⟩,⟨Z1755,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2493 49),Z6911,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z340,Z3842,Z340,Z340⟩,⟨Z1186,(R Z5103 u78 78),Z1186,Z1186⟩,⟨Z1949,(R (R (R Z5634 u56 56) u90 90) u120 120),Z1949,Z1949⟩,⟨(R u49 Z2692 49),(R Z7184 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z475,(R Z4502 u124 124),Z475,Z475⟩,⟨(R Z1384 u28 28),(R (R Z5204 u56 56) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2084,Z5778,Z2084,Z2084⟩,⟨(R u107 Z3041 107),(R Z7378 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z696,Z4818,Z696,Z696⟩,⟨Z1576,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1576,Z1576⟩,⟨(R u43 Z2252 43),(R (R Z6332 u18 18) u82 82),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3388,Z7536,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3455,Z7700,(R u65 Z32 65)⟩,⟨Z808,Z4861,Z808,Z808⟩,⟨Z1602,(R Z5405 u124 124),Z1602,Z1602⟩,⟨(R u109 Z2314 109),(R (R (R Z6764 u16 16) u18 18) u82 82),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3683,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,(R Z5018 u124 124),Z1094,Z1094⟩,⟨(R u107 Z1828 107),(R Z5529 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2523 49),Z6950,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z372,(R (R Z4036 u56 56) u120 120),Z372,Z372⟩,⟨Z1207,(R Z5129 u78 78),Z1207,Z1207⟩,⟨Z1987,(R (R Z5676 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2801,Z7263,Z2801,Z2801⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4636 u56 56) u120 120),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R Z5244 u90 90) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨Z2177,(R (R Z5839 u56 56) u120 120),Z2177,Z2177⟩,⟨(R u126 Z3191 126),(R (R Z7421 u18 18) u82 82),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z7791,(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4904 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1619,(R (R (R (R Z5439 u56 56) u86 86) u90 90) u120 120),Z1619,Z1619⟩,⟨(R u45 Z2331 45),Z6809,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z264,Z3735,Z264,Z264⟩,⟨Z1152,(R (R Z5053 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1863,(R Z5569 u124 124),Z1863,Z1863⟩,⟨(R u49 Z2587 49),(R Z7056 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z392,(R (R Z4240 u56 56) u120 120),Z392,Z392⟩,⟨(R Z1252 u120 120),(R Z5151 u78 78),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2021,Z5712,Z2021,Z2021⟩,⟨(R Z2835 u120 120),(R Z7308 u16 16),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z596,(R (R Z4718 u56 56) u120 120),Z596,Z596⟩,⟨Z1501,Z5269,Z1501,Z1501⟩,⟨(R u43 Z2222 43),(R (R Z5972 u18 18) u82 82),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3255,(R (R Z7453 u18 18) u82 82),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z158,Z3579,Z158,Z158⟩,⟨Z983,Z4936,Z983,Z983⟩,⟨(R u92 Z1668 92),(R Z5463 u86 86),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6858,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z320,Z3794,Z320,Z320⟩,⟨Z1168,(R Z5083 u78 78),Z1168,Z1168⟩,⟨Z1889,(R Z5603 u90 90),Z1889,Z1889⟩,⟨(R Z2651 u56 56),Z7140,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z429,(R Z4428 u90 90),Z429,Z429⟩,⟨Z1313,(R (R Z5180 u78 78) u124 124),Z1313,Z1313⟩,⟨Z2056,Z5746,Z2056,Z2056⟩,⟨(R Z2968 u62 62),(R Z7344 u16 16),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u45 Z628 45),Z4774,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1525,Z5306,Z1525,Z1525⟩,⟨(R u107 Z2240 107),(R Z6261 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3335,Z7489,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z185,Z3633,Z185,Z185⟩,⟨(R u92 Z1033 92),(R (R Z4988 u90 90) u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1771,(R Z5502 u86 86),Z1771,Z1771⟩,⟨(R u49 Z2505 49),(R Z6920 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z347,Z3859,Z347,Z347⟩,⟨Z1190,(R Z5110 u78 78),Z1190,Z1190⟩,⟨Z1965,(R (R Z5640 u90 90) u124 124),Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R (R Z7191 u18 18) u82 82),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z484,Z4516,Z484,Z484⟩,⟨(R u92 Z1389 92),(R Z5211 u86 86),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2093,(R (R Z5785 u56 56) u120 120),Z2093,Z2093⟩,⟨(R Z3047 u124 124),(R Z7392 u16 16),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4826 u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1581,(R (R Z5359 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u107 Z2273 107),Z6458,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3394,Z7583,Z3394,Z3394⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32966 ok32966)
