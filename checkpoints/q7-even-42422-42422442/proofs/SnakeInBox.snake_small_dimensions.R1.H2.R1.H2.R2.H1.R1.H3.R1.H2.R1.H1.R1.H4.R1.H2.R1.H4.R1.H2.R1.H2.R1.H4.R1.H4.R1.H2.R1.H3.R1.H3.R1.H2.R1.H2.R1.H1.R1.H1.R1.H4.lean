import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s26817 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342661) (lf 155653) (lf 155653)) (node (lf 32438747504683) (lf 774706000279355420) (lf 32438747504683) (lf 32438747504683)) (node (lf 565315) (lf 9372080998813587701818) (lf 565315) (lf 565315)) (node (lf 138554371817644) (lf 1098982770468175928) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 13490135177) (lf 783715955561054232) (lf 13490135177) (lf 13490135177)) (node (lf 97318524510375) (lf 1144050653250650140) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405532684431) (lf 14161526846) (lf 131405532684431) (lf 131405532684431)) (lf 134705544077493)) (node (node (lf 10134659219) (lf 1135014320695902262) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 761939) (lf 91268994875406) (lf 761939) (lf 761939)) (lf 1153060609606975724)) (node (node (lf 10478164980977407000588) (lf 6420241640352802766872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998013082) (lf 9372080992216517935150) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852564517) (lf 97867675353126) (lf 7852564517) (lf 7852564517)) (lf 3260687))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 810743593928343580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1630279) (lf 9372081002112122585152) (lf 1630279) (lf 1630279)) (node (lf 1144045712696787118) (lf 140750642741316) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 13624500363) (lf 1144021517937393688) (lf 13624500363) (lf 13624500363)) (node (lf 131403384938639) (lf 9150368773764572102686) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 7231754255613330292744) (lf 1728707) (lf 1728707)) (lf 17114783987)) (node (node (lf 117108257235077) (lf 1116999922857476160) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098977826827436180) (lf 138550008840236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 6494019607249497178132) (lf 2056395) (lf 2056395)) (lf 140204578889919)) (node (node (lf 319523) (lf 7822203197156533583896) (lf 319523) (lf 319523)) (node (lf 69823216705591) (lf 9298023803242437673012) (lf 69823216705591) (lf 69823216705591)) (node (lf 6912794663) (lf 97867943788586) (lf 6912794663) (lf 6912794663)) (lf 3178789))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 1135006070465789980) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135754491495030974873608) (lf 9372081032898448162936) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047094321) (lf 9445831948510564352062) (lf 7047094321) (lf 7047094321))) (node (node (lf 9961593105864873598982) (lf 810737553727979550) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12953460911) (lf 9150404802561591132190) (lf 12953460911) (lf 12953460911)) (node (lf 778329) (lf 129751499767816) (lf 778329) (lf 778329)) (lf 9445854497302812360920)) (node (node (lf 12282175639) (lf 17047249022) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161174) (lf 100067235512366) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 140752254075088) (lf 140747421515796) (lf 140752254075088) (lf 140752254075088)) (lf 8658067521)) (node (node (lf 99517413499013) (lf 7600878297068635340824) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691307167) (lf 9371783759039157452854) (lf 106115691307167) (lf 106115691307167)) (node (lf 13282196222757368004680) (lf 104465416306736) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3416479) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994343) (lf 954868679756480540) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 1044951123033391140) (lf 1663051) (lf 1663051)) (lf 66528306159669)) (node (node (lf 14026924173) (lf 954870335063883822) (lf 14026924173) (lf 14026924173)) (node (lf 102816485367955) (lf 9298023791147809767454) (lf 102816485367955) (lf 102816485367955)) (node (lf 1108004269683425430) (lf 6494019602851450667020) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17114816747)) (node (node (lf 118757524684948) (lf 1116976278524887064) (lf 118757524684948) (lf 118757524684948)) (node (lf 11511308765289750364184) (lf 7822320302841473335342) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990887) (lf 9445534696641506197540) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 11208532105) (lf 9150449835259330035736) (lf 11208532105) (lf 11208532105)) (node (lf 9371810785588751483038) (lf 9372080996614564446262) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906726059) (lf 134152364916786) (lf 15906726059) (lf 15906726059)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 864777994168942620) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663171) (lf 113262583201856) (lf 1663171) (lf 1663171)) (node (lf 7449927759) (lf 1153052355081388088) (lf 7449927759) (lf 7449927759))) (node (node (lf 1006739467) (lf 878304192119652376) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155303) (lf 6862963501421172195358) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071971074416623758) (lf 15972810835) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 9150688575524852891828)) (node (node (lf 1220629) (lf 900822190994817082) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530148) (lf 100067101294636) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 680011) (lf 9529917454) (lf 680011) (lf 680011)) (lf 1153060609204256988)) (node (node (lf 105014032031887) (lf 94568200896536) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356244535) (lf 9150404814656219037748) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241477) (lf 114360350015526) (lf 15638241477) (lf 15638241477)) (lf 3227925))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416811) (lf 11677319196) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893165191) (lf 139651399532616) (lf 13893165191) (lf 13893165191)) (node (lf 7449976881) (lf 129757942218856) (lf 7449976881) (lf 7449976881))) (node (node (lf 9887652997285959254020) (lf 107214866432028) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781442908838841073806) (lf 6862999530218191224862) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 64327135043605) (lf 7231862342004387381256) (lf 64327135043605) (lf 64327135043605)) (lf 9372063017957968363702)) (node (node (lf 954846693886673028) (lf 1144021520621748288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930791) (lf 9150539918246993887276) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810525) (lf 801722101290909716) (lf 1810525) (lf 1810525)) (lf 1153061709118554302)) (node (node (lf 1368227) (lf 6715425574329711493144) (lf 1368227) (lf 1368227)) (node (lf 34638307647519) (lf 116560312827956) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257831) (lf 114360618450986) (lf 15638257831) (lf 15638257831)) (lf 3326245))) (node (node (node (lf 13221666949) (lf 3195253) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 12214255644) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 116007603994632) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577380159482921353264) (lf 9445831971600308535400) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 10671480967) (lf 13087522846) (lf 10671480967) (lf 10671480967)) (node (lf 1581233) (lf 7379535385880762466334) (lf 1581233) (lf 1581233)) (node (lf 974871) (lf 7231979435594699227144) (lf 974871) (lf 974871)) (lf 1153058410315186392)) (node (node (lf 12282224791) (lf 1144050655733727352) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558581) (lf 9371765740242601426990) (lf 35737953558581) (lf 35737953558581)) (node (lf 17181638864) (lf 9445777882225291624468) (lf 17181638864) (lf 17181638864)) (lf 17249067257)) (node (node (lf 10846928735012479320070) (lf 9371765728147973521432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 105015911309471) (lf 9150449851752004452406) (lf 105015911309471) (lf 105015911309471)) (node (lf 16712016101) (lf 129754184122416) (lf 16712016101) (lf 16712016101)) (lf 3162419))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 61027123601455) (lf 13422362652) (lf 61027123601455) (lf 61027123601455)) (node (lf 1053955576127045770) (lf 14161330214) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 68727329169461)) (node (node (lf 11879424137) (lf 837768497676632116) (lf 11879424137) (lf 11879424137)) (node (lf 6863008549520194945170) (lf 113260301500446) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5973385241) (lf 8707655913298387664908) (lf 5973385241) (lf 5973385241)) (lf 9372081034555501134010)) (node (node (lf 1269787) (lf 6420178589958019465240) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 113261375242286) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925315) (lf 104464611000356) (lf 1925315) (lf 1925315)) (lf 3227913)) (node (node (lf 15637733513) (lf 9371846792941266337816) (lf 15637733513) (lf 15637733513)) (node (lf 4362592313) (lf 7822284280641524072506) (lf 4362592313) (lf 4362592313)) (node (lf 16846250155) (lf 9445831941913494585394) (lf 16846250155) (lf 16846250155)) (lf 3522875)))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1138823) (lf 1138823)) (node (lf 96218878664843) (lf 954849988058529820) (lf 96218878664843) (lf 96218878664843)) (node (lf 97926681115941660810297348) (lf 139650862661696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438094895) (lf 129755123646526) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9597722763) (lf 10939990040) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904807) (lf 9150359766565317345310) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448521) (lf 1044951124778221630) (lf 14027448521) (lf 14027448521)) (lf 8523817079)) (node (node (lf 46732801155093) (lf 1135014320964337722) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 7600896322462261133356) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 129751902421006) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457138711704186097745982)) (node (node (lf 104464276177038) (lf 9297933715856727310360) (lf 104464276177038) (lf 104464276177038)) (node (lf 35738356211759) (lf 102266661453876) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676901) (lf 140748629475366) (lf 15906676901) (lf 15906676901)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 1135002771930857500) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 136353669906516) (lf 40136939708425) (lf 40136939708425)) (node (lf 8657952817) (lf 134156257230956) (lf 8657952817) (lf 8657952817))) (node (node (lf 11610988683) (lf 1335324) (lf 11610988683) (lf 11610988683)) (node (lf 4362477615) (lf 9150395795362336374814) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726246480931749908) (lf 9445525674049088651272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 113643749955258445950943288)) (node (node (lf 1237015) (lf 1144024269602144328) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 6862999539014284247086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810645) (lf 1098959680723943444) (lf 1810645) (lf 1810645)) (lf 70927023841401)) (node (node (lf 55528894341157) (lf 7600869289869380583448) (lf 55528894341157) (lf 55528894341157)) (node (lf 96114251527134608856825886) (lf 9150512901047276126260) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16577781927) (lf 134151828045866) (lf 16577781927) (lf 16577781927)) (lf 3260711))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 1062946280693907596) (lf 864793387331960860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 128106595131529) (lf 950349691261059092) (lf 128106595131529) (lf 128106595131529)) (lf 111830139851395719213236274)) (node (node (lf 13892968591) (lf 1135014319085289502) (lf 13892968591) (lf 13892968591)) (node (lf 63225610018867) (lf 9150422816960100646942) (lf 63225610018867) (lf 63225610018867)) (node (lf 2023641) (lf 78074720927756) (lf 2023641) (lf 2023641)) (lf 8389615731)) (node (node (lf 1677893641) (lf 774702701744455704) (lf 1677893641) (lf 1677893641)) (node (lf 66524816023607) (lf 7822257252446690033710) (lf 66524816023607) (lf 66524816023607)) (node (lf 942187) (lf 9445831925420820168724) (lf 942187) (lf 942187)) (lf 17249050817)) (node (node (lf 88859811120685952352403462) (lf 7600896311467144855576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551866527) (lf 9150485880549023481910) (lf 140200551866527) (lf 140200551866527)) (node (lf 7449976939) (lf 8707718983484380266544) (lf 7449976939) (lf 7449976939)) (lf 3506485))) (node (node (node (lf 10268778631) (lf 3441023) (lf 10268778631) (lf 10268778631)) (node (lf 61026049810471) (lf 16643981340) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 14161428530) (lf 43435743043599) (lf 43435743043599)) (lf 139104664576213)) (node (node (lf 96766553849992) (lf 1144013272338382900) (lf 96766553849992) (lf 96766553849992)) (node (lf 8929061901273685835922) (lf 139648580960286) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1777877) (lf 107761535320076) (lf 1777877) (lf 1777877)) (lf 14020102025499227619420)) (node (node (lf 3959676955) (lf 7084261376612771282968) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276715) (lf 139649654702126) (lf 105015911276715) (lf 105015911276715)) (node (lf 8929278100447367282850) (lf 129753378816036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178765)) (node (node (lf 15637815433) (lf 138548666662936) (lf 15637815433) (lf 15637815433)) (node (lf 8657575993) (lf 9150485882748046737466) (lf 8657575993) (lf 8657575993)) (node (lf 8389501029) (lf 15570108472) (lf 8389501029) (lf 8389501029)) (lf 3408193)))) (node (node (node (node (lf 1335435) (lf 3539285) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 819749693805658140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 954873085387358340) (lf 9298113881832055013440) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 140203773255855) (lf 114362363281476) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10403045515) (lf 954870333587488792) (lf 10403045515) (lf 10403045515)) (node (lf 131404458746027) (lf 6715398556030482104350) (lf 131404458746027) (lf 131404458746027)) (node (lf 696403) (lf 1153049056546455635) (lf 696403) (lf 696403)) (lf 16712130803)) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517749035156) (lf 109962706092076) (lf 99517749035156) (lf 99517749035156)) (node (lf 1810587) (lf 9445831922122285285390) (lf 1810587) (lf 1810587)) (lf 141304358985919)) (node (node (lf 4362330137) (lf 6862972505321892069400) (lf 4362330137) (lf 4362330137)) (node (lf 69823350956079) (lf 105565196386356) (lf 69823350956079) (lf 69823350956079)) (node (lf 1892455) (lf 96768432144426) (lf 1892455) (lf 1892455)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3342697) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 864790088797028380) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166948361) (lf 139654620758136) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726385) (lf 7674728344649111994430) (lf 7315726385) (lf 7315726385))) (node (node (lf 43433863536647) (lf 116561319460892) (lf 43433863536647) (lf 43433863536647)) (node (lf 106114751783085) (lf 7084369466302363254814) (lf 106114751783085) (lf 106114751783085)) (node (lf 8117540287063797563540) (lf 104462731952136) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905775554793)) (node (node (lf 3691241495) (lf 16644595832) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 9150395804158429397038) (lf 105015642742935) (lf 105015642742935)) (node (lf 1040479) (lf 127553281785876) (lf 1040479) (lf 1040479)) (lf 70927023808577)) (node (node (lf 12148121765) (lf 6863008534118911098904) (lf 12148121765) (lf 12148121765)) (node (lf 140200686117051) (lf 7084387493895012302902) (lf 140200686117051) (lf 140200686117051)) (node (lf 8121032807) (lf 97868346441776) (lf 8121032807) (lf 8121032807)) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3187075) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349415) (lf 1116994970222805020) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560226109437932765320) (lf 950357388916310052) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846315699)) (node (node (lf 113810124955783) (lf 13087637548) (lf 113810124955783) (lf 113810124955783)) (node (lf 92487031319406406334308386) (lf 105563719991326) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728663) (lf 90169349013516) (lf 1728663) (lf 1728663)) (lf 16980599027)) (node (node (lf 84628054252196339615170568) (lf 837753097467166744) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279119897) (lf 9150449847353957941294) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990885) (lf 8707628904894762926116) (lf 1990885) (lf 1990885)) (lf 3195139)) (node (node (lf 12282290311) (lf 9371783742546483036184) (lf 12282290311) (lf 12282290311)) (node (lf 140200551768223) (lf 136351656640566) (lf 140200551768223) (lf 140200551768223)) (node (lf 7181262891) (lf 1153019369732112434) (lf 7181262891) (lf 7181262891)) (lf 3506487))) (node (node (node (lf 1122437) (lf 83567380234264) (lf 1122437) (lf 1122437)) (node (lf 61027123585063) (lf 1135020364117164060) (lf 61027123585063) (lf 61027123585063)) (node (lf 114912858300559) (lf 778296) (lf 114912858300559) (lf 114912858300559)) (lf 136905641205941)) (node (node (lf 114361021595784) (lf 900827140072210486) (lf 114361021595784) (lf 114361021595784)) (node (lf 64325255864371) (lf 9372062969021915398174) (lf 64325255864371) (lf 64325255864371)) (node (lf 2040025) (lf 130851279847436) (lf 2040025) (lf 2040025)) (lf 141304224768237)) (node (node (lf 12550627475) (lf 7822131139562495524888) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 9150539919346505515054) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 9445795905419894161444) (lf 7047258149) (lf 7047258149)) (lf 3326221)) (node (node (lf 127554490237064) (lf 9298113859841822457880) (lf 127554490237064) (lf 127554490237064)) (node (lf 12953567408) (lf 139650460008506) (lf 12953567408) (lf 12953567408)) (node (lf 139104127590573) (lf 17180917816) (lf 139104127590573) (lf 139104127590573)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 90119) (lf 90119)) (node (lf 58827831877675) (lf 810734797835190300) (lf 58827831877675) (lf 58827831877675)) (node (lf 614467) (lf 109964048269376) (lf 614467) (lf 614467)) (node (lf 1135037413930598572) (lf 1153029265336860728) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1646729) (lf 810737553325326360) (lf 1646729) (lf 1646729)) (node (lf 105015240155307) (lf 1144052852273938460) (lf 105015240155307) (lf 105015240155307)) (node (lf 1071971074416656582) (lf 14161576004) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 9298276040563618513108)) (node (node (lf 10403094675) (lf 1144021519950659638) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864357) (lf 7822230229749414133804) (lf 64325255864357) (lf 64325255864357)) (node (lf 761931) (lf 93468018163726) (lf 761931) (lf 761931)) (lf 1153060609606975708)) (node (node (lf 1302559) (lf 6641602569237720039448) (lf 1302559) (lf 1302559)) (node (lf 1126002723126591642) (lf 6863008549512073887796) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778560549) (lf 11140530214) (lf 6778560549) (lf 6778560549)) (lf 3293455))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 819750793317302300) (lf 1417261) (lf 1417261)) (node (lf 5302198343) (lf 116561655005256) (lf 5302198343) (lf 5302198343)) (node (lf 1144045712428351662) (lf 127557308317776) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7453250302387237781643) (lf 107212987154460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458745999) (lf 9297942726354516951070) (lf 131404458745999) (lf 131404458745999)) (node (lf 1990867) (lf 78074452492296) (lf 1990867) (lf 1990867)) (lf 16577880247)) (node (node (lf 117110136316053) (lf 1135012670153392192) (lf 117110136316053) (lf 117110136316053)) (node (lf 134152566636692) (lf 139649520484396) (lf 134152566636692) (lf 134152566636692)) (node (lf 1663131) (lf 93468420816916) (lf 1663131) (lf 1663131)) (lf 140204578824383)) (node (node (lf 352291) (lf 9150368770466037219352) (lf 352291) (lf 352291)) (node (lf 34638576082975) (lf 9371810779537410097204) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040927463) (lf 11408965674) (lf 16040927463) (lf 16040927463)) (lf 3195173))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 1144013269854748700) (lf 130303739125901) (lf 130303739125901)) (node (lf 99135754527527676485877768) (lf 950340894362599432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8657707057) (lf 9003074065242245660740) (lf 8657707057) (lf 8657707057))) (node (node (lf 10671480971) (lf 819744752982736926) (lf 10671480971) (lf 10671480971)) (node (lf 12953460909) (lf 9297978755151535980574) (lf 12953460909) (lf 12953460909)) (node (lf 974937) (lf 130851011411976) (lf 974937) (lf 974937)) (lf 1153058410315284712)) (node (node (lf 10671546515) (lf 1135023667417153620) (lf 10671546515) (lf 10671546515)) (node (lf 1107986125593821334) (lf 7600878309163263246382) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14765719760) (lf 8781505944386189901844) (lf 14765719760) (lf 14765719760)) (lf 8658034753)) (node (node (lf 8412526040113556504708) (lf 7822239225953552613400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117039) (lf 7379562420672666271798) (lf 140200686117039) (lf 140200686117039)) (node (lf 136904835915977) (lf 107763951239216) (lf 136904835915977) (lf 136904835915977)) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 1116998268757737500) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181295691) (lf 1062965521542905892) (lf 7181295691) (lf 7181295691)) (lf 68727597867093)) (node (node (lf 11879440521) (lf 1135002774548742190) (lf 11879440521) (lf 11879440521)) (node (lf 133603213615283) (lf 9371810767442782191646) (lf 133603213615283) (lf 133603213615283)) (node (lf 1777753) (lf 93467883945996) (lf 1777753) (lf 1777753)) (lf 17114816699)) (node (node (lf 972861642219094152) (lf 1134990677302804504) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511308769138242387992) (lf 9150485876150976970798) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1892547) (lf 11006312484) (lf 1892547) (lf 1892547)) (lf 3514795)) (node (node (lf 15637733541) (lf 9298023787849274884120) (lf 15637733541) (lf 15637733541)) (node (lf 9371810785588483047582) (lf 7379562422871689527354) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16846282987) (lf 140749434781746) (lf 16846282987) (lf 16846282987)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 900806791724777500) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1613893) (lf 116561118134336) (lf 1613893) (lf 1613893)) (node (lf 8523735119) (lf 1153055653616320568) (lf 8523735119) (lf 8523735119))) (node (node (lf 2885787659) (lf 878307490654584856) (lf 2885787659) (lf 2885787659)) (node (lf 97318524477583) (lf 7379472335485979164702) (lf 97318524477583) (lf 97318524477583)) (node (lf 1071970524325265550) (lf 15973638254) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9298262528114529304756)) (node (node (lf 46731190509587) (lf 13087752250) (lf 46731190509587) (lf 46731190509587)) (node (lf 11363716797751741530132) (lf 9150404810258172526636) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1007699) (lf 107761669537806) (lf 1007699) (lf 1007699)) (lf 2089087)) (node (node (lf 87421510402190) (lf 7600833261072361553944) (lf 87421510402190) (lf 87421510402190)) (node (lf 35738356244527) (lf 9297978767246163886132) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638241445) (lf 127554489745446) (lf 15638241445) (lf 15638241445)) (lf 3424537))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 24741897609229) (lf 927837185984806940) (lf 24741897609229) (lf 24741897609229)) (node (lf 8486430125394151096454) (lf 9372081006510169096264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657952873) (lf 130857453863016) (lf 8657952873) (lf 8657952873))) (node (node (lf 1206980094170578948) (lf 107215269134364) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8781505959783715651726) (lf 7084360459103108497438) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 102762974726248130400632900) (lf 91268592222216) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2039929)) (node (node (lf 954862087250813074) (lf 13423370312) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638307680295) (lf 9372062976718496792620) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389369941) (lf 97866467393556) (lf 8389369941) (lf 8389369941)) (lf 1153061708850118846)) (node (node (lf 1400995) (lf 6862999526919656341528) (lf 1400995) (lf 1400995)) (node (lf 69823216672815) (lf 136351522422836) (lf 69823216672815) (lf 69823216672815)) (node (lf 16577847527) (lf 127554758180906) (lf 16577847527) (lf 16577847527)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 3252619) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 1116992771199516700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 128106595147913) (lf 14161084424) (lf 128106595147913) (lf 128106595147913)) (node (lf 13577380159482652917808) (lf 9445831973799331790956) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 11745222791) (lf 954870333990141982) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 102265185058846) (lf 1466419) (lf 1466419)) (node (lf 103367511432038938879508502) (lf 7674701293364533772296) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1153058410180968664)) (node (node (lf 6715326495144419672198) (lf 1144052854756982908) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772813337) (lf 7084387489496965791790) (lf 31339772813337) (lf 31339772813337)) (node (lf 843877) (lf 9003074038853966594068) (lf 843877) (lf 843877)) (lf 141304358969537)) (node (node (lf 10847144912193109418018) (lf 7084387477402337886232) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 140200551866551) (lf 9298023804341949300790) (lf 140200551866551) (lf 140200551866551)) (node (lf 16712016073) (lf 130853695766576) (lf 16712016073) (lf 16712016073)) (lf 3195187))) (node (node (node (lf 1188963496369373188) (lf 3359103) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060943) (lf 1117002666804314140) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 1071972720931880998) (lf 1695823) (lf 1695823)) (lf 112434528969722038816768052)) (node (node (lf 14026907785) (lf 864790095440904244) (lf 14026907785) (lf 14026907785)) (node (lf 8929061901273753084066) (lf 116558836432926) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901705) (lf 97865930522636) (lf 8120901705) (lf 8120901705)) (lf 2072701)) (node (node (lf 2080612379) (lf 6641539518842936737816) (lf 2080612379) (lf 2080612379)) (node (lf 11585104751532957843482) (lf 116559910174766) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925283) (lf 107763145932836) (lf 1925283) (lf 1925283)) (lf 3260681)) (node (node (lf 11879620745) (lf 113259898847256) (lf 11879620745) (lf 11879620745)) (node (lf 4362592305) (lf 9150449853951027707962) (lf 4362592305) (lf 4362592305)) (node (lf 15772246187) (lf 12751192120) (lf 15772246187) (lf 15772246187)) (lf 3162431)))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 1116979577059786780) (lf 129204361732267) (lf 129204361732267)) (node (lf 11953940565910645915652) (lf 9298086860234290741312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203773485263) (lf 130854635290686) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10403029131) (lf 10201096216) (lf 10403029131) (lf 10403029131)) (node (lf 96218744414351) (lf 9297933719155262193694) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448521) (lf 1071972722542493758) (lf 14027448521) (lf 14027448521)) (lf 8121147447)) (node (node (lf 46731190509573) (lf 1144016570873266234) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573477) (lf 9150422824656682041388) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 130851414065166) (lf 1810643) (lf 1810643)) (lf 115457138711701987074490430)) (node (node (lf 855771350710796430) (lf 9371720692151699734552) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356211743) (lf 9297996781644673400884) (lf 35738356211743) (lf 35738356211743)) (node (lf 16443547845) (lf 8781505954281794551846) (lf 16443547845) (lf 16443547845)) (lf 3440925))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 1144009971319816220) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874311) (lf 138552693194836) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449747505) (lf 140753327095916) (lf 7449747505) (lf 7449747505))) (node (node (lf 11610988677) (lf 548892) (lf 11610988677) (lf 11610988677)) (node (lf 4362477613) (lf 9297969747952281223198) (lf 4362477613) (lf 4362477613)) (node (lf 121510330671253) (lf 97865662087176) (lf 121510330671253) (lf 121510330671253)) (lf 113643749955258445950812216)) (node (node (lf 2080579607) (lf 13826023502) (lf 2080579607) (lf 2080579607)) (node (lf 93696104703966975552176150) (lf 7084360467899201519662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2072797) (lf 1153002877057695764) (lf 2072797) (lf 2072797)) (lf 8658083965)) (node (node (lf 10773132750418740527108) (lf 9150395792063801491480) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691405495) (lf 9298276004821570879540) (lf 106115691405495) (lf 106115691405495)) (node (lf 15503777959) (lf 140748897910826) (lf 15503777959) (lf 15503777959)) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 1062944631225090188) (lf 12482723868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128107668971721) (lf 950350790772703252) (lf 128107668971721) (lf 128107668971721)) (lf 16577896691)) (node (node (lf 96217938911371) (lf 1144001175226703902) (lf 96217938911371) (lf 96217938911371)) (node (lf 32439284424723) (lf 9297996769550045495326) (lf 32439284424723) (lf 32439284424723)) (node (lf 1777815) (lf 81373255860236) (lf 1777815) (lf 1777815)) (lf 8389615675)) (node (node (lf 3825410069) (lf 783709901133414424) (lf 3825410069) (lf 3825410069)) (node (lf 66524279136281) (lf 9150422825756193669166) (lf 66524279136281) (lf 66524279136281)) (node (lf 106994141370981130044981282) (lf 91270471270436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018049)) (node (node (lf 12282355879) (lf 7822257240352062128152) (lf 12282355879) (lf 12282355879)) (node (lf 105015642808479) (lf 9298059833138968330294) (lf 105015642808479) (lf 105015642808479)) (node (lf 7315742763) (lf 9445615768031868780592) (lf 7315742763) (lf 7315742763)) (lf 3359031))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 61027123585067) (lf 16912449564) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465414) (lf 1071972721737187378) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 134706483601589)) (node (node (lf 114358739894408) (lf 878304194132918326) (lf 114358739894408) (lf 114358739894408)) (node (lf 1482805) (lf 9150539910550412492830) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 114358605185036) (lf 16711885013) (lf 16711885013)) (lf 14020102025499227553884)) (node (node (lf 10671579283) (lf 7379409281792660979736) (lf 10671579283) (lf 10671579283)) (node (lf 105015911211163) (lf 9150512897748741242926) (lf 105015911211163) (lf 105015911211163)) (node (lf 7315726437) (lf 130852890460196) (lf 7315726437) (lf 7315726437)) (lf 3195149)) (node (node (lf 96768164659336) (lf 139648178307096) (lf 96768164659336) (lf 96768164659336)) (node (lf 8657575985) (lf 116560715481146) (lf 8657575985) (lf 8657575985)) (node (lf 7315693613) (lf 15838576696) (lf 7315693613) (lf 7315693613)) (lf 3440961)))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810658) (lf 11543085084) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1026930679425286276) (lf 9371900858127027437632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1144045712696983758) (lf 127556503011396) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 11476787339) (lf 1116999920173121560) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 6862972508620426952734) (lf 131403384971407) (lf 131403384971407)) (node (lf 942163) (lf 1071986467847127148) (lf 942163) (lf 942163)) (lf 17114800375)) (node (node (lf 117108257235091) (lf 927847087293972544) (lf 117108257235091) (lf 117108257235091)) (node (lf 134152566751396) (lf 113261241024556) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728715) (lf 90169885884436) (lf 1728715) (lf 1728715)) (lf 141304358953199)) (node (node (lf 4362313753) (lf 7084333434206809341976) (lf 4362313753) (lf 4362313753)) (node (lf 69823350956063) (lf 7600923348458071916596) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449944167) (lf 8560081977201117233194) (lf 7449944167) (lf 7449944167)) (lf 3473695))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 12080021532) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 139654889193596) (lf 57729259970569) (lf 57729259970569)) (node (lf 8657936433) (lf 8560172060188781084734) (lf 8657936433) (lf 8657936433))) (node (node (lf 43433863667727) (lf 136352529055772) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702701) (lf 7379517371482252951582) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406036) (lf 107761266884616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303956300009)) (node (node (lf 10268893331) (lf 16912769148) (lf 10268893331) (lf 10268893331)) (node (lf 135802505322663) (lf 9297969756748374245422) (lf 135802505322663) (lf 135802505322663)) (node (lf 778271) (lf 129752305074196) (lf 778271) (lf 778271)) (lf 8658083905)) (node (node (lf 11611185285) (lf 7084369463003828371480) (lf 11611185285) (lf 11611185285)) (node (lf 106115691372719) (lf 102266795671606) (lf 106115691372719) (lf 106115691372719)) (node (lf 7047274569) (lf 11811618864) (lf 7047274569) (lf 7047274569)) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3219847) (lf 13355786375) (lf 13355786375)) (node (lf 34637904994347) (lf 1135009369000722460) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262138234951729288) (lf 11006533668) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9224480056519836713138)) (node (node (lf 113811198828687) (lf 810743601377476654) (lf 113811198828687) (lf 113811198828687)) (node (lf 92487031301390908245950482) (lf 7600923336363444011038) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2023623) (lf 7231862344203410636812) (lf 2023623) (lf 2023623)) (lf 16980599019)) (node (node (lf 84122774184073) (lf 864774695634042904) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023577) (lf 9298023799943902789678) (lf 66524816023577) (lf 66524816023577)) (node (lf 1876163) (lf 96768029491236) (lf 1876163) (lf 1876163)) (lf 3227907)) (node (node (lf 15503646887) (lf 105563317338136) (lf 15503646887) (lf 15503646887)) (node (lf 7084410014100092207262) (lf 138550679928886) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 16040960235) (lf 104465550524466) (lf 16040960235) (lf 16040960235)) (lf 3522871))) (node (node (node (lf 10268778629) (lf 107212584484888) (lf 10268778629) (lf 10268778629)) (node (lf 61026049777679) (lf 1144027563506122780) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 104459175182392) (lf 131405666967751) (lf 131405666967751)) (lf 136905641074869)) (node (node (lf 1204243) (lf 13087719478) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 9372080983420424912926) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777817) (lf 134149814779916) (lf 1777817) (lf 1777817)) (lf 141304224719085)) (node (node (lf 12550627467) (lf 9150296712871999160344) (lf 12550627467) (lf 12550627467)) (node (lf 855786745484361882) (lf 9371900848231422787630) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315693637) (lf 9445831934216913190948) (lf 7315693637) (lf 7315693637)) (lf 3162383)) (node (node (lf 127555161342088) (lf 9298275989428408090648) (lf 127555161342088) (lf 127555161342088)) (node (lf 17181450430) (lf 9150539925943575281722) (lf 17181450430) (lf 17181450430)) (node (lf 138554371817700) (lf 882809985133166648) (lf 138554371817700) (lf 138554371817700)) (lf 3195205))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 819741997224149020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1614019) (lf 9150485886046581620800) (lf 1614019) (lf 1614019)) (node (lf 138554371768492) (lf 1153049056546455608) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 13490135177) (lf 819744752580083736) (lf 13490135177) (lf 13490135177)) (node (lf 97318524510351) (lf 6641602572536254922782) (lf 97318524510351) (lf 97318524510351)) (node (lf 936862535504150670) (lf 15570985064) (lf 936862535504150670) (lf 936862535504150670)) (lf 9298276040563618513076)) (node (node (lf 12013707411) (lf 864793393975787578) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 9150395803058917769260) (lf 64325255864341) (lf 64325255864341)) (node (lf 1007709) (lf 96766553096206) (lf 1007709) (lf 1007709)) (lf 1153060609606910172)) (node (node (lf 4228112399) (lf 6715389545532692463640) (lf 4228112399) (lf 4228112399)) (node (lf 9224227823600260169882) (lf 100067638165556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906709733) (lf 104464745218086) (lf 15906709733) (lf 15906709733)) (lf 3391763))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 837765192095219740) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893181639) (lf 136352864600136) (lf 13893181639) (lf 13893181639)) (node (lf 7449976937) (lf 129756331606096) (lf 7449976937) (lf 7449976937))) (node (node (lf 1155085) (lf 100066497314844) (lf 1155085) (lf 1155085)) (node (lf 7010555477762724118670) (lf 9371729702649489375262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728659) (lf 81372987424776) (lf 1728659) (lf 1728659)) (lf 17114783975)) (node (node (lf 117110136283269) (lf 1135014321366990912) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 9150512896649229615148) (lf 1499191) (lf 1499191)) (node (lf 2056347) (lf 96766955749396) (lf 2056347) (lf 2056347)) (lf 1153061709118619886)) (node (node (lf 417827) (lf 9297942723055982067736) (lf 417827) (lf 417827)) (node (lf 69823216705583) (lf 109963242962996) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577798375) (lf 104465013653546) (lf 16577798375) (lf 16577798375)) (lf 3227941))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 837769590141796380) (lf 97318390243469) (lf 97318390243469)) (node (lf 99135754527527676485861384) (lf 950350789967396872) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13577380159482921549904) (lf 8781695128555888640080) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 11745222795) (lf 878301993499017246) (lf 11745222795) (lf 11745222795)) (node (lf 1450157) (lf 9371765731446508404766) (lf 1450157) (lf 1450157)) (node (lf 729111) (lf 134149546344456) (lf 729111) (lf 729111)) (lf 1153058410315284696)) (node (node (lf 12282159251) (lf 1144030866671910996) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220062870) (lf 9150404811357684154414) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 17181671640) (lf 9002866873271107174420) (lf 17181671640) (lf 17181671640)) (lf 17249067261)) (node (node (lf 1368103) (lf 9150404799263056248856) (lf 1368103) (lf 1368103)) (node (lf 140200686117023) (lf 105565330604086) (lf 140200686117023) (lf 140200686117023)) (node (lf 16712016103) (lf 114361021104176) (lf 16712016103) (lf 16712016103)) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3473789) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 1135012667535654940) (lf 61026184060967) (lf 61026184060967)) (node (lf 5302214667) (lf 1071972720797663268) (lf 5302214667) (lf 5302214667)) (lf 68727597867061)) (node (node (lf 14026924169) (lf 1135014320159031342) (lf 14026924169) (lf 14026924169)) (node (lf 102816619585683) (lf 109961766567966) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973385289) (lf 8707628891700623392780) (lf 5973385289) (lf 5973385289)) (lf 16846315707)) (node (node (lf 118757524684936) (lf 1143997876691763224) (lf 118757524684936) (lf 118757524684936)) (node (lf 1531963) (lf 9298059828740921819182) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 1071946878650089508) (lf 1892515) (lf 1892515)) (lf 3178761)) (node (node (lf 11879637129) (lf 9371810764144247308312) (lf 11879637129) (lf 11879637129)) (node (lf 9371806279240076607646) (lf 105565599039546) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16040943819) (lf 8781505960878864318514) (lf 16040943819) (lf 16040943819)) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 10603446300) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 55531042054213) (lf 136352327729216) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523735087) (lf 107764890763326) (lf 8523735087) (lf 8523735087))) (node (node (lf 2885804043) (lf 900827138058944536) (lf 2885804043) (lf 2885804043)) (node (lf 131404458762415) (lf 94568603549726) (lf 131404458762415) (lf 131404458762415)) (node (lf 1712209) (lf 16376291444) (lf 1712209) (lf 1712209)) (lf 9298276040562678857908)) (node (node (lf 29139004497941) (lf 954870335869190202) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363716796102272647188) (lf 9371765739143089799212) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1007691) (lf 114358739402766) (lf 1007691) (lf 1007691)) (lf 115457138711704186634747998)) (node (node (lf 104464276209814) (lf 7822194189957278826520) (lf 104464276209814) (lf 104464276209814)) (node (lf 35738356244511) (lf 9371765743541136310324) (lf 35738356244511) (lf 35738356244511)) (node (lf 16443613413) (lf 129753513033766) (lf 16443613413) (lf 16443613413)) (lf 3473689))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 954858784151683100) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 116562057658446) (lf 1646665) (lf 1646665)) (node (lf 7449944145) (lf 140753058660456) (lf 7449944145) (lf 7449944145))) (node (node (lf 1206988890263601156) (lf 109964249595932) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1450033) (lf 98966650126366) (lf 1450033) (lf 1450033)) (node (lf 102762089264516544363790356) (lf 93467615510536) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306077753)) (node (node (lf 954862087049461892) (lf 954873085252239432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 9372080991117006307372) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820701) (lf 9002812830075578630164) (lf 6241820701) (lf 6241820701)) (lf 1148555360443678910)) (node (node (lf 1466531) (lf 7084360455804573614104) (lf 1466531) (lf 1466531)) (node (lf 69823216672799) (lf 138550545711156) (lf 69823216672799) (lf 69823216672799)) (node (lf 16040911047) (lf 129753781469226) (lf 16040911047) (lf 16040911047)) (lf 3211559))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 1062946280693907620) (lf 1135007169977434140) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035269) (lf 14161117196) (lf 128107132035269) (lf 128107132035269)) (lf 13577380158383141290032)) (node (node (lf 11745353871) (lf 1116999920575774750) (lf 11745353871) (lf 11745353871)) (node (lf 32439284441139) (lf 7600896314765679738910) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777875) (lf 8560145008904202862600) (lf 1777875) (lf 1777875)) (lf 2056315)) (node (node (lf 1253401) (lf 1144052856904466556) (lf 1253401) (lf 1253401)) (node (lf 66524279136309) (lf 7379535394676855488558) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 9445795896623801139220) (lf 876647) (lf 876647)) (lf 17249067201)) (node (node (lf 10847144907794593103878) (lf 7379535382582227583000) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 105015911243935) (lf 9371810780636921724982) (lf 105015911243935) (lf 105015911243935)) (node (lf 1117020816129425608) (lf 134152230699056) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391797))) (node (node (node (lf 9740205143286557491204) (lf 3383707) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 34637770743847) (lf 13825064988) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523139599) (lf 14161362986) (lf 44535523139599) (lf 44535523139599)) (lf 139104933028083)) (node (node (lf 14027202701) (lf 1116991674574110772) (lf 14027202701) (lf 14027202701)) (node (lf 8929043885775664726162) (lf 136350046027806) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973286937) (lf 9395699724) (lf 5973286937) (lf 5973286937)) (lf 114852675792889672658419804)) (node (node (lf 1946378259) (lf 6715326495137909162008) (lf 1946378259) (lf 1946378259)) (node (lf 11585104749883086422042) (lf 136351119769646) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1990851) (lf 114360215797796) (lf 1990851) (lf 1990851)) (lf 3293449)) (node (node (lf 15637815461) (lf 116558433779736) (lf 15637815461) (lf 15637815461)) (node (lf 8657575999) (lf 9298023806540972556346) (lf 8657575999) (lf 8657575999)) (node (lf 1941613) (lf 13153894456) (lf 1941613) (lf 1941613)) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 102815948431499) (lf 1134993975837704220) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377215173) (lf 9371873836529263165504) (lf 125908377215173) (lf 125908377215173)) (node (lf 140203773485231) (lf 134153170223166) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11476770955) (lf 13087473688) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971431) (lf 9371720695450234617886) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712335) (lf 1071984262045827155) (lf 1712335) (lf 1712335)) (lf 7986896951)) (node (node (lf 46732801187861) (lf 1144021520219095098) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 9371783753541599313964) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810635) (lf 134149948997646) (lf 1810635) (lf 1810635)) (lf 141304358985975)) (node (node (lf 2080612377) (lf 6641611576436974796824) (lf 2080612377) (lf 2080612377)) (node (lf 69823350956087) (lf 9371783757939645825076) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547813) (lf 9445804913718660546598) (lf 16443547813) (lf 16443547813)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 819754091852234780) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729796874309) (lf 139652204838996) (lf 57729796874309) (lf 57729796874309)) (node (lf 8657936489) (lf 140753461313646) (lf 8657936489) (lf 8657936489))) (node (node (lf 94567463469188) (lf 1597468) (lf 94567463469188) (lf 94567463469188)) (node (lf 1369129474381430828) (lf 9371756724247253647390) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134704470204565) (lf 9127264264) (lf 134704470204565) (lf 134704470204565)) (lf 113643749955258445145505848)) (node (node (lf 3691192343) (lf 14228414548) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 7379508373079091216430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353237) (lf 104463537258516) (lf 16980353237) (lf 16980353237)) (lf 70927023841345)) (node (node (lf 10773348923200854310916) (lf 9297969744653746339864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691405487) (lf 9372062981116543303732) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870068535266164902) (lf 8781505956480817807402) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247))) (node (node (node (lf 9597689991) (lf 3506553) (lf 9597689991) (lf 9597689991)) (node (lf 1062946280693858444) (lf 927843783054671900) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8560262142083443769540) (lf 950357387842568212) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16846332147)) (node (node (lf 113810124955787) (lf 1144001175226966046) (lf 113810124955787) (lf 113810124955787)) (node (lf 63225878470707) (lf 9371783745845017919518) (lf 63225878470707) (lf 63225878470707)) (node (lf 1728711) (lf 6272631652368769122316) (lf 1728711) (lf 1728711)) (lf 8523833403)) (node (node (lf 31337759285257) (lf 810731499300290584) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953542169) (lf 105564793733166) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 6494019616045590200356) (lf 1892581) (lf 1892581)) (lf 1157564759124410560)) (node (node (lf 11745419399) (lf 9150422813661565763608) (lf 11745419399) (lf 11745419399)) (node (lf 140200551833775) (lf 9371846809433940754486) (lf 140200551833775) (lf 140200551833775)) (node (lf 7449960491) (lf 9445804919216218685488) (lf 7449960491) (lf 7449960491)) (lf 3408183))) (node (node (node (lf 10268778631) (lf 3506559) (lf 10268778631) (lf 10268778631)) (node (lf 61026049810447) (lf 17046683676) (lf 61026049810447) (lf 61026049810447)) (node (lf 100949364644900102929465358) (lf 679992) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104933028053)) (node (node (lf 114361021612172) (lf 864791194952532022) (lf 114361021612172) (lf 114361021612172)) (node (lf 31339638579237) (lf 9298113863140357341214) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564368537) (lf 127552744914956) (lf 14564368537) (lf 14564368537)) (lf 14020088513050675347548)) (node (node (lf 10671579275) (lf 86871619387416) (lf 10671579275) (lf 10671579275)) (node (lf 138001528610987) (lf 9298086850338686091310) (lf 138001528610987) (lf 138001528610987)) (node (lf 7852597349) (lf 134151425392676) (lf 7852597349) (lf 7852597349)) (lf 3244301)) (node (node (lf 127555161342116) (lf 9298086838244058185752) (lf 127555161342116) (lf 127555161342116)) (node (lf 11806492703664705568816) (lf 136351925076026) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8389500973) (lf 15972810808) (lf 8389500973) (lf 8389500973)) (lf 3473729)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1116987273641295900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 9298276011418640646208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144045712696983726) (lf 129755526299716) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624270987) (lf 1135014318682636312) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 7084333437505344225310) (lf 105015105872015) (lf 105015105872015)) (node (lf 679955) (lf 1153052355081388115) (lf 679955) (lf 679955)) (lf 16712130791)) (node (node (lf 117110136283283) (lf 954870336271843392) (lf 117110136283283) (lf 117110136283283)) (node (lf 134152566751380) (lf 116559775957036) (lf 134152566751380) (lf 134152566751380)) (node (lf 2056403) (lf 9445471637450629873684) (lf 2056403) (lf 2056403)) (lf 141304358953151)) (node (node (lf 158333969612824) (lf 95667712540696) (lf 158333969612824) (lf 158333969612824)) (node (lf 34638576148527) (lf 7822284277342989189172) (lf 34638576148527) (lf 34638576148527)) (node (lf 7047274535) (lf 8707655929791062081578) (lf 7047274535) (lf 7047274535)) (lf 3490079))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 954862082686615580) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874249) (lf 9298276019115222040654) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315529777) (lf 8560226103384309628990) (lf 7315529777) (lf 7315529777))) (node (node (lf 9961448981879698046982) (lf 138551552344092) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953460911) (lf 100066161770526) (lf 12953460911) (lf 12953460911)) (node (lf 9002984002601856041108) (lf 114358336749576) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 141303956283625)) (node (node (lf 10671562903) (lf 16913031292) (lf 10671562903) (lf 10671562903)) (node (lf 855784546461073558) (lf 6863008546213539004462) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 17248788689) (lf 130851816718356) (lf 17248788689) (lf 17248788689)) (lf 8658067577)) (node (node (lf 12148056197) (lf 7379517368183718068248) (lf 12148056197) (lf 12148056197)) (node (lf 106115691372703) (lf 9150422830154240180278) (lf 106115691372703) (lf 106115691372703)) (node (lf 8121032805) (lf 1062946276330897456) (lf 8121032805) (lf 8121032805)) (lf 3309867))) (node (node (node (lf 10134610055) (lf 3375485) (lf 10134610055) (lf 10134610055)) (node (lf 26941189349391) (lf 1144016568389681180) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443769480) (lf 14161313828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2007157)) (node (node (lf 9597722761) (lf 837765199141748782) (lf 9597722761) (lf 9597722761)) (node (lf 102816619602099) (lf 7822284265248361283614) (lf 102816619602099) (lf 102816619602099)) (node (lf 1630359) (lf 8707601870102859120652) (lf 1630359) (lf 1630359)) (lf 16980598971)) (node (node (lf 84122707067016) (lf 10200776728) (lf 84122707067016) (lf 84122707067016)) (node (lf 11511056563710617616408) (lf 9371810776238875213870) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1876131) (lf 8707655926492527198244) (lf 1876131) (lf 1876131)) (lf 3252619)) (node (node (lf 8486322024707295297670) (lf 7600923333064909127704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588751548590) (lf 139650191573046) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16846266603) (lf 129754318340146) (lf 16846266603) (lf 16846266603)) (lf 3178809))) (node (node (node (lf 13490004101) (lf 734173610880778264) (lf 13490004101) (lf 13490004101)) (node (lf 91277957943850287122169870) (lf 1117009263874179100) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967695) (lf 129756532932664) (lf 131405666967695) (lf 131405666967695)) (lf 139104664461525)) (node (node (lf 3422724115) (lf 954863187500105782) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412517) (lf 95669054717996) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564270233) (lf 140746884644876) (lf 14564270233) (lf 14564270233)) (lf 141304224653533)) (node (node (lf 837756402512576650) (lf 9297870665461944008728) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126004372998078634) (lf 9298276001523035996206) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315693605) (lf 93469628776486) (lf 7315693605) (lf 7315693605)) (lf 3211535)) (node (node (lf 127555161325704) (lf 9372062965723380514840) (lf 127555161325704) (lf 127555161325704)) (node (lf 140750441922736) (lf 9298276008120105762874) (lf 140750441922736) (lf 140750441922736)) (node (lf 1135037413930598572) (lf 1062953972912341048) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3227973))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622626) (lf 837756396002066460) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1630403) (lf 9371846814931498893376) (lf 1630403) (lf 1630403)) (node (lf 1957999) (lf 1153051255569743928) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 878301993096364056) (lf 1138699) (lf 1138699)) (node (lf 131403519221931) (lf 6715389548831227346974) (lf 131403519221931) (lf 131403519221931)) (node (lf 1071971074416656526) (lf 15839420524) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 9298276040563618382004)) (node (node (lf 7748434236364146507923) (lf 878307492936286266) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 6863008545114027376684) (lf 64324987297813) (lf 64324987297813)) (node (lf 761883) (lf 97866064740366) (lf 761883) (lf 761883)) (lf 1139548161054703836)) (node (node (lf 86441664369572064459407374) (lf 6862963498122637312024) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 7600878312461798129716) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 107763280150566) (lf 16443580645) (lf 16443580645)) (lf 3178773))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 900815587817930780) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503843527) (lf 138551887888456) (lf 15503843527) (lf 15503843527)) (node (lf 7449976913) (lf 130855843250256) (lf 7449976913) (lf 7449976913))) (node (node (lf 24740957888517) (lf 107214597963804) (lf 24740957888517) (lf 24740957888517)) (node (lf 8781505959783715651750) (lf 6715425577628246376478) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 90169080578056) (lf 1744981) (lf 1744981)) (lf 17114783927)) (node (node (lf 810731505810817156) (lf 1144019869408149568) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772796967) (lf 9371873825534146887724) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867216195738) (lf 9002803822876323872788) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 1153061709118619838)) (node (node (lf 1351843) (lf 9371729699350954491928) (lf 1351843) (lf 1351843)) (node (lf 69823216705567) (lf 9150485879449511854132) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638257863) (lf 107763548586026) (lf 15638257863) (lf 15638257863)) (lf 3309861))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 864791188308672540) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035271) (lf 950357387037261832) (lf 128107132035271) (lf 128107132035271)) (node (lf 13577380159482921549872) (lf 9445804950002544263272) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 13892706443) (lf 10603749406) (lf 13892706443) (lf 13892706443)) (node (lf 12953460909) (lf 7084387480700872769566) (lf 12953460909) (lf 12953460909)) (node (lf 974919) (lf 140746616209416) (lf 974919) (lf 974919)) (lf 1121531563521933528)) (node (node (lf 10671546503) (lf 1135043458626453624) (lf 10671546503) (lf 10671546503)) (node (lf 9076653868811560468630) (lf 9297978763947629002798) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17181671632) (lf 9003056024455457079316) (lf 17181671632) (lf 17181671632)) (lf 141304359002305)) (node (node (lf 56628540203047) (lf 9297978751853001097240) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309487) (lf 7600923349557583544374) (lf 105015911309487) (lf 105015911309487)) (node (lf 15638257865) (lf 127555160834096) (lf 15638257865) (lf 15638257865)) (lf 3244337))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637904994319) (lf 1144019866924613660) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893197963) (lf 116009617260582) (lf 13893197963) (lf 13893197963)) (lf 66528305913909)) (node (node (lf 14027202703) (lf 1144009973803499566) (lf 14027202703) (lf 14027202703)) (node (lf 133603213631667) (lf 9298059819944828796958) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901717) (lf 96766418878476) (lf 8120901717) (lf 8120901717)) (lf 16846250171)) (node (node (lf 118757524668552) (lf 6346391613663047041048) (lf 118757524668552) (lf 118757524668552)) (node (lf 34638576115755) (lf 9371846805035894243374) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990891) (lf 1153011673150717988) (lf 1990891) (lf 1990891)) (lf 3211529)) (node (node (lf 15637815463) (lf 109961363914776) (lf 15637815463) (lf 15637815463)) (node (lf 1581121) (lf 7600923351756606799930) (lf 1581121) (lf 1581121)) (node (lf 16040943787) (lf 9445795913116475555890) (lf 16040943787) (lf 16040943787)) (lf 3506491)))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 927828389891653660) (lf 102816082665643) (lf 102816082665643)) (node (lf 11953940559313576148996) (lf 138551351017536) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449731119) (lf 127556100358206) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033517067) (lf 10200834072) (lf 5033517067) (lf 5033517067)) (node (lf 131403519221903) (lf 7822194193255813709854) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465225) (lf 17181597824) (lf 5436465225) (lf 5436465225)) (lf 2023543)) (node (node (lf 46731190542357) (lf 1116994970222805027) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716797751741415444) (lf 102266124582956) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1007643) (lf 127552879132686) (lf 1007643) (lf 1007643)) (lf 115457138711704186634616894)) (node (node (lf 104464276209806) (lf 9150359763266782461976) (lf 104464276209806) (lf 104464276209806)) (node (lf 69823350956091) (lf 7084387492795500675124) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676933) (lf 130853024677926) (lf 15906676933) (lf 15906676933)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 1116988373152940060) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259987013) (lf 138552290541646) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944113) (lf 130857722298476) (lf 7449944113) (lf 7449944113))) (node (node (lf 9887652997285959254020) (lf 286748) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 3288719405) (lf 7822230222052832739358) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632852) (lf 96766150443016) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 113643749955258445950943320)) (node (node (lf 954862087250813060) (lf 1135017070347386952) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 93696104730989123407855654) (lf 6715425586424339398702) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 9932570644) (lf 8389369885) (lf 8389369885)) (lf 2105473)) (node (node (lf 1351717) (lf 98966247473176) (lf 1351717) (lf 1351717)) (node (lf 69823216607263) (lf 139650057355316) (lf 69823216607263) (lf 69823216607263)) (node (lf 16040911015) (lf 130853293113386) (lf 16040911015) (lf 16040911015)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 1144014369366392860) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455598217) (lf 14161133582) (lf 114912455598217) (lf 114912455598217)) (lf 7852679219)) (node (node (lf 13892837519) (lf 1134996726899245086) (lf 13892837519) (lf 13892837519)) (node (lf 30240126951443) (lf 7822257243650597011486) (lf 30240126951443) (lf 30240126951443)) (node (lf 1777863) (lf 9445804897225986129928) (lf 1777863) (lf 1777863)) (lf 8523849851)) (node (node (lf 1677910025) (lf 711652306021744664) (lf 1677910025) (lf 1677910025)) (node (lf 35737953558553) (lf 102266258800686) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 9445804903823055896596) (lf 942183) (lf 942183)) (lf 17249050873)) (node (node (lf 10847144912192639614982) (lf 102264782405656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200551866543) (lf 109963377180726) (lf 140200551866543) (lf 140200551866543)) (node (lf 1925227) (lf 140749300564016) (lf 1925227) (lf 1925227)) (lf 3424565))) (node (node (node (lf 1188989884648439812) (lf 3408255) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 25841409253391) (lf 14227767324) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 14161412144) (lf 61028331806735) (lf 61028331806735)) (lf 136905641320629)) (node (node (lf 14027202697) (lf 1135006073083625524) (lf 14027202697) (lf 14027202697)) (node (lf 8929061900174174208146) (lf 138549069316126) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120901657) (lf 104463000387596) (lf 8120901657) (lf 8120901657)) (lf 14020102025499227619436)) (node (node (lf 3959660571) (lf 6862900447727854010392) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124557991190806554) (lf 138550143057966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990819) (lf 127554355527716) (lf 1990819) (lf 1990819)) (lf 3326217)) (node (node (lf 15637717129) (lf 136349643374616) (lf 15637717129) (lf 15637717129)) (node (lf 4362543153) (lf 9371810782835944980538) (lf 4362543153) (lf 4362543153)) (node (lf 8389501035) (lf 13959299128) (lf 8389501035) (lf 8389501035)) (lf 3375425)))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1204363) (lf 1204363)) (node (lf 129205167022219) (lf 1144001175226662940) (lf 129205167022219) (lf 129205167022219)) (node (lf 1026937276696404162) (lf 9150539929242110165056) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 140203773452463) (lf 140750240088126) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13624254603) (lf 954852741401444376) (lf 13624254603) (lf 13624254603)) (node (lf 105015105904783) (lf 6641611579735509680158) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712329) (lf 1071984268823871592) (lf 1712329) (lf 1712329)) (lf 8523800631)) (node (node (lf 83417800140907063963435012) (lf 12886237248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 105564659515436) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 140747018862606) (lf 2056413) (lf 2056413)) (lf 141304358985967)) (node (node (lf 4362330141) (lf 6715398552731947221016) (lf 4362330141) (lf 4362330141)) (node (lf 35738356146207) (lf 7379562419573154644020) (lf 35738356146207) (lf 35738356146207)) (node (lf 15369543845) (lf 792726996664057898) (lf 15369543845) (lf 15369543845)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 837768490630152220) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120437257) (lf 138555109113976) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726417) (lf 140753863966836) (lf 7315726417) (lf 7315726417))) (node (node (lf 1171471) (lf 116559171977244) (lf 1171471) (lf 1171471)) (node (lf 11879702701) (lf 6863008537417445982238) (lf 11879702701) (lf 11879702701)) (node (lf 9003002018649834406084) (lf 855758700152291336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 113643749955257345633878072)) (node (node (lf 3691175955) (lf 14228676692) (lf 3691175955) (lf 3691175955)) (node (lf 105015642841255) (lf 98967723868206) (lf 105015642841255) (lf 105015642841255)) (node (lf 778319) (lf 107762072190996) (lf 778319) (lf 778319)) (lf 8658083961)) (node (node (lf 10773348927598900822020) (lf 9371756720948718764056) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691405471) (lf 9372080995515052818484) (lf 106115691405471) (lf 106115691405471)) (node (lf 1908841) (lf 9445804915917683802154) (lf 1908841) (lf 1908841)) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3539321) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 954865381221548060) (lf 1433647) (lf 1433647)) (node (lf 7969930299079227113608) (lf 14161182740) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16443662515)) (node (node (lf 96217938911367) (lf 878304193461829676) (lf 96217938911367) (lf 96217938911367)) (node (lf 63225610002451) (lf 7379562407478526738462) (lf 63225610002451) (lf 63225610002451)) (node (lf 2023635) (lf 6493992581253686394892) (lf 2023635) (lf 2023635)) (lf 17114833147)) (node (node (lf 3825410057) (lf 819738698689249304) (lf 3825410057) (lf 3825410057)) (node (lf 66524816023605) (lf 7600923345159537033262) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 93469494558756) (lf 1925349) (lf 1925349)) (lf 3162371)) (node (node (lf 15503581351) (lf 9297996766251510611992) (lf 15503581351) (lf 15503581351)) (node (lf 140200551833759) (lf 116560447045686) (lf 140200551833759) (lf 140200551833759)) (node (lf 8255266859) (lf 11945836594) (lf 8255266859) (lf 8255266859)) (lf 3424567))) (node (node (node (lf 10268778629) (lf 3539327) (lf 10268778629) (lf 10268778629)) (node (lf 34637770711055) (lf 954876376337989660) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929432590) (lf 1728568) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104933028021)) (node (node (lf 114361021612168) (lf 878307492667850806) (lf 114361021612168) (lf 114361021612168)) (node (lf 31339638579221) (lf 9298275992726942973982) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777865) (lf 129751768203276) (lf 1777865) (lf 1777865)) (lf 14020102025498824900700)) (node (node (lf 12550660251) (lf 7600770210677578252312) (lf 12550660251) (lf 12550660251)) (node (lf 102816351084699) (lf 9371873826633658515502) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 140748495257636) (lf 7047258181) (lf 7047258181)) (lf 3293453)) (node (node (lf 1044931881714614408) (lf 9150539907251877609496) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 141300197744817) (lf 138550948364346) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127639725) (lf 16375513144) (lf 139104127639725) (lf 139104127639725)) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 1135001672419213340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1026937276495052932) (lf 9372062987713613070400) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1076488969238724782) (lf 130855037943876) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11476885643) (lf 1144003925751349272) (lf 11476885643) (lf 11476885643)) (node (lf 131404458746023) (lf 95668115193886) (lf 131404458746023) (lf 131404458746023)) (node (lf 1745107) (lf 76974940848136) (lf 1745107) (lf 1745107)) (lf 16712130743)) (node (node (lf 99516071190661) (lf 1116998271643877440) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098977826827436180) (lf 136350985551916) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 91269397528596) (lf 1728667) (lf 1728667)) (lf 141304358887615)) (node (node (lf 303139) (lf 7600842268271616311320) (lf 303139) (lf 303139)) (node (lf 34638576148511) (lf 9150449850652492824628) (lf 34638576148511) (lf 34638576148511)) (node (lf 7449927719) (lf 8781442906086034505770) (lf 7449927719) (lf 7449927719)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 1116991671687872540) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 9372081009808703979598) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8657903665) (lf 9445804926912800079934) (lf 8657903665) (lf 8657903665))) (node (node (lf 9961593105863866925062) (lf 139651063988252) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1450159) (lf 7600878300367170224158) (lf 1450159) (lf 1450159)) (node (lf 729171) (lf 127552476479496) (lf 729171) (lf 729171)) (lf 141303956185305)) (node (node (lf 10268893319) (lf 17046986878) (lf 10268893319) (lf 10268893319)) (node (lf 1107989974220161190) (lf 7084369475098456277038) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17248755921) (lf 134150351650836) (lf 17248755921) (lf 17248755921)) (lf 70926889590849)) (node (node (lf 15369412773) (lf 100065759117336) (lf 15369412773) (lf 15369412773)) (node (lf 140200686117047) (lf 9297996782744185028662) (lf 140200686117047) (lf 140200686117047)) (node (lf 8121032777) (lf 1071953475719856176) (lf 8121032777) (lf 8121032777)) (lf 3326251))) (node (node (node (lf 11208351879) (lf 3391869) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060971) (lf 12885426204) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262142083443753096) (lf 11006631972) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 66528306159701)) (node (node (lf 11879440525) (lf 13087653934) (lf 11879440525) (lf 11879440525)) (node (lf 133602945179827) (lf 9150449838557864919070) (lf 133602945179827) (lf 133602945179827)) (node (lf 2023575) (lf 91268860657676) (lf 2023575) (lf 2023575)) (lf 17114816755)) (node (node (lf 972861642219094152) (lf 954846689523630104) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11511308769138242404404) (lf 109962840309806) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1925351) (lf 97867541135396) (lf 1925351) (lf 1925351)) (lf 3293443)) (node (node (lf 11879637157) (lf 7822284261949826400280) (lf 11879637157) (lf 11879637157)) (node (lf 9371810785588751548574) (lf 9298276005921082507318) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15906726091) (lf 130853829984306) (lf 15906726091) (lf 15906726091)) (lf 3277113))) (node (node (node (lf 1253513) (lf 878288798956634136) (lf 1253513) (lf 1253513)) (node (lf 91277957943850287122137102) (lf 1135043453861691420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 130856044576824) (lf 131405532717199) (lf 131405532717199)) (lf 139104664330421)) (node (node (lf 82814444134824463330082835) (lf 954870335600754742) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 6862999537914772619308) (lf 64324987412501) (lf 64324987412501)) (node (lf 16711884953) (lf 90169483231246) (lf 16711884953) (lf 16711884953)) (lf 9445872513900345131228)) (node (node (lf 1946329101) (lf 9371657641756916432920) (lf 1946329101) (lf 1946329101)) (node (lf 1126004372998078618) (lf 9372062977818008420398) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852564549) (lf 96768163708966) (lf 7852564549) (lf 7852564549)) (lf 3244303)) (node (node (lf 1400875) (lf 9372080980121890029592) (lf 1400875) (lf 1400875)) (node (lf 17181450416) (lf 9372062984415078187066) (lf 17181450416) (lf 17181450416)) (node (lf 130307833233580) (lf 1071961172301299768) (lf 130307833233580) (lf 130307833233580)) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p26817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b123afc00510521d7a403c3cb1f5912ee33f84ba8f1b201c3c64fb78336259a40bc82b102d3ed627d8544901321b44044f318dba3cc27d8c5390d223ec2790c1ab1e413ece32e87029f63183432587131e3e20f27abc49f1ead3ebe26284c30669210e24c84e7022a199c29684ae9083210c4204fad85ba3bb27d5c69b0e4d3ea61e88ee69eaf19d47ab44bb893e14d425d4fa7827a062c0b28161018604647c14fa590e61f0642187c09f47127c25d485f8d660cfe19f885e9f433e5c7cfcf0d0fe13e76277852f0932043c33184af1f373e143594f8d8932043c7c648138a56204a19fc861109d0cf619e84df067d3e663ca882b10cd204e36786910932139c33188129f2f1b4c7cac6650de13e4e35387469f23050427a81608e8f1d1c7b84f8f89323e3633184ae9f1716fc3254edf87963b7a7c4c5191e513e1e0408e6c902712bc409881710c220ac427886f10ce1abc38686250dd93e16407884e9f0701dc03880209f03199c3594f7f8d223c027bec3310fab0da43ea8f7b90c21f8a7bcc6cf1e251f4e43687d28c2b18547ba4f779e3e213240dc86d1036132a7bac6a10d4a15c23fbc7f90fed3dce439880d908620327b8c6d70e4d395e349834d1cad3dbe33186f09edb137c0c64f6b8ea23d8a7b4c2cd02cd3d9e1e88e589ecb1d147b1c5330a8912ee09184ba9ec313ac2df86b49ebf39340104f5d8d3e1b127adc3bd1dc601540c84ee3877a3cac771817300413d661db8e589eaf14d425d4e99893e3a627aac17503153d4e0c580e502c91f5e42987d68f17214c3c54f518d3a1a642b84eef9dde21aa7a7c3c50e4e14940c64f4d8dc21b7c2b84f4b8082049c7a4c01701693d1e13a8dca9e8b1b8c1e8872c9e87127c25d4f418b0a17f225bc49f096d3cfe2ed8ed89e7b04141744f3b8a661c0a79cc6150c2e15c233cc66f0cf215c279bc2dd06f53cd636986f09e670b346ed4f3185ba0dfa797c4ff02c13cb61a583309e570ef4794c14903193c9e27f8ef29e4b05d4061818a8fb71fe43ed4f239dfa204a790c5e104393c7e436886a9e3b1a7c0a48f1b85ba0d0278cc5390d2e0e543874f1782ee39641bf814302920bb278ac75307f53c4e29c8697075a1c3a784c4f30a623c22788c697072a3c02787c42508b93c36430885e9e17218c78284ae902b2054378885310c53c263a985449e0f13fc77b4f0590a62052781c3c902923962780c5390d9e1cd4775870f1dff217c77ec86110dd3bc627c8ef09df713e43938ef98a2e151277bc13d02c13bd62d187249de705040b0479d90561e723c8c8610f213bc6299874f0a893bbe43687ee9ddb050435383409dd71cd4774c6cf0de13b9e09e8e589dcb13cc3624ee382ea06320dac037036939962338e649d1f025414a8e8e8f5701bc2d9c7ab10b21d922d8c5b30b621382770c5e70c393b7e3718edd8d4e1c9a76dc04101693b662c285fe9d3b08f474e4ed78bc20254121821e84f30ca42cf82789dab027c2934ed38506178410d4e93812a3a4a365c1ad0d953a6e2d785e71d360772766c1ad1d993b462c986849d9f16b4242405d80ba1382766c105062a3a52765c08d04de082213cc19f04f2072a763c09b1d8d104e20084129d931edc3d047ff90521ffa763c28504393b160828ec38082049a208c40109521042760c1ad0abe159c0ee801305e11b2e008801703ba158417846c38d8613443654ebf82f605e4010477390b61dca3abc75700093ad62d18eb485b3068419382d89d7b1eac42c87c305691d663ac80049d77010c05a4eb9880215fc25484128f93025405a470990b21f22380c7010a2e1c22032c06509c13ade2f385a305323ad638f861c883f101420f4eb38aa61eb442d882e8f5f21643d5475d8eba1eba758ceb10ba620d63df87618aa61d8441a479f90761e7a240c40700c212042d6842a9d63174c1034eaf8bf63ab62ee85df0a4d3aae0d385950cae070c00582ec9d53022c11382049d4f1eb43dcc85b0f711f763e488590fb93a963db87709d471014025859708353a86202804b0b2e107274fc4050096165c20f47b790b21eda74ec5e10bfd1f2e42d87ca9d37004410e477790521dda74cc53109753a5e3ba87fd90961ff274ac65705dd3a4e14182188f4b212c3d24e918bd6028410f48318eba20c42a94e8f8bce0872302c53109e2150a300c6010aae1812746c1a300a209bc0e6479990da1e62745c5a30b993a26027859d03993a1e0fd81f30b161732742c6570b0e1a0a741c85110a61fca403c843100d3a0627b84970a8539fe4b985bf12f539f624f84f109c139ee14a8e798bce187a73bce710c3539d61c18e738dce1b942b84e5f9cbe064c22fc1750041116622f84cf08b139c62f285e30a4d39be27e81629cdb13f40b2480f90c2204a3b1c763101d39ae36e8e69841e0e02733c4250911399621284910909398e37187289cc31b7438346238bce0882310c6230abe18821bec4ff02c9059e0b7836882bb059c269815c86f70df4292837a9cbf050c0b9819285430a840ee4e5d8b0e173272dc5f70bf215c272cc1770319395e16683309cab0b341854e5389de0d4c3594e518c5a189c7144e4f9ca2393c5e4834b173d39464f089c5069226ca727c355069e2e22726c093012e149a66dc10505d932a60cf81b4994332a40178029194132a666d80251951) (q (ReplayFast.packedGroup 6 0x4aa85fc6630d6542f62d481dc9ebb13e47ae50bb9e1a1bc285cc60d0e2542de04d8020a16b1b3c785479b8f3611d2859c6d5074a1c3a858c095043942be2048526a15b165434150ab899e120a854c6691e69429e2d18f4ca14b168c2c38570a1470e9481d4f1b89a613441d98f1a9e6305dc79850a18086070a84fc6910d6542760e981f4a13707540f950998b1a208e2ed85708fff208c3ff840ea12f1ff4207509590021ea2849c58f083503560ba80d50315424630586cf1e3e416438680b7070e0642847c85902b9423621584e0a11704546a0508989f60582843c4ab210b3e143575031901621c4818506f900a132c221813120dd420e34390818cd2045469f48558f0a215283fc1391ef241f634b84cb10e141ee2c38e5d20f31584342507786d21fa63f488689f5b1d247d650758caa1a12839c34d0d6541c6371872ca0df01a40b2506d82820592835c29b1cf141a6022841881a7034c06b80208543017c150506780fe0572832c69b0e49418e03f8164a0c31a5c808505f8b9215c2742c3191d0a0c8a82ec4df02c9416e09e8164a0b33c7c40486cf0c1611dc2638474a0af176c2ff50558816197425b4ff18e8a3fc2829c3d7031941467cd84aea09f011420d504d9fca1bb2825c539026a1a5c3c2887508ed3dce2398f7308ed412642c81fca08f13dc2a150458d4e0f5c39650438b96172420d50418e7a1b3c81bc691206d40fe1e8903d8dc61c9a3cdc80d0f3540ee306870ca073132435950378c1611da81ac4db0d9140ce1e98ed2a06311cc817c50d08ed21462788850a05b21bc7868ee2a05713bc1ac8fdaa0531b3c348847686f30de429350278932117422c842108161d6c40784aaa04b005c09350238b0e3974738c5610d0511fe738847f08d13f161a98fc4a04300fc20c501f812202d2732c0c71cc9407627c874f0a81406e41288050d6a055c22150198fa6395a80bc4751ee61c32422c4f11ec91d8e3b18844a02b050c01050138d224046367870ea01f0644806c18b02ee0f72805c5930835402605b80f28d1b183c23a46878d1a15643434fe98af232a27d8c75f10453d6e36a870e9d631d147584edf8e8a3b7a775c58908353b8e2978f349da7074c1a247878eae1e1a765c04b0b2e070a758c6a71ee13aa636b87249d370b7419e4e938092106a436c60d07561c4a430c1d30679216e2e5845890b300ec01f84b890a7016c27048518a621502425c4f51fd121260d18eb0908f1cdc7d8483b82923b8a41cc1491eb5204e39b8812836b160c0da48338a5e3baa417c23b1d2520b60d58ed29057068476548298af6104a3fcc1ab1d351c460d18ea8839306840e442a183520a8216dc1a505b507360d081cc83a306840e841cb8342072a104c1a3041108160d182048417068c10542078346081a106c1a30419103e200840e895f126425744ab893212aa258c49909611c3e29c870e830f14ec0c3470d8a721c4223bc5390e1911d629b847688e714dc23941b78a6e11d20cfc19f036d06ce0cf81b28fd31fe43f44511905614423c2c82b0f091e564158794800b212c002478990961e223b4c84b0ed1208642d88208eb3216c3ac482790b621223fdc85b0ff51e8e42d87a28997214c265482590a621423e7c8530f9d2076430881c81ff218407f47cd90c21f32328c86d0ca1207e436881e8fc321b43f047ed8fda20e2400c7ed10011e0e41487828edb20a43b647df90761f7a2a9c8590aa51d5e42c87568fd721643f5477b90b21dea328c8470ca1154e4168552904720cc2a94821905e154a288c8270a21207e4118510903b209428844cb903e132a3c2c82109951d6e40e84ca81ff1e1407f40058eb60012803c59d039f06840e75005827a0632389c5390e25394e3498e529f9713fc7e54fcd89fa3f3279ec1ad1e793ae601a8eb89d8f06ac7634e8f83563a3a74ac1ad1d293aae1898eaa9cf716bc73d46238356188a0e1c1a70385105e2028416883b101420e465b8946196a083c4a5020d07760d481dc843306ac10c44b9893e12e225ec49f097911a620484688833101420c441b880a106a215c407085508860d58220843706ac10d421f8356087a10ec1ab04390bbe0d682ee85e306b417842ed835a0bb2174c1ad05d10bae0d682ea99b706b466d500382820df27c9c3bf1f253b5e0d58ed69d2306ac74850018276057a7ffc4f70a893ff627c85449ff73c940104ff9819a3fde0bb83cd031d3fd67bb86b29fe70f5c7c44ef5826a0cd2352c6a51de93fc636b8fc29fdf137c0b04fed8cba1b1a7f5c305060e358a7f4c16102ca046c7c14f0b8cd23c2a7f3c081027a39b2785c4990a5e3c2a7f2c81710cd3f8e0a081629e171bc408a8f0a9fc3030c06480209f1b13bc2978f8c9fbf137422e4fdd8eaa15127edc6910e621b3c297866510be1bc27ecc84f0d5d3e460918f909d073a0c1fa4fd78336264a7eac5331d013f4e3fb83f49ddf3bbc1fa4fd18db61b642b8480590a620123cbc7f90f2d3f3e0cd898e9f9b04f4040815e90d71ad4426886d0a7221ac3874efd8daa14e41d086970e1d1f8e77e87e29f971a7c3644fc98daa0e847b44fc78e8a3efa7e2c6930d6912ee27a84ba9f870f5c76e4fc181b6399a256c49909593efe2998fb49f7b108c221464d8c9a3eee4288853107d3d5e2798f569f73069c18d4fad8d36) (ReplayFast.packedGroup 6 0x20563348814a4073f942574815902a12ba724c86f1e1a1bb2722c86f192b3c34774414fa3fa47cc724874d0ac615a48fa861b0ab647fc2e6853b127a24e44958941126616fc34884eb091e182c2119041192a3914438853f100a41bc2658fbd029e2252900c4f10a6212da8fac4090ad2101c2b1849523ea12128ffc405080e13dc24b808308ad39262b685630ab6459488386830b9a24f4007801f0036005449c919512561cf42df86631c9123662fa88d8a3fb1d4c8f851fb880a15b42ad84f5097212dc0918684a3f33f9437751f78dd2149a826c663209947d6068861d090547ce3a891f185920ffa446c89b0b7e2232423c2af108d45e68bc8da8a3df0b1c1ff51ed835e45b21b9c3730a4d47ae8c6824ca3d3128420391e38d4e478a8f3c6dd0a4d479627f84a1080e1a7c8f1c14109c147860dc82c303f9076619e81d903b63afc739837e88cf06e418d40c7818e119c24244f389e617ec2ee8724a09b14ac82684aea3bf083c126831306f5417e29884b89e331cd478c46f78b8a417a2f1c5a30bc615c2377c6ef0a0a1bda324c5f50c91467e04d85e7233d477639783fea18f13bc8638fc4a3b701148ecc58f083d475e1f081d3068547561d18a94a19f02548674e8983423a228e9c1ab043e15a401051d1801a02d28e7cec9234d4736037876d0f4d472e2af85fea393065446851c787760fe28dbd1b715c50e9e1d38bb8a38b174c10451c3900a3ef25bac60b16e94706026806aa1eb0b1c1fc45d78bae176487a86f4a37f1af434151bd87360e541c78ab6a3770eb41d08ac6a373013c8d551b7873e2fba8dac329039546ce02781cea363175410451af80a209ec8d551ad82ae01aa8d5c59f039946a6028859d0399188e04d8622a183430415a51a7805e06ca8d2c4ff0d9143de1808d7489930e941d78a88865f045487b432d865e1324196414b82b6052a8d1c5e1047a3b1a8d0c02f195143068608208a33f0a6c10e519d80de466e400876ea333022c12c8208a2370f0488d51978c221c328cac937126a00828c9c6910e6e11da809c2c107f10ce626f87250e4e16bc14f833903b913ce2ed85fa88a313cc29a8675096d10763989012807f11442c4803f08391b062c2858d0d81026608180990041428e36a90a2a32313d403b812102bd463e6738d5b046e37228c6c21b0442025412a45c98b921b1a16cc64f05b1462e01f858908a2106a120c5e10b2209042ff4ebb847e3aea8c4c5bf115944fe348913ea30f0a1c10e5185885a17328c1c58f0b261c028c0cdab1ade08946e3517f8bce42c28becd6f19ea08c46e3517b9abe36841158ceaa2f335b41158cf2a2ef0c8c08282f0a2db45dc8b68ce3045a33628b6c22f22d945de67b8d71045636b28bac009002e04a28b9c007002604a28b8c01b001e02d28b7ccfd045636ca8b6c2371aad45ae14391698bce086a894cab122522b023a3c74709a23daa8b3c04102590a862d782a0a2cb14c427885448b4f1c2c86885a69eb71a447ad5163808e012c25c51618aba00342b781270d0a3d0a8afc5a30b9a45762ab861ea2b72eb42fa8b00a2b314242395157835a06ac1bd88e8a2ab143423951538322148c26e848aa2a320947b0514989e214c48a3865719b645228a7c657229b16343425145896e45147a1514b9cb61c128a4c6850b2612e28a3cf43096e04148a2c049024d450e28b85190701450639886cf227f1acc7bb8476a27b119c0105095a12a067a89dc55f0b9944e6020804509713f868958fe108bf44ac0c8818f028e117a89bcf750e5544d606280cb004144ce03c80730041185639386150e5144c60bb818ea25f159c344512d8d26217a895c17302860632894c2cd15a1395e0b886d30fa91f661cf81391cae05c43ec879d030d449e1db818ea24b050c7ac4fc98d660cfc37b47d1908604543e847e39f921f8c77e512382e6149a890c20f06f5447e39e8e40a23b04444b05015828e405288dc0cd031d44660ca8af6a22f2f7c3348b888fab0b341cf87d51cad445624a85469e9f1d347a75113826a04cc50251118d261a44527510f8782443606681909e9f3db42a284d109a63d3a42ac8550d69442e27b849708b93db628c8517078a3db41e28726a213125c04184f708b9441e27b84970a91441606d818ea20714dc21188549caf04e472b51018ace17fa87fc4690a4d43f6166839f1bb543ee05d879b8f36061a87cc60b209543de3348d449caf0e7c72b50f58a22219a72ac69321951f463e88e54a1e71a4c3488be0a1e3134c2a2485f8cca217a875d0eb21e643c46cc50f3844a08c467150f18456339a875cd5b21d6355a877c225046636b2876c22d1b9143ae1138cd8829704040a550e9808e439e2ca81c2a1cb43941d783a5156d439654c83a71679438e86f83a1075a2a6a870c5bf108d437e1d4839d07562b5286ec6d90e09436e024841e8b4f1a5c4e24453827204d44bd444788a6111c27045a58b4e169427050d98c360aa286bc4850546120a0dac1a3044a06d286ac0cf0315434e7f28ee89feb1b3c7fa870ea1a31a4434989c8a19f090c7904e69876a39a2866c2c304a91f6e3ed8876a197139c331852b20a11f4640b87d093f3199c33289f8a193394c863cf771df943165c486631715430e78f8efc90bf217c7cb50c18f721f12097c085028239b2095c12f0016))) (q (q (ReplayFast.packedGroup 6 0x19940cb8a7514de14ac9144053832e28ec02985a1832e29ca029cd151c02065c33283570a76292445788b314de1a4c1c981390932139c2958f811f923e6c42688570af617bc3e9881b0fee0cd419892ef0b42014c1688eb29c034b1c68a81970c0a123429884fb1d0212543328357149229a453683930d6e3802975c19912b94b1e0cc819712b93e862958f349c03108c3f9880b10c60fd428192c70ddd3456332835725d6345470081991f424bc627d904c9f430d5c4f689cf0a563e849774e0186ae19949758d150d561a1c0cb8a2907aa294c1c68e149a2b1aac34383cb1a2a0e5c7004d1587961a9c371872d0d561a1c0cb8a291c2a06141f58d14a5d70d5c0cc81970c0a13c4298848d25d24bac3f992ef12ba231451452ef872e4bb615883f4a5d71adc53452e9892e1812973c4fb0a85143604880f88a0714342818f948ec7192c3b18474a5cb1a9c0a0907108f61382768c4b91da23d0a81cc4c520714b8e24084e08d6f16fc27588250d6e131c7b04d159b9a0a3c68a52e1841e450a96fc35106ae0d6c4d452dd871a0e4c5c143a7875a0e9a96dc6a7079641c296cc58f082d3e963498fc8884b1094249845c84fb3e9413e508789ce421a96bc65d0d5d4b562f58468a5a70e6c20e5039904a40e2968c3511ec14b3e2df849ca59b13c474c524588ba011422b505583a64912423c3af108d19c67e886708d6f209440286b720aa10fa965c6a707aa1cb2964c1d303e54b1e3148472a58b125430252c382222052960c2251aed4afe07680e105554af63aa9164a5771b3c3698beea5731a4c1a886b2a56f16142e652b59d12013c3d552b38646163490751998196075415f91991dae0aa23afc75f0f6519c638287030ce2396a7ddc6b11f761912958c55d0ade1a12957c0f908fa03c283cc55520f141de83b8f34a55b156c2b68684a4f3155493c52ab8ac615b4354923aa1b306a486c51f78ada15a420491f6a553156c2b185cca54f15742b281a9034e17340fa505189ce4142952c29103e91a8e1a2833d0d460bba951c5e104414a862c68e9ca53f020c0fd436f834606941b75265808e499294ec1b9064545de8bb831aa537041417752998aba15ac2ff52979d46480294ac4f11d32402c82f5293889e216420d5291909a3c7c43651018ab24402947c5e1043d426e039909aa51b069c0d5824aa517032c0ea82a8a51306e4125528783fa07cc2d48e5ca50b0dc41264f779eee3d82866c1b921993bae2268eea9f1f139c7c752838f5e0722940c105068111e623c8526a4ff0d4c5c6527d8bc217ea93dc5850b9a49e62af85faa38f0ae48e35277892a11a293ac5570ace1a128a6d269229939263678e489dbb1d341df8edca4e7155c2b38682a4e3054c69d526f866e0bc2936c33d068a05141775263a4d2498a935c6a70e553926724841ca4d315642b385faa4cf178410d52658b22070a931c58d0d0549861a98693104a1f5c72983310cba0b2c18e525f8dae1c1292ec0d1090d496e10782a6a4b30ee47315257837207d281ec3b92079436e2c790daa0e71a4c83952558b2a1a12897c557225d494e0d38318a4a30eec809524f87861d1a926c20106d5492e42c815ea4930cfc35847f585620e2c30783f50c9621043fa498185620acc4c052478b7e41ba8dec393071a2f028ddd1bd23762b527cfc3f51f3e1bba787c4f709223c3a326c64d0d6949161e38e9a9d630f547584f718e8a3dc2921c6930d222f32920d2410cca198c5ce52419742199c60c50d98aca06ac2b590d8a47f38446d683671bb948f610f8557038548ee20384a109c148e605880b30041400627a811b2001041e1708106a46f133426c815e820f04ec0834fef89a23fba91ac1ad03520d0a918d23107d648ce6e18dcd09523492918cd351c1a12a470a4e039bf20fbc6e74dc19c060fa41f78dc09c0737ac1f58dba9a67382c69984a91c0546ee1c691ba88bb117422b922f8b12107a7c0c4e71f0122de4378f7b06d1229e45b88b90041229645388a5004148b609190668d631ac426186b6a09b05048314ed389ce4132462c3d50d4e050476948c39186231401048cf919e23440104acd8c162b32915c3cd1cb143c60c781910a3243c2914c69107363c02913c2b307e9489627b84910a85488e0a483d303211226068861909113ace75981cca44314e478f881b0a16484a90fc4950a86133c26984850a46062a90cc565035206ac2b5861b054d46ee1c4838f1589466615f80cb00e603c28a0c69122811f560b887d4a0b31ccc82c447f8a2a11fa87bc395237543b6113919885b30be416c486d8d2e21b2872c1430315438e18290f69f8b08948764651a1ca1c2c871449d89de3f1207fc49d01fd126e24d86509e331ce490c43398d9e3c620a5c0630671015e02b814aa30f179c8c34ebb812a3aea7aec7531eb93eb627c8faca0a705248294f3187923cc2417c1ab105d20b611e882c905300c441447f9852a1fe2409c5391025487609e8f58a0bf13c482f521b89f63daa874c31721d14076299901ca4331b541c79212a42f050484452158c16455438652138d221c3a89ec489090e10a489e41d985ba06fc0de81d89f37198c7cd84aaa423149c23fc09d08fd483e19183190cae1a0a906c1770315482e09e81651e4a3e0a904c75122c9481e6f98e31060635c2902c8d91279) (ReplayFast.packedGroup 6 0xbba90fc495243d4dfe09f80c90315045e07e81169bc7350417d8de2a6fb0c5466d46b98b0e1ae43425355876a4d529bcc081058e4de49bdc49701f14de60408e6d027e04ec9bc91ff24714de604082c726ef069c0d481f28db709343838e610db608829bac09b04411c260fe81f500b301640ee454f8f5e1c248d9854f05b54dce34886931719015602a818c813313fc02ac16502c2015401d8098a6e3026c10c536f894a127c096536d8ada003c177812d1fde0d02925c4f50242492a9b5c17102720e7c0c35369809a4d9e012806ea66715dc744840f0ff61eb28c7d18f26653e8e27a8fa28bd317a410f53659bc235d417a8df6836f202478f81b6a6c70ef41fd53618e9a45929afc05104c607328c7d35f231e08c467b535f846e08cc67353339ae24ccc8c7535d8b624232381c6d70a661d14381535b87ce4b7c72753598d2e0cd29abc5e904354d5615c83f8a6a714d436b86fea6a3040c093534f893e128c345502f873242e2806c13d201a4d320dbc475036e131c817521f819e487c28a8519090a13740c5534d827a06429a5c6e30e490cde21d840e85430cdc15053498ac207729a3c11519a53e9e7d3934582e6482a9a1c4f90e921512780c4c31e0117ae2f5821ca68321c490950ada15a0c7299fc16503ca0fe291ac74d07f546ee0a0869f2469409e81391ba88ff148c23f4ec182e64392365c33705220dc43658ec1044141be275906e83b3069c0ec45d78ba6175a8b0c01d22c142463999090a0ff14e483f4f178a023c5a99ec1d324d94cee18993398cae1a2a81ac4cf20692fee3348bfaa66f0d541a58bcaa66b16543455333846a3362998c6691d654cbe2c5932d808e070a995c1d703f54ca687492650e0d4c9e2c6868a8dcf1b9437386f71ce61a7436353258d9e1bca7d8c4a509460bb22ddc5bb1f61485638984c724294c8e3058b72a1370afc84d5197875e465a990c591037217fa98fc3a317714c765f28f97173142be25090aea15b42b418c46458b7e1912929c1ad24a54c6e36993198bea1bca98bc1d703e94c568ce840ea623198c35753058402365a923c6a7077e1caa7c2c66710863e143585087857e421689a80f09bf737ec4375031a10a12ba244d08710aa122429d9305262213ac605853309f63f1c2a184991822123424a86911812108c305924720614c4642a84890a664c4a7afc4d9027e3d7a982d08710aa122429a84f5260a4c4498a8bc51f8e18141a68c11091a12541d686b71812202c438842324294c469889086a62b122442a853526273a04601530589762e6222ec15d02ca137422e804908ad4bee15d8b16a4431b54435510b827604640af50bb801a0074093508790aa276c0ca885514bd37ee7bd836a90ab065c42a4cb78d4a4adc72e86fe98f701a40fd4855a21613ac24492eb1f8e21541ab853309f641342a19087092a292409c86931ec2213453a8a6d0846488242ad2eb09f6413451d92fb091214cc97584fb22163f1c82690870b7e01fc21686ab030612ec833807b0232059420c813109b204fc42a83df07c61b7415f90bb254e22d4010485589d614ec63d8cb71bf629d4218869110a9417691c80f0872f0e4c1cb500b89a241726cdc4b920163d0a424c849041e0aec6cd486b8d2221aa8dec423091e1d8a885c4890a663a040cb8a68a177031472680f0820f0464083508787260e6c5275073835a06a41a35027873646f27b8c67f2599206e1e787999eca13447b845a18cba4b32280c1ad03560dea244c5a1181e4c142d0853b0a02276c60584fb0932198c2739027180616fc9788bc502721a4c357884d0f323c7c40d8f790842108c6088c09092a12242a18b550a2a0ea42428a5f016e05ac0c350278cc614ac813812f1789409e040849709ce126427d853b02721a4c81390730b6e421a839c0810d5e16dc74ccf8709ba442a280d3050b4214ec3028497092a276c6018c090b7e13ac2118e99245a2e649888bc502721a4c839834d10aa213c285850121754c46278904c9d3313c432e86651d32048c5cc4fbb8c0e3eea847c53109e2048c8479294a10f421c426840b1036108422b530f814a0602986d00100414c2e2c7858d096d4c2633290728f1b05643c68fbca60f01040945305832a4c123cdc48f084602ec3cd53058b42297a981c1b9058a0952980c4ef06a61a4c42a52ffa472092a97ec2c501e14be609c8186a5ef20943574f23883a3c8c45948158a562052969c5bf0d611e6e1d1860f0f351a36211868ca58714ac961405d80c2017285fd0bb10dd3f7616483f88b43014c2d04f8f80aa00824afc5311fb9014e02992d310de203c3858199032e0f9c35592bd12be419c08488b314dd3e0627390be92bf3e044af4053a58e3e3c0cb805325ee042409192f925f70d4452452f994921a4c8658a6ea5ef419c9634f9189ce14ac33192b9067e3cd27c7c19700a64b1c53a8f91100e3e3c53752f5826604e44e352f384ea08320bcc029033d041e0bc8106a5df01fc162816503fa07cc09f90bc80f701ec08f815c8b4b169472e52cb80fe03da914c6631e69475e8eb8340872f0e5c59e4f8f8cc614ac27d8ef302123e3c78288631e6a294a7c0c52b0cc648a2759c5f50ddd380679c92ca9a2b074c35383d50689014e0298197147522ce2958f8e915f1d547da40538b421aac1f38053257a)) (q (ReplayFast.packedGroup 6 0x2c6450d8a931312124458f93fb892e4f4a7e0c28f07f912467a78b2309ee3dac590899127f641048148b1b0c0e18342488fc115f94fee27b8f6b164221bc4078f8d25d22c72549ca1b1312065454991070e9a2a52549c4f71ed62a4c88392e90ea62a3c54891f1821e204a4c8c99123e24fea4c8c991163d40ce0a4869f206526464c887331de22c82935c3d724d5501e3978548a7e7418c0a58e86a3e347c43858991163d47c639e91f116414d7624a938aa3e31cbc7b184d11d5214cc36b87030e0a163482b4a8b832a286250fca910b7e2a2a4c8d1f113223bc458b8741143d2cb6032935c932347c458b8741165a3bc458b872f27e6441c8d08990a7e71d049f951f18e5e47c2a02c98914364df60ca8a8ca14f0a149b84f57876a0ff2772c52b214d1bfe32b937c8d3b04fc0b2467587760ff2228c535093e114433a8f570d863b942028589009242ec34e869926a215c47e886fea80707b418d47d18cce0d343e8433780560cda94fc2c9253d4d4e33f9352a14f1394257472b8d361cac8538726a803145c9a153ff9afe34141378d988833012420c4b2d9de22cb29fec01b003e05f485753fb8e6e2c8a9fcc3891e6526464c88b1727f2066c50f53f98e822c5a4c8cb170e82264237fcead0dfd4fde3978fb4a7eb2a440cb8a1ca7e7065c54953f183322a429c4c2f927114fbe13780511d1a4fb605e87830f65413e2c4904ea7d71d9403553e9834602340268756a7cf13d425b47878f0e045a9f2c7ed0b814cce21d802b2665104601a84108a9f03f42a753e3809e401a3eec3270fb94e0619282f08cd7129c3355345804a0cda72fce5f14e94bb69a2818a9cbf021461c819b13e624fe09e885780fe0df2042ca75010a065c5784085810a215a330c0d31cbd126e349866105a2126a042c085187614cc27d8543128224fc9c2408594ea0214359c19b13e502169768baf06ae199404286b317b94bb6375805315e2250449f938090af27cc0cd8a748d67066c97889f2810b1a4c375805315e204f439f86b317f23b9c915838716e2021461484eb2572215c3fb92ec810b13ec375805315e204f4297873f07ce1aac042815f0212414495e8c348d671a4c375805315e204f439f8ee310c620943598f8709d630a29f0c2b704954f7e3a18488a02f108c80b5045a0a6149482253dd819a488a9edc2c900fe03c280bc611202d3fd633186911fe94f6627d8ef6a7af0f3477344ad821e12b23acc7590efa02f242cc0cd1fc244e442c80f0a4233d9c1e886e309be48440c7437982ee149a1bbc37706f14f563a88546a7a713e43a98548a7a31a6c3a4903e9ffb1d4c7fe53cf8a6a149a9e6c4ff1f4d3e667cc8180a7970b041fe524d874a21bc7bd924ca70704f479293831f054f2609881608bcb179423453c788fa18829e2c7451e1e188202ac13d00a93bee34d8efaa78706b40d4833c866f15dc19b53c182ee1b8c1e8838090571ebc3db8e8d0a9a20aa389c7390d221c4a650c02b19414efe27c854883270f6406d872d0a42149424584dd03251f7617c87dca77b199c8284f7f8a56198c7bf53bb8dd6014a362c69f09fe3f2c362858726713cbe09d81191e5d4ee6875824b162d4ea6333835920a1480e16e83b327523a6a748ce910bc23b5410f503987260e345de501989ca14ac9018eb297f72fec5fe4af595e62bd21c2c1ad03560e125e9c5bf17a53df609e818a8a0f1b4c3328357059a1a4c7be85071f2a217c42e84c520313df634983691efa40e43f253b78cd24e4259ccbb10c1e2ce2920caf315612bd69208ab295e72bd457b866915e52bd6332866715e93a5e2b382f0872f0e5c74b8ab707162a6274bc38907222a6a057ce97015d49063318aaea1df1a9c2704853827e214a1cbc38d072d35561178d548b03490460e8c170cd22e7a02dc44900b610aa0bcc58102f13d7e5a58a9d073e2cfa78ec13b1ebd11e60c4847887930f2478e4fc58b1e180484984170092459437d92cc9ca33f147288e230c4a38927e2ce271c5618dc7174d5b9ab643bc7e28d989ab7356c6b882291aad4ed63318ee31fca22ca7f5cfeb1a5d0bfe6fb82ff1a5d4ece9d982f90606357a9d9cd6305fa375a9d8d0e31fd73fac6fb53af87721d1a8d0c4ff0d3604f43a48fb50a26145c28c84e120ca12040c547dd86c21f749c4457d8afa08dc8d053ad827a48329d5c69f068149663039258a63314bc98c53a98636077c1fc53a787660b741bd8e9b05020fe29d2cf27200600ec09650fb884643ea9d1cf0d263546960a0869f1eba1d4c90b91a520063b349d0c1e906854e7e28b8fb4916f0b3445b8efca49b05bc926539d8da649329cdc6d302cd40ee367903a9cd705dc73553999f864e5e2929052a72b06e437b81f49cd70f347355211a4221cb29c9c2b121c1015627d8055269941de3699076a7231b4c1669076a71f38cc6bb822d1b6548861d292208fff10043ff472b8d361caa9c6c437081d4e2e27d85489a57088c2ff40538e7e014a17dc2fb1a3635d417f8d5e85f70bec69582fd1a7d0bee18382fb1bc14e2632782da806716041838033033d1ed62bc819e8a9f0c9c2a740038f6a1efc0e6800304114c9639a9324a20b0f048825215878a1d1a0dbcf1f1012182c0db818524294e1e0849216a70b04f40b2920b270703940b9818aa70313ec7d342ef8ac2) (ReplayFast.packedGroup 6 0x233e3a287430336223444383511c09230e202800f003e417c90088bb8cfe049a44dc89b11751fd67e3894716ce24e420384a109f6478c7e387f5125e23e47c8892c8feb101c25084fb23c63f1c007801f0036005424784eb0b7e233c46188a711fe0d440cb87f511963e9447048cf8b7e123c20384a109f6478c7e3800f003e006c00a88bd12020d440cb87f5119e3e9447248c389f6003c00f801b002a1b4c331852b1bfe1a3c3498053247604f4461492b96ee24e448c893312823c64348860b10e221cc41288411f1624aa83ec19b114140b609e92aa9f171d0c7b083ef091e3e2a4a3c7410e86251a80bc0cd1ef9226e0cd889a9fbf36cc6e782291c653f6608793b49faf1b5c9fe4fcf8e6e12227dbd05f21d248023cdc1710f3537fe3788f0d1fb134a61a582cd1a51364e6c983271bfd2dde7db891916ee13e43a98fb5271614646a18f53829e23226a1c13d1ea52dde44a89331f9e3edc48c8b770ea613e429b800f003e006c00a8ffd1ed6441c28c893d119246544958f2b1e9e1264274842311f625043998d429f9f3edc0a7888b032a22aa7dbcb7b11923e4e0cb88b49cdb19a47884d958daa1b4c4a64b7b96f624fc44a4d43826a41f477e4c9d8daa182c3864b7b833622d25bcc19b11712dde202800f003e417c900867b024d2d8e34f8b6296e31b745b84b7389d24b0a5b2c67b16c92dc60bb90ae96cf14c48fd4b6589ea50225b1c4f924752d7e1d28d4296a31a7c0a4923a969b1bec2fd4b49982a183c5ae45418a6615020bcc30302f12d1e73684fd1fbd2d0e2ca933a9683174c8764b3d89ee3daa59ac60b1c692c463a991ee945b13942df9310944f1cc41a98ff4883b1cc420e8663205928960918f069447487c5a38d95076e0ef41e083c5070e0f9c3108a25167a2d245a186d50a721ccc305870d10de21c4786882516be2d145a083f714463c347bd852f02de4c641b58c891b9620742ec808f2181289690f8b471b2a0edc1e083c5070e28945138a2d0e662dc2516ca2d162241844378f0d16da1d4c8838b5f16992c465bf93fb16cd28b609a84ed145a2dc424c85390d2e418443884cb08462da2516ca2d20c221bc7868b1116a22d7c5bc4b119e122db2516cb7f1e122dea513c13506a61cf43498f9d144e2ddc5bd853725d22d9c21185bf18ea4c02513c69306a61cf47ce84ef026a0e1c3679061205621ac43788710b6e16fc78687d716224c649ac83f715fa07140fa929f03722cd2512ca33144a1ccc34b906110de21c4786882516be28bc27783531ec23fd451392e914592d7e3a98ffd0a5247bc98d8afc968f0f041e28b71168e0f045b783c11de21cdc5b64b47876e0f045a783c1168e3bc45b74b47a43e1b546ca83bd07822d1c1e283c10c420ef45a28b7d16e64c8c7b58751193a138c27b904b08462d8a5a3c3870d22484c43888250fae2d043a88b47026a0d4c24e93591ec216dc0e2929f16c92d068838b41259e2d7a6cac3c1161626725b0c1531e452c6e3988ff4962345948838b60961704f427d9062943b06842cf8760940328046978157194928060a981511969262e784868a92a307cc85e81fc8fb70e8434b87db1df92156590895110aa286c778845d243e14cc74089911316280427d8b0b16221d147a78cb7162e28742df8e049623487c4c58b0b140213ec27184d31de211745888b17221e2bf45878b230b7e2644910835313112c463498a1d16222c6c58a4b118d260e245888fd696173bc458f4a019de22c7c7b58b171de23d94500845d06a22c2c58dc395162313ac4c88f610b7e213443588091e3e1b547bb8b109617021458b498b9de211742998ff9150e2bf45458b171316150c2468b1f1e5a02124c5ca8b162e3fe457e8a871de2117490f818309a613ec90680b71f9e26446ca819b13152a2e7b584d31eb12a1e1e88798943b0d3c1a8898e94031a5c3498b2a90ab2154584495196423bc442a899112a22a1c585848924362a2c4c2495196423bc45468b1f08ba14cc4c884890ea2486c88a9165131216fc09c853b13222c6c58e8423281521565908951143a2c8c7c987450dae3f0c5008b171322215265bc6d7196d280658b8a011f8e3eda6cacb27056216fc30791bc943b365450e8f93162e3bc49fa4d959fe228767788b2a92a32c8450e93dd1b2a4df44a84f778846123c3059155232536569ee8d949bab1d449b14d9592a228040cc8d95162d36de086852d2751254697889511b2a2c5c9ee819712cd36563a883bb27952c4e1e98054943b28749788988931711744b38f2d243e123c4c54a1d96422c4c7788a1d27e2117457e8399132218346ca4b13964247cc58b4a1d95fa26443068b131b6e2c5c1cc845d03363bc46ca8a1c9b6f1d441de90f088f711ec3104b1395fa2c4c246901d0c1a14cc4c8845d0a8e123c3a88b170732365490f8b249b2b1a441ad8f770e252c4e05b8afd0c1a1c2c299899108ba3c0c7789371202e2c5c3a883bd0a8e4f1c71f8db7074a096c1368b131baa36542df81e71c8d405e22e899107323cb458986d5243e405c5924f2d87324e4a3edc7db1e59502e24c93009e5b04d41668f2ca813048c25e4fa587b22c66066934c89231d4c1fe445d96321244040d2e909f6125c040845c892312444c44f4989ce198c7d2449189222c5c0cd8a1a952701047a481288923)))) (q (q (q (ReplayFast.packedGroup 6 0x208a6a4c0ef0a8534ce334866516512c0e58286631605208e25184a10b0a208a673c5db0c3d339628984cd0a8933760ab890699ab013403747a584c61e92227c44f204132a601c84a1094a02447c74ca198ae05546254c63899a149a5bdc5b300d52de62378b77a35e2d463d98783017d2cf66e48ce7045e366259acb35046208d41138d58966b2cd466e822519c92cd6114823319a9289e118823518c5250e4a18c10928f15542ab861c928b16341294943810a30e2499cfeb21c6346c1818d3e926329fc3348a7c925f4ecc9b2491d94762e6448ac197155924464888bb30e822e7a488c7430e7a2e821bac5d504e246e4753820886e70dd41b9490d820a04a2485c3971ebd141e39f8506917b14ac45e4907804a470244dc2a31135240e29793248feb1cdc3fa48cfa75e233a256c4e9095924062bd938c91ff1cec817489d8452227247cc069194123de3a48efa882315fc20848f38e6240a235cc6530d71146e8fa800e88ff146c23f48e581424b522f5c0a10bd5232e09a926091934134977478d89da1e32461c4e7206122fe1e592e4917b139c7cd48ab8e623922454c73f1f29140e29590a8874f1cfc281439b87360e9a031c1dd00c60192453c13d23223f82451c3dd14460f9244ec25d011a471244dc71f278d22660669370911b149c26c818c911706ac004801b0136117a3e3c9bf12ba273c3f189f28f4b0ad43e387a50eba32a42a5935e8c470a6c311488982921a8a443c17f015110ae216842a90371d041cc903a832718640c9471389fe416a029c12d004204fc4254015a7ee1222007c00f00a600540cb8918851f06e47424053802a22ac147800f1196014c45e46e98a66151a147c28f0dd2003c46591f31f9e24a2374c00f1196158e1f393de851f242c2b4856310363d943a2861f029f13447544015829e003e46586ab0dd224cc0078569003e158c4648931002a22a43898915110e14cc461890d02520a3c7ff888c851f24c43748015111222a44438751051d221e00a86e9119623244988713122a22a44448911110e47c448648878dd2005449988cb119224c43898915111213bc20292010cba221c37480151262222446488cb06b60d4c48388a311e5221e30591408e2722a44448f4f051f066c483401591923c0c00a88c912320edc7ee4015919624c438988c902ee23e400a888707ce1aac3aa8405001e15b400f855b22ca04a414786831a650a3e5bc8898802b232400a84df02ee23e42b485630ab60f44838818f0c3e17ec44d828f240a222c1f483ef1ba1222e6de83eb1bf9221e39f8739129900564648f6700291c4e1ad8351110d0056464817711f224c446586ab2556138c27880151eb23964445892511ee24744948387144d18462478474802b232c35588c9255613c427b84e302ee23e44988933245639641c386110e7e005447f888712060d6c7fa4015870e0f9c45f83510e7e003c00f801b002a3fd444c819b114d184629b889d1286240447290f3125e253424c81350c22108c26588710e2524c646488cb0d5604f4485894509f624c24a2c8c91f52242e374890a9283202c4388f76897312dc18b84b8897b1014007801f024e4ab425e49319e064aaa496c53516e122fe494907d117d23ee47d8f44925740fc47dc4df1ecd0cfe331873f0d220cfc419488d8c361cdc44648cb919623240a78f93123123e620484a10a66479a468c52b1cd9232e49c88cb11a225047a7891891a313e45a88ef10dd224cc2b485630e16186c48c893d121623ec1db87530c161ccc7fc8e3f0756237a465cb7b127122b6305869708ed226e1e786e3081212849708526912b0b047ab487b82ee449a374cb770dd224e23fac6d5206d1ba63fa8b770dd221ec1b2873d0e6e225445e88f9117d225639b8365112a23e44a048958e6e1cf444e894d1e9e472243dc72f09f6486c7da88ad0e7a2342374c8b512661fd444a85690ac61ba4465861b10f6250c4a28751166921ee46586e912661fd444a8b77113621ec2778365080a128400f801b240214c4461865d23ee25346ca817d0c1644fc1a988a31201232e37489330fea22545bb889b10f60d947a788f923911ba649987f5112a2ddc44d887b0dd23d3c9b0819511951ba636986eb10f60d9420285690ada1ba449b92010a6219749fe8ee310ba218c78f8825206e394c48188a3877a3f7244dd21b16ce24da43dc405113221ec90088c30cba227477186d310ba3c7c81b936111412256451889511363f6445a489b916a24f400784a7003e228c09487f516ee0d9449985690ac61d4447c861b167a2236954892b021e2284446889a925735246a785bf0c1624c247cc533119d228e3fa921b114624f2468c14f11a1228e3fa8933125623e445f88130212053c844813d114524ae33186d31dc6217478f9037128223e67a78f52919f48547eb48b9878a4012456c5191eda3cac81648a5867e48a23fad1ff0fe90cfe19f8f809137182c72347f596ee4aa448c8933080a003c00f892b0fea226c45284a720be4804093831705e622b48c4887b06b637c2456c19b080a22346b78e1b006e160c84a8412914b229444d8743115a066c44a48ada31221ec45e88b906b6198c9248fa0914b226c3a192a906ca14dc007801f0036005429986d70e8a4ff47e188cf115a462443d88a508463264470c1352601) (ReplayFast.packedGroup 6 0x1b8c36f86e10a4a145c1758393034a4fe4a0082cf200a281456086650a5e0fa41f68f9710c63a0441292d315750b3e1c3935b1b82375c1b38da3059e063c1429374859f28140cd896c834b145c9a181a485171d248b241a585fe1e843c4834907261b8c36f82eb06ea1b5c28e85171da2069425b8405051645848a2832b125e04042cb85b11e990a2e28b84b7080a0d241c386e3065637dc0d4866500aa2b420d2c5170dae1b7c17f87a11da21e241c986e305d60dd429286cd0cba41e434292550b0e06945038ad10a5e1cfc4548863104a4ae42758e81159106961c3900506920e1c195912b024e0694003803b03ba0a2c0fe41a58692375c0d28109096a0b3c2008dec8657375c1958d8285ff1e841c983750dc60bfc5038acf0dc61b3428b854526861cbc56884e71e150bfe3c483490dc61b7c17583870dae149428b818d027a04ac9a1868705fe375a3d0c3870a4a134c0c686e306ea0e4c27884e30d9a281c56781150e8220523c4c393070e1b8c5228ab70eee066c4dc47778a4a40121c9c6e307260e340cb8a4489931b8c36f84ff02823bb494d816086eb0dd426481970dae2bba3bac19715a51d7e39187171c2d1d6613782751b1d188e0cd897c859f0d246f58d091bae34bc1c882cf024e008c020803b19da32d4044804d0eb113261ba86e30dae14942648623031a04f40cd89d68c471b5c37185170e32066c7da89d689930dd437186df0a4a414c17586d70a2e1324166875f0e32063409e86228ebf3ed4311c19b138d132629290530dae145c0cd84c9138e16d609e8fb50b531c640c644c98dc21b5c37186cd0a2e0d241c48f691bb61f9438c872307b21f5c6ef832d09423ed44d244a184f609c468393751b410dd637186d70dbe296c1ba82eb04d229321bac6d70a2e0dd49a18a7e86eb0d5c3a18df90dae0f9c29287191e52122450a42db8e5e1222150c07f057e07f214bca1b127e065c5464269869208161668dd6839704ac84541b38992475458a41558dd6215208bc29726e100fe0e58117007e31b40d584a30942135426b82050bc20b6c0aa83190d9616d42d4415585b6045c0aa8c930c5e32420aac11702aa09a4645415585e6072c0aa82a106ea06cc3d187c5055a370415a45a98ae2163419142db840a33940e582db0b0a0c8c2a8c4a3093e46fa102c11704090dd60e58c5c863b4acc16dc6fb06450a860e5803f18da088c51385e11db2072c08b823118ca18bc630425b80a21d7a105c235190d072e08b81cb040b321c3148c8a839700fc1208c6c822f31dc08b803f18da179c0d584a30942072c0df85708397168c08b803f18da179c99082da822f00fc63681ab055a029408b82230646095418e85990b5e072c18c803f18da0bcc1b88205234e3172102c7a10f5e31a464082612369072e156803f18da06ac1918117014a095418e85af0b32088c179862318ba469c3d087af189e4d7c6344117807e31b42f381ab055a0c64191811705ba1fe40fa84a30942429208bc4a3094a135c26c916905e20a5414c8344807f315c0528117007e089c0ff82ad05e60814191824b18ba26448d387a10f6e323c0e58c870bb6163437d85fc8397089c0458b41238a227412d81ca840b06e408b831318ee089c0ff849f09ae13346468dbd190612a43dd86c7190a1ab459441cb990231a41508c4e82ab00bc0168c50815b1e9c3bb80ac822f045c638403f822e089c045803f18e6081462a403f8396082c1898227011607fc24f8c69191632343ba8375190a312c0aa803f1905072e113808b039631446328205805a28720e5c20b05e6045c0e58227011631cc2d48c588397089c01781cb0f4206ca0e5c2270116128c25287af0f6e3744635825921da08142a683652702072a105cc57022e31c4179820b0aa2089c0458c8b18ba16a68e78dd08aa30c4c646420b83fe127c3ba820b190a055474f8c828417045c3ba802d044e022c1798a1d041510462168410841706a4113808b094612846328c97234e16a43d087b70416173c2e985710b0a326a105c20b04120d9412d85508eeb18bc645455189461294639926f1925045e62b8117005e089c04582f3234e1efc3d3431d8946128484c411798ba1ef408b82cb034e128c250831d191616542d7857103c6176c16dcc850c72321a08bcc77044e022c17982db04b2314c016888702a605fc3ba8789022d0b6e63b82cb09ae13641a187bd18d20b6c193822703fe0ab40528c5704a205fc50c42db864e069c17984a30942164464585db0ae216644c687ad0f961ee4876855105b603f462b498d864e072a3dec08b044e37443de8777131928766e887bf0f79263662b802d110d1efe3bb88868f7705540f68c6e82c712a462b4155943a31b411380310116078c0aa8c7d18ce2d0475280ac82ab31b40f781b91896089c24f84d9099a1eec08484a902aa058c4c647bb98da162c0f18c4b0afe00c420081a7094612843df85a30ae2173c63482270116013c12c90ed21821eec3ae876903920d3c0354a1d98da089c0f7857f0802022c0d3849f09b2133441181e3037231243df81090952058c0a9898c8f7f078c63682270116322c2ea8dd10f7e31fc6218c45062228743278c4698ff089c045837518d131266248c7f06ea319a6e8c25f236136f624f8e9e9b2b136426681649ab316749af48238b46)) (q (ReplayFast.packedGroup 6 0x1a142c68374865b07fc19683671c2a1a1492a858d1ad20dd612991ed162d0cb66f0868524aa45ec4a28b1684e7459439784f50a860e4c94d816f1d0212542d485b506ea376c6ef8d5f065a0db40ff827312161c8495f8cea8e4307fc052822b25f64ee2196c52f0fc22174196437586ea0b342448ab88b6b495494b45a982822cb41a344c987f61b5c088816705b606942c0852f0a4a145c7da872f0e323cd48028867102e3034421801515b90fee0d285250a2e2e7c1fd8fb4894304f49bf8ffa87f71c64802801515550dd65cf82cd17910cb6606873d26390b6ea008167022214bc0d286e30d9a145c16d8beb171e199439e86f110ce218c40b882510862fa41968ac70dc62fac27886e30a4a145c2a290530e322ee48028e5313950cb65f58195002a272a16dc2db0dc6044428b8f4f0f422aa40ca89aa85b7059c08885170f4214bc37186cd05b6199439e86f110ce205c421832d1e9e4d84567432d8dc606549b089d285b71b8c4ea8f4f032a2b42088c2db0222145c3a68fb5065a4d0c4b0432d82ce1cf416d874d0a2e3ed4088895502ce1b8c4ac8f4f129e395c4ab9247077e199435586d726c21a1c72083a3030a254c7e08d1885b704440b381a50dc614945288a3912b60cb453183750e320fec5238e5705b50fee0d2837507f61c640888eed12b50fee1ba87190e2a069451c832d0dc604444ad86d70dbe145c175929b07261ac4343814109f63f8c9d881e106890cb61968375834a04449cf895a865b0694088895b14721b8c52885250e320cb437186df09920baa196ceed148e43f416dd005141108163a586df0dae3d741c6898a822350040b381a50dbe1b5c3718111146e28e451f874d1e9e280c10286a7077e49b40e98a21074645943438a3d0cc6447a102c111034a28e43a68a3f02ce1b5c51a835326c228f433186870e7a382a001c7610005044636b82050d0e0534095816705b60d643328d31022229ba16dc6d7040a1a1c0a68a7d12620dd2102d361034a1b7c36b86e30a2e298c5288359065a13c425a929b040a4e5c50482db0a8908161028a46865b053409586b102222982167c3590222199c698416782ce1b5c16781a5246a2992167c6d702ce1b8c52d81a514ca0b3c28b8719077e0f0c1e28a4d14622854a008a7f0fb202ec2a3849514f1059e292875f0b6a22e43af85b5027a14942d482cf034a1b5c3718bed0ebe16d409e83fb0dbe1b84366851d24d60bac5e582cd1bbe1ddc1c3872107b2059c5ad84a10fca36043eb8063065a13fc1a68c1c8eef16d43bb875e8b6b1d7c28b8fb50ebe1b5c0d287a70b6a145c3a4801518391e9e36b851715c21e863a68fb48f1316242c384b68ebf1e841fd874d248e1e243af82cf0dae145c9a1936102561a1c3d383590f770d2c5ef47a7821a06545798d308f431e243af81a50dae065457047898ebe0b3c0d28f4f0dae1b8c5f686df0a4a414c1758bcb266e08123afc3fb059e069436b89e30ebe3d3c4be475f8dae1b8c4eb86cd0a2e1d3492389c70faa4d0c4fd43fb8a2e1b5c38b83fb1f6a27c2391c19515a50fee38b916507f510562aa851d0a2e451425b80130202105484643fb8e2e145c0a6812b059e043439181a50dae4d0c1fd86b18d0e160469f42cf834a1b5c5d082cf1e9e2aca167c6d714820b3c36b81a5174216d63a6939e859f06544da41a5834a0b3c28b86b126861b5c292905317162ecc1a886e317260e241f389110b690b3e29282cf0d621d7c38c90048ebf4e7c16746b187ce069448e42cf8d621b8c0d2875f0e7e4b7c2da82cf071228dc0cd89aa859f1b8c0d286b10ebe1cfc96f86ab0b6a4b7436f82eb0dc214941678b828ebf069428b875f268628fa3afc517268606940cd89b28d6314948299401034a1ac451f93bb14051ac60d2891480c716c4031438d8d3613e47d685870d910dd6253812b1a7e045488e41a5834a0dd41c6873f06ae16d63588dea871b1b8c1ba81a528020e342da86df0a4a414c1758a5904d2292a2dac6e30dbe149482982eb0a2e1d7c2da83e71c9e375c0cd89d5059a27123afc52f0d9a1cfc1ab88a910d21fdc1fa82ad1b821ac638c8df8871b50040d283750d9a0e3429781970ebe1cfc1ab86651152219c4318817104a210c358819b0f1225e49748e7e8f13145c7da87191bd51d7ea00838d07db065c576438da8020dd41c687190d9a145c7da916507da4eec0cc896087db284c4a78a110e7e2dca1c6d401034a0dd436b86df0a2e0e34509873f0cca1d7c70a8e130d0e1a14278930b0b0e38443128e0e871b4eec538432b9f06057a0d2c517268614940d2905306ea1b8c1958a0d071a4eec52c432b832e0dd437183ed0a4a0694829832b033614bc4bd896f0e7e0d5c3328f9710c6209430286b1092e39fa1f6c525034a414c19583750dae1b8c28b812b07da1e249a1868687db0fb40cd8979071a274a3c4c6691a7e04540888959071a253a25ac4f11da10fb652b838d14210cae0d2838706ea1b8c19584c907da4eec0cb8a5887db0e1c0d284c90656149482983750dc6281c297852520a6050435386df0dae1b8c366851715a222a4433881710862b3c1c9929b06810cae29281a520a61b5c37186df0a2e0e34195929b1e4e0e4c3438af307d237da1c9c4f51da10cae0d283871dd90bfe297816f1f323b8a0d2c38706ea) (ReplayFast.packedGroup 6 0x288494a82a126c2181424a849f0b6a07d432a85b10202049a2d8cb2d0b621aa232ac4f10a62288494a849f0ab2159c2d090750ff116d630292e909e214c41648f092412286451092950542125424f8ea30caa16d2150d2091e1213c4974908f14320a82284c5091ee50a86164904d20c601fc150813f03fa07ec9a485b485430b049748f09241214c450c89d326c2146c278906300fe04ec1508a21210e27dc75180b11f6d28868b19048943b1a444f589e709d616fc97b8940943314c4278907b0f12168250ac6cf1e2621bc78686f294231b3c3058bd9184a27bc34b842309da28267b985092095281e5418a0595f606544ff4a03940630fc3078b80940718345ba4655a402159c32a87f893ef418c833813b0242014a4e9c55d2562168237ac4f1229a4c2c2d04659858e0de61db83f885db13ec37a42e985da0ba47d8865906f1270e6998b029317220c8b34653931635b231dc6530d510c0e31d8dd91ac20c0c6f4463b8c76359c17e8e0a9373001c00880b4934336bc1358d02931b1b741c1498b9b5208946e249799b664b046e7495b880e1024241800e923b025448e4945812a087a118ccfd1aee08c46e7401980324742498cb3d126225141138cf6928b36b4498c2350452338a441c0171105247601c80b49223098c6be490b893e4f3a47ec00d003a04b2466c60d1b69230604a91d2917316fc7c2445f81a6117a454c667118521860e988888d47050443081d30d460d140828fee8dbf2cd436f48a382de225a44ec21926e2027c0c548978daa08041d28dfb2165221e1d083ad15511b0e01e81ef21ce1b0a36fc6df110e08dc6aa488799ae08b46704885910a2cc41d08b2e910b0e941d58b829107002c05a488185ea379a434c595214120562aa8e708ff30fec9a890fe829f053c7b147e79e36050499f8e9a8fb3459409647d58cca1b3c30691930a5e39123e2c6cf1c8a484a3dfc39d1e651ef66f58d690f7a0c0c1808e151d9a34d23decdeb1ad20bd46ed47a782de41da3bbd0050a323ed23b0c69b015a1c9a3afc25504960ffc2c685e11699196e3a480ad0d490b8e171865a8e97150c2a384f90ea91c661a68fda85b74bc416d88a30e321c8616487168e3313ec97882db00fe416c1ed43a982de4e4216dc2db07f22d5416d8dc0874713ec82d42db89f60b6c802934d0a320e8a16dc2c515fa0b2497883a90e323bc416d4719858a180470885f516dd1c5e3a683fe8e2b001c16481bd12a11bd609e815e8dc3288c80246df966a35746ce822b19d11ac659683428cdb40e4560838915a118ee17a82f91af5178e095890d063505ee10e85eb043605ec29343a9872e242c2f1839d07522b1a2f1d31f157116ce7268eda8b43480474992cc8ac701ac2d991b8899308ac62e44158aaa472a1d1c0e70a850cbe336865a865b009495a42ff8a66489216dcb6d16aa158c54f4167a156150a088c49524b902b628b9343034a0bfc0569361025502b619781a51e9e1d3435880ad07860bfc088816705b61b7c36b86e30a2e12d419683a30cca49040ca89f68747145c25a86870746043469f43a393ee25e472b933d032a270a197c6b105fe04440b386d7094e19a408a812b28021a1c69f432d89a23be2102c6df0dc23ce489b40ad834a02b410283bf2785081617f80ad034a044410288831e9e0cb2102c2ff015a42ec0d3855d035a0694088816705b61b7c36b8205094e09ce34582fa840b0814397827326c2225a139c1ad021a34a48b288fc840b05bc2978205021a069c0d6874d1bc63472102c881110a225c1ce85a1272102b617f84c902561ac40d282db0222059c28b8415040a065405689c31cae4d0c4fb40ad8a2e04540568ffd04e62712056c1150cd21b340564205832a0efc36b874d040a1a1c1978115134227dc1d18665223d0cbe19789a113ee0e8c3328d44865f19a41978d5107461cf44d1441585fe132435881a502220b6c0b384150bc63d3c102897912f6045413945e3834a105417f84c902561ac437a811102ce1b7c36b810d0e9a3d3c102924715e61a1c6a88d270e7a18ec31f88cd1a96351c2c285e2882b0bfc264812b0d62069408882db0dc61b7c17586d71e9e500420a46b1834a3d3c17f81a50222059c28b87170d621cf438a471785fe069416d811102ce1d3428b89af032a4d0c8b28ab11fb22aba358c1950d611c567fe89b28deb0b240d246b18e7a4d0c55845a989e245122bec1a903560a9a264d361034910563438af3082a25ec4bc87d112d910560868d2d1a620d64894432d832a2302186d2491dc50bfe28b87a1034902b60b7852f059a0e7c1b487e50fce1f843e787950f3a2174186818126d61bd40178237011202b42be42738e7a4ed20d2d401034a2e6413986d70222069436f851709920bfc32e85811d020cb490091650c0a13c4024841b0e2a125420a44c984e604440d286df0dae1b8c28b929b06590bfe13986d70222069436f851705fe0cb438c8375a2ca04aa17fc2730222069436f86d70a2e0cb409582ff22c90cb625a86b1022a04344ef42ff84e60fec09581090dae1b8c088816705b6069436f86e10a2e1cbc17f80a5065a13c474085b506ea08842f482bb04aa4c2c2fd43fb80124092139c6d70dc604440b382db034a1b7c29286cd0a3a145c1fd84c922ca1c5c38a8719200a09ca1bacdb11aae))) (q (q (ReplayFast.packedGroup 6 0x12644f8899d137e27ac449888f13ce1b4c7d09077056214dc272842310ba219c43282d51012207c40b884108ea118c23284ab0c9602e420685ba94fb27c44f38fa11fca3b92537c5670c3d06ee0dd807912a129960cd819712e919de33b8fac8a431d2430c81110a42419206cc0d501b20082530c4fb07ae3e248299045269a3a0428f848123c5295e0dc906700fe426c03d81192472421a41cc20f057e041c41c4a51891e3cb251ec5330e8a151a51ac7af1d11289e29b869306a616fc2478f6108462134470880922b128462df91bc93ef125407b49ed863a0932286c50d01ed24de77f90a2919306e446449358a42148c7344897892a4efa43dc74d07720ff2360c5650ad6187a279c69b0d8213ca41fc041121920e60dc909b25fd1fe629786651bfd1fa634b8a088fcf0ecc3f347a182124c3a3c6c3bd07f11e268e189408c8b123c322476394464d3232ac3bd278619523afc16f0a5e1562387d24d21451b7e3a983fe8d1b4e8c4374673a37647949e640d3a256034c0c845b18d2e225a2d2c56b0041156698d87e9273914a605d868c8a173c9c94093a48917122c0074419876a404a19dc69b0e590cd606d800e854310642948aeb0a1630cc49b8935066a1d343a48c0b18620cec4f684fb05423ea45eb8bf30712141c2ac433b88320cd43a6833a866b30d420c85a518161d4c61886910e5e14a45758a6f066a2f5c0a48f2b077a3c0c0c8816917e616c45b5889721ea2c722d8c529019a2baa19acc350a522bac19a83a107562fcc7fc8b6a866b16c44f6813508321694605875318620d4c2858c33186a40ac5d484ef0d221b3c397870f10d621bc43885b71e1a1f5c98c8335163a071416192568b63142c619852f083216946058c350d9e1cbc2948aeb126e24d427d82a1027a48745eb8bf302de3bf41d0886f0f223dec786836b26321bcc02a816103fe2c742f683f702124c3c12845a58a1610641f38a6f033627b43aa8529127e2baa20cc41913da0cec20c89ed0a522bac2858c331e9e30d439985a527a615242a38c3109a613dc28c8f5918463cac5f985bf218e2f5a2d2c52915d616945b58a23019a43c22d2c52915d63d3c61a82570c1a16942d8921f0c4116c62948aeb21e20ef45eb850b18663d3c61a8733083227b4704835302a6055c6188d4f199e3ff401d851921ca04a22d2c52915d6142c6198f4f186a1ccc3068257278e10644f68e0902ae039466744198a522bac2858c331f6a04f49c585190316063420c8f4f0dc20f0461a93c70c1a1ccc71a44198a522bac7da8519027a062c05b938b091a13ec2858c33126e24d46058741243e441c9c180cd01ce30b4611815f16d6108c307841905621d8c6e9843b196114a62d885a5181619cc4f684fb0a76142c61986df18621d7c61a87a10e9a145c2948549220e3b74246849518462f5c61681390f1220fc43191ef163a17d498d864524b22fca3c4cc23084630c434985bf09d620142658fbd193201a435282c927e51d7e53786df0b621694605867313da13ec2858c330ebe41345eb475f82d61b3c6188937126a04e478983ad10de21c443a8f0d104a1e7498c8187163a02dc9bc8c2309d64c245d4906300fe4f6c885813f24711b7e2d291fd181516c62d28c0b0b6247f461845b18a161cf4619450b8dbe2bac2d28c0b0ea216c44f681330ebe30d429c8533222a3ff47ff8c2d1ec630c4611860b091e108c27186910e6e250426585098a16142236fc6df0f1216c44f6835b06a6302c6ea8bd68f131d7c61a87370d221e222d8c75f186a486c60585b117ae16945758fbf0e9e30c41a8872f0d2e1e26299921f1d0230b4611915112811d7e7e389ed0ebe0cee19d8c0a8ebf3f1c4f68f4f15d619ce0ca8a6e8b6316c44f686730dbf3bc461846738e7214cc277835b03322bac9ee8e811e062dac6118bf30b7e48822d8c5b1054324d449b8655181613ec0a0805516260f5c5b58c35054230cc2998ef10a8630c42468f2d1f0e308a32ac4fb20da20e401d9216854319541508b6a8cab4f742d842a186760a844f6433b83320cec57542a18562183415085b195d616960cb8a6e867729bc0cd8b0b13d90a8639a86cf05421c3443b8fd30e6a1b3c150870d10de3c347bd84fb126e24d419d85a517e63c0c5eb8fa706922ea22d2c4fb126e24d42a1852914de3cd49cd82f90ab33e9c5d4433b89f624dc49a938485430e1c1c78ee717e504c629993d4823b38a46b7823719e9015e472837280930a8429893610a36181424a8f0909e24ba424f82c9254e0cec2da81310b4a4b342d08049023a15542ab85590f1207f4075913300ae480c84e930b23d620e4904860104361b7ca024057859207d438485b100ae05d488d45a58b6a1a04949928682634ba42788531067616d478482c9254e0a849b0851b0c0a125424691650e5e482424f905f24020424092865d0ce64a1c1fc806901d603941c3875f0c02463c590845d0caa1694098805710f6288c3c685bf16562844592478d94361fe44c98b2716562c341a9878c8ff31b3c306870d10de3c347718b0e8b4b16c42d281f48cab20e4a0245b59d4612e219dc65525d213c41648f09241228643028495093e16d40fa87f9165a0cec1fc47f98caa4ba478492090a62286427882c914424a541508145024d195697484f10a620b2478492091432) (ReplayFast.packedGroup 6 0x4f49d6924b013a11e4234855f0ace1aa4270805b200212ba134c31f0cf60fb423d819b0cb609a409e8b6725d23c944e9884a84d327544d9914904d119ee1f39165063e1d540cb8531093e1854576465b88f60c7c5ec461582ee48421f6c31f07d91726233885489170f5c0a48e81208a12040c8447b863e4bc422f446d8cfe48047b881250a661d149a98fff212510260a083d301a5093e89c9163049d0cae09e8f250655101e2038409091508161028614863f065c0cd8063063e11b449f84df1de211ec57744df89f2413223dc53126862bc497484f9157a196c42b865d09be17242d0446d80c60a8218fc2a112ea11b418f90330d3e052473e85312686181423d91650e5e127c77884f9243e4ba459689f313e21b3c4ce89cf05620e6430690a302de372c43780e71ef6344c3ac836a863f11b477891650e5e14c49a189f313e214bc4e787c7063d11b633d8ff91e0614c49a189f3133a26fc23689ae8cf73fe433d92cd024a480478186050a6213e497485b520861684363855509be1c24073920c8e3b0b1482e46b3819a0f6415f818f0a322162358c52f0f4d1a9629892cd0b52451c08083428ce7020c42d45b189fe19ec0918b6502ba3fbc2d8466d87be3702177cf832109035609e853124961814512849f09f21a7c5b191bb1e4e400c73e811b01aa1124596805b05de0d0a32dc52f1e2117be751824e8b63462c36345a5893e4c2c75744af827a3c940bb86dd095e4dfc29385a508d10b4628d82d080c7065c0318aed161616c20e3c1c70a8516ee3aa8fb50a32405a2d8c19b00c627ba2a6cf1f20210b4609e84fb05a223f40b040c98192047a176c00f2269047e09e8f25243e003c08f42d189f604f406692ec823f3e0c010811f05d9035609e80d501b20b44010452989ca42d2031cef100c512be06793ac88db0e6439d82b108d90b6e09e84ff24160b6c0b990d488db21b41a48eee88cb01a482d4395852207ca19cc1091de50b461688852852f0adc944427f8372083c9f0406380c6129c14b827f072a119419c819715dd11961f3893f07be409c232877502de37046f582bf058a065c1f88aa3164216c45614465832e2bea1cac27f052e018c978846307ce24fc1ef8197072a0afc6e04339a43e0b6e09e84ff0d3e19cc79393a51fce129408286b084ff0a5c16d819b13e2066c4e78197033625d41c7846502de1cd4367853909f214b424c921f063e1a7c0a484af10360ac4306886f10e63dec786881d0f8221049cd8833059619744f583430d8e07142db827f08da192a18fc38f02de1cd436789bf135e0ce4788886f0cba1e447bd8f0d27360dac4819319059607fc2f6898903720b1412787a1063d12be9ee899c85b7018c359429780c60b6c27f904d05b6065c14b893f15dd11d624b85cb168d0a5e16d851b032e118c49f8297072b13fc3678735072a21bc7868833263219a455688c915190e5640d833915310a5e253807f057e4ddc1be813b20ce0a5c0969167008e03c40f9829d1b810a5e41c83950bea0a5a232c7350a5a19a478090b488c7065c72f8af08753125c22c4395857e20e414b8601056637221c5cf0312e90b6e0cb819b13e227cc4ba921f1ff218843678735133a206c158860d10de3c3498c8989058a372a0edc399072a265a089d0d3095d02e60ed81f480c7118c0cb80b900c62984576406381720e2c23a819708c63f1c5d5852d094e018c568924115ee14a433683a91581018e05c838b08ea118c7e38bab094e1a1c27d813d02c23cf4031872f08ca0fcc9c58fb50a32062c0738db91b9a0b3488b4063817211d42318fa507163f1c5d581150a5a018c08980b917b2118c7d2847505b60e2c27d813d02c23cf416682c51b71044e5fe890f177a2d4c16d81128a6f05bc9db45298e822bda232c74117f90e2e05c8463071629841f6438b88c63f1c1c5872f08c602e47da938b0a32119427d8d4288cb1d040cb8af6871711941c58463096313ec46442db85620b6a1c5c465017211d41c5819700c62b445488af70ebe2a82031c463027a2274231813d01720e2c3008b1f00c617d461b406389f638447198c871b5a1c7c38e8e2f00c60b6c1388d8c88eb118c05c8fa907d9119623180b91f4a0fb21c5c38b177a0e445a944638172117e0cd89ee881b123c294438b87160e245a2419387b2064c895800f08bd064e1ec819301b6137c0c8438d9d5217dc7ba42a39a0a3d1c6cc41a587b20aaa0a5c0130276423205cc0b9032e3bc434d874907ce052c0d287250ec2129c20682a3071a118a151c25705320a8c14f828d08ca1d0457744659b9e364468b8db30566014404693ef017a15343be87b90411118e3a484ff0d363eb4364865b1de24d74537868a888f158453743158c32003c79c414b881a0f9c34d874909fe1b247d6938b1f6a23dc24a85170a321c94352807f200605740b28315062e052c0f982bf07b639e41c1440d8e9213fc34d813d23424e2c7da851309c2111c81a430b9e9a419216ac1ff054d0b4628f818a838f14640c541138cd20e441a483f51f3e1fbc3f885f10bde1f4c3e6880f06160c3c2578ee509620b4401b8faf038e1ffa05cca6527a23bc43a4921f220e23dc1ec83d7033602e43a089f081731d2427c8549091a4d0c28b819b11ee0e1c4e7816f0e924194303852d1f5a197453e810b0226)) (q (ReplayFast.packedGroup 6 0x18c39f809d08c6051c1c583a709f62984222c33915950e9e04e8463028e0e2c0cd89750336018c0a483d7243e41147f981910c0e3a0405b89cf0a0e21744318809104a279c2d689eb098e18421c5c0630e7e198c273838b074e0e5c55e84450d260d4430a82b115350e9e27d80630a5a117c031873f17760e9c9da445f89f61cfc331869306a241441d3c1091ded0e2e031819b074e0ac41c543a7874e265a1c8c69306a218544e7438b8336018c4df873f0cc6139c3498351088a18541c88998828f118c04e819b024a051c1c58fa9070b201c55641478336018c39f86630a5a051c7d48abd0d260d44828818f8212419a0a3c73f0cc6139c0a3896912da0e441588444828f1b8c33184e707a205dc90f8385001e23ec4958f67031e44ac7f0847f028e223429e89bf08be0ab44c0923900f203e222fc73f088a0e444ce433986724ed2222c3510889032608380c8888b3a0c95c43a793321a4c1a88614824b065c031835700b604943a182a11f0a01842df8693074e066c22284fb0a661a4c7e38e81209a2f52222c533088a25fc4b987451ffd11162998e81137a3fc44f443a780c60c7c02d82a105e61a1c33383571bed0496031835700b61ce434880610541027602d82a080c314b408a93bc80b7065c2988e81024a018c1d384bb0ec201845568605091a016c5c8809d27ba2e947968b36813b018c78c8871104a1a4439c8b8525a22e92030c1970a623a0403187610e720d5c09284f10a621814246806102de17c478c88710d6e0272177d2f1157502769788bce80c3016c565860500c61d84348873906ae10fc385805b024a13c4298813d24964a54084811b258a146c03093dd169d018603186910e720d5c21f870b07ce027458c838707ce1c2c03186910e720d5c21f809d202e05a4066813d1e4a492c246806112124e12030c0630e721c2c1ab84eb0b7e1adc435850500c102761ee88dd114d018600780630e860d5c3f9879307ea060415680a521b20bba02dd2e9024a016c1d384bb122a065c031809d06ae016c030443f856223fc1cc8eee82bf182c325883d10123c7c7bb409d813a0e9c0318edf010902760cb85311d02018c092805b074e12ec22f876100c32b9427892c50c0a12343a185310d6e2504574405b874e1b7409284f10a62127c18f892d027a05dc7818ee7275a3ea492585270c0a11e404e8469093e157c2b585670d521384030805b261904960cd819712ea14c4740853109e20e9c245867f096e3dc4092860500c611b4775848d0f421d0c20585b5243e279c27585bf0eea3cb41a889cf1e3221c4402843f088a108c03489c102be267a3d0c3a7091619fc2988e6109e212dc7b881251d02424a236c3a709161e8423687a68f430e9c4228e5e891714c4740819b0f42122c3d0806306ae1ee4031873909e214c40cb860512e6123424a86b7128225da3dcc3a709e23d943d087a7832e25fa3d0c9af074e13c403183571ec61cbc3b089e70eeb1814246921f09e214c435b8f2d10e2250478c89d11ff2267a3b0c3a709e23d94231448b832e25aa1d3c063063e0f9c1d391650e5e1d8424587550912188e5308aee89171d848b2872f074e018c18f83e70eaa122431186a709e214c424f8149091613823b0c3a709e2413403193bb0cf645941d384f10a62127c18f83e702921d5424590ee8c2b14ac30a45f18daa17c2239c47324811b964ad913c81ab3c0c06a433f867e018a283c52b0a0d153e17b854e8da3139c58d414f8e8a053a34cc0291fd10b8e37282e2865f1a6419745518b0e1542256c52d09591a0601589008cb70114775431f8d560c7a00fc01f26d9185639f88a48c1314ac7a445f1874222da2d6c73d1459141e39f922888e71aac57a43a7a2ca1cbc03183e70b5a122457785ad07ce018c8b2872f09122af423985ad074e0f9c03191650e5e122456583890a0e48b455644738b5a0f9c03191650e5e11ca2d6c53109e2018c35585ad16ce04f492592e91e4a366c091811b13a6014a2d6c0630b5a0d441ad89be8b5b0f9c8b280630d561d541d3819b137e066c3028495001e4ba48b2872f091a14c42788063139e16b435b89e68b5b0e243f983f505622244359899c874f0e9c2f8814122ca1814278849f00c61aac1f38755117e4b6c8f185ad00b605922f8c06322ca1cbc1d38f0307ce11ce244867a874f4594397806307ce0e9c1a8835b08e6122422f922d12d911ce35583e722ca14c424f8614874f14c403183e7074e196c239801515dd11ce1d3865b22ca1cbc03183e70912188a1d3c0632776196c55e8681258a4ba4031865b0d26423c9748063277645943978605091a1aac50c8ae50a6213c403186b71016218c03185bf09d614bc1b288c715d22ab42118665074e1fe475984731f921b4454686290c1e18242f88849153d1a0632d8063277619ee0cd89748cb74594298849f00c61aac1f386158c2a1d521c9c657072511ee1cc838f1331117e1a88357154d0fb62978ee91dc62b52134cecb1f6d057e0e982bf03ed018e03182a104d218140cb853109e20c7c57683ed027a3e8c091815f0d024a4c82f43ed863e117a134c31f17560c7c0cd91650e5e196c27882691eca11ec1f6867b0e4a04f45fa92ab0c0a1f8c4a493848e4b27544d987e313f919ee2788f650c0a14c424f86dd16e205dc29389ef1dce) (ReplayFast.packedGroup 6 0x35400f91a515522acc54b8ab515620e940cb40d580b62e3c5558ba117462ccc1d280d5173e049495e8580825f04bc00f91a515e205d457b8aa3067e2b4a0bad1a515da14bc90b8109037a0c7a00fc141077a19545b18b67003d04be0a084fb00b604bc5638a9d15c22b8c1f083a503fe2b7c9d5869f05960d143de86b103c63fb2097c05b025e03540ba8bed183a2d6c36a83a5242621bc4078843257a30620bac0d5025e05d412740d5a3ca46ec06a82da849f016c5ac8beb074a076c95e8c1683b742d428184c30a9a21720bac6ab03fe0e1c0a2412f80b630845f792bb02ea307c06a8c1b1e1613940978c0682eb016c61086ab010a219c40b8843257a306a06cc2bb00b603644d6896b132a26ac4db89b51e560e9428c81731ffa26cc0ed824f0249036615d814701b225f44bf896912de1f544bd8f5d0cba24dc1f640d99e5605241de851902ea05cc0c88ffd068203644eb89a513f60cfe36a83a5067e484a06ccffd0a5e03644ea89a3214621bc7868ee90a06093e32e85a9054103662978ffd0cca3ba442e88671e3e205c4798843054213c425e85a922c249d4110860d13321fd4161899f01b2489437a824e86833cac28c8ffd02920ef40c8817313fe228444f89d913fa0214433881710860a8427885a91d2a0b0c444834100be1ae4510883a8577072c1d990f483973c0c04ec05b15b1023e047809d05762c2c1f281cb070a0dbc78a8ac086df2c2c0e583850ca22ab43f1836f15a50e16328819715862acc3f181ff15a5072e57d8ac5154a2ad456a852f21be05bc9c886650cd2072c57c436f8fc614bc1b79061054221bc3348c9486df3c245fa433f90de203c0248843054102665d7833f187604f4297836f054219a45fc816f059a41dc1c3839d200a4d3446f8b7f11ce02621b7cf0918710cfe349833580c20c7e02482a08577023c15d42ef92da25fc4b587e312dd0aee3e389ae84130e940ffc6650249076e4d5841d1369072e78482a0813b016c04e81cb15722b1c57187e31555072e27d83dd00b64d34802851902d2148c0b9854305d24f1c0e581db0c1a384c1d283ab1771076e59f8b4b0be22cca0e5c3dd16ba2e8c5e687bf17dd027602d89cb135a26ec3f189e4811f0274047921d16222bb45788aef032e2a7c1d58abc832f04943328aac811f027432c808f12f625ac3a98f0902cb072c150409d80b62b6402d81471dce4eb41c3921f181e14bc60886cf02ca21bc7868ee90de619742f6809d173219a415041658d9e4184386860d167d057e02d8c10828f016c4ed41258a5e1f12083c05b24862e8c5e68c1b00c30d34030409d893e14c430293e725d2015c07380e10bdd023e4be896d12fe25ac4b4852f0cca0eac7229060810b14bc7cb405b832e016a031c52d0541016e04e853300b6018c04285390e72057c15084990a5a07fc27d81071d02150c24a8acb02de1b5478c838f10de3dec40e836b06de100c2ec808f03b60fbc1a882ef063e0492083c1ff09f602140af80630e7202742998543091a3a0424a810706a20fbc1778147024b4bc455f4107810a1c2c28d81ff024a0274299815f155a041c36e84fb041201fc15f807b26ee059478e90868413018c042815f0d221ce421f8a9e83ff021433d815f9616057a0edcf1910ee1fdc4388825071e139c34887390d6a10fc84f92270b7a16e432f88350411066e1e993c30191057e0cd815f013a14cc74089e682bf018c3488739243e066c0ed815f27ba07fc7b0835107de0c7c4e041ff909a209478f89411e3227420afc0630b7e02740cd81db243e016c15084e70d221ce4375812508f607fc15d816f0daa3c647b086af10de0d441f7865d1ef6057c1b4836b05960c7c4cf82010b910c7e247814683b7487c34887391ff23c0c0ed82bb1ec20d441f789971382123c87042bb8d2221344128f1f128223fc4cf41ff93a229444cc415fa43e26c44d4848f27ba3cb44ca41478b7e057a042c09d00c6051c7e38084828f19ec031831f013a14cc7408e5f0e8a32dc0cd81470b7e279a0a3c7431c5903269a6833500a902760cb80c9013a2bba0a2cf89115d027604e8147028a0f9c18f870b0b7506f627386630225051e09280c9028a13ec0a38aa311c62cec46f8fa6828f0514064809d0e16018c18f83e70eaa4e2c8838147091a3cb4573414789f6049490f800f175a24ec7d34145828e0326031809d00b60a8419f83e91efd02760cb81bd028a0c7c1f3809d15de3e942dd409d837a051409282bb0c46051406481bd013a018c273838515460e5c56182b10e860d440ff83f4823f046408f4385961606f215dc4fb15f6252c4a68fa7176d03260cb81bd028a03249eb8aee819304940a281bd01923c0c57d8807156503260de8145024a0f9c0648fa915dd07fe34987f3104a1ad47b085b715ce01fc74c40c995f6252c5db80c9201906f60a28147833627c20a2c19700c61cfc04e8125028e118c0a284fb037a07fc1c2844483ff1a9c1ea814120e613ec8f48b12837b018c39f86630a5a04947d28abd0d260d4430488bd20a218540848acb081617b41e785f5155a2a3415d91df246105162318147013a066c031812507160f549ee896b10fe21f482a896f02de1b4c283885d0fc234540e982bf028a0cf4165836d03fe0a940629135226606f4964438b92ea3fe41c889be828f))))) (q (q (q (ReplayFast.packedGroup 6 0x43e20cdcbb5171a4dcc1a98f9d063d036e06d8b210396066c0ffc3bd1f123a020e5c10d029a066c1de8f0303960124150812b03b62ff490f93dd187a18845be860b16bd076e3488db6839731046158359009222e4150419b829a051402482a102561a1c1678659020d05166208be121e60cd2083cbdf0fc62ff206dc14d01af0124150812b2105026600180d70131032624780c881af016c56c805b01ae2e62064c4ed0d2e032206bc05b01ae303c0af86cf16e60a8206bc0d700b6303a06bc53101ae3a040af80db243e016c60440db8c0a123434f81490d9e14bc24f84f9029a11ac8488b2d10ba1bc432e86a481af057c29880d59d02016c601921f00b618142468c0901a713b4367805b0c16108c3f48bc48193182c2118a088133000c02d814d257a0a8409585810d0e043c69f400380063bc4375885501320354064805b24362b62064d21b0dd6215402d8e6b010a0a840648beb183e2e7c3f1819b1791032637588551cd6486c064819b2436016c5cc86910a5a016c08a88430cce018440888c317723c7c2df87f501b5032602d892712522c4c0834085a436016c042892117d6247c60f8b9f01920aea042c13d0a66492c90d805b1286021406b814501a6036c3f18b9b05fe2e5a06dcbc705fe2f0a06bc13d2496016c16d846b001e0f4c9e18408810b04f492584fb0a8612340cb805b1732016c04280d387a6488c89580db01ae003c48d8660810b1a44955834101a60e1c0e5816f0daa3d6c43788711ef6209404283688397016c5f241978d22182c0cb84230a11035690d805b01aa2aac90d805b15c62b7c34881cb15ba14b408a866700c2230c55c85bf02823e1c56b41cb80b6486c56f84fb0a66150c24681cb092a2b6a0e5ca9d15c6183427d846b0c4232240cb92e915ad065e34885390b7e2504211906e825f16fc46140d5a436016c06a8c0c81b3016c60640d581aa14cc90d805b01b204ba0a2cbe705fe2f8a097c05b2625036627d8543091a036490f800f12364e1206cc5bf09d62504211880508ca110a06ad21b128502660a3808f8ea247ba042c4eb1ec216fc17c86ae80070214590805b162e023c12b80030ea604bc8b28fb50a321174370814480072c8404c845d085a000c5488a8501b22a52001c05b162e4f5c00f82bd0005026602d8b17131e264c4b389830782117489584eb0e32261478180d4811f0214590805b162e2bf40478753025e459422e81450542487404c860109ca38cc85a915a828b2a1454a8529151d04be02d8b171326260c784845d0a520a82047cb21011e04bc0a28a91150a2a540d981fe828b016c58b845d1642007c0a282a109ca026485a8b05110a107457f409980b62c5c00f80991619051602d8049162d04be4c78987132608244c1408f80b62c5c047921d08ba2a445428a95085a036627586910d9e287c3fc408f931e264c4b3898303fe3c0c1d58984810b021404740d587822182064c3d3027a3e249258408810b032406c808501aa0ae43a9867481ab1a7c02d93dd12e22b1c5558ae115c6050406a8add03b60e1c28540d58282016c563869f09f239f421090031e4e18140348449091a2b5c35191d7070e0b2c766939b24021b1c3f2840b0b6e20142204085a38e016c06a8971158e2aac5708adf09f602144338817108604ba06ac05b01aa24944918b1313c503561e9814500b6272c4d689e1010a219c40b884301a9036606483c701b2072c15c849081b303249aa83c700b63c0c5558ae115c62b7c36786910cca05d442e8f1f08ee181c15b81d324b5032612b80d9067e0ae416a80030ea63c241fe806305420e1c51180c9155a065c56181db156d065e3f18ad30d9e19a485f906081932b5457d8ac50a6e2ad2001c00301920c245538ab11566221c0cb430986122b0c5608ab70d9e1a44042885d10ce3c7c40b8843054214c48208abf244a2aec27585bf0ff10c2634b87e315a62b4429786cf0cca018438c86f1054213ac42e853115923c7c9128acd08ed000e12b80c915aa2bec56288d311aa2ad457c816f0da60b34042852f069a1a4c332885d10c6217c18687d30fc2126c3e784c1098a12fc1b683090666175c2bc859d0005032612b87630782036c90c80c885df19a43338c4085ab0bbc1e0849107220b541c7852f0d9e0e2c15084e71ede42d442e89a9218626aa1c8c72513890e3e4eb89c70fc626d21c5c3c1225614c42d4865d0b4e1b3c0ba885d1e3e11dc303838f07223bf41c589aa8723271482089c0871f0f0488280db22a50e2e39287e30e3213ac82089cd244a274216ac3c1225627fc4e489d9136e27f4297816f0da60b348688061069a021442f82a110ba131427585310b521f4c3f0833313d241e493a836d038a489430d82d4867f036419f815e870b016c5cc436f8cd205d21a0c05b120a23d43f188ea849f016c5f6824f17410cfe02d82db85d20b6c5cc42e980b62f1216dc05b0fc62f9215dc7e31791093e3f18bca82eb14bc77440d981b24d549eb809c825f257c56e40d9841e036449a83b522860dec097896d12fe1a5c7fe896b12da25ec8a48061054104be89282e881b3016c4dd89e3135a27944b8852f0d9e0f347fb912b016e036c4ee812f13be19a406c8ee8825f14bc29886050b52123432e8ee920b2217206cceff1159035695e89de811f023c15d80d9025e) (q (ReplayFast.packedGroup 6 0x44e1118931231e4ca436e85e8820f33b46b1822b1b45036e278849f0a661bec98585a9020607fa06bcced01ab358c11b8df281334b3437d80d2810b007c04280990092072a04cc099010a007c0a6805b22ca04ac0898b9c8133021400f814d021a0dd46a040858006007c0a6808501321d4c024812b05421a1c0878d3f032a11cc90f80d50782404a06ac6211a7a2ce43318a028133016c5cc8085829a043404c80d5025602143a982a10d0e420469f82ef0cce065423983bd1e064f7469a8bfb074a2df206ac049010b016c042819515b1021604c822300b6057c9ee921f01090266086814d013204ac06a875305421a1c16790810f7634ba06ac14d013204ac086805b04460b44104409980920262069cd1b1a7608dc66940998a62057c069809901aa093a069c15f0a62016c0ca874b1d022b84246849515ae034c56d409982be088c02d921f1ff20216168860103761884717401f8132000c042801f243626bc3a8921b0a663bc490482a11ffe44544f786671439007e00f80d709f6041c3a98f0927a6036c246811526ba2eb4367931910ba3c7c0db8f79170d04569e9848d1e120a843a9816b01024d7408a81db112a280c6138bdb185e2dbc09c83ad21f5045685a836f09ca217478f8f79179d041e08380490542018c0ba8bac820f012415080630102041c61b92f1030d041e08a90b5037a1394612401f803e3bc400f921b020e26cc4b5869115163dac4d584d31146443c4ca4107803e1d4490d853324120a840958063022a3dac0988fff092a134c083910f12f639fc34888a8820f18846a7860d0c16267a00fc0d70092041c00f81171559007e1508687155a088c300915b243a007c71890c50d2e05145c983a11146288c70841458cc62eaa08bc2230c02045a083c049044618040a2810715de045e7fe85190ea6088c09e921d1e0e1c4c3bb818b13161b0c08b916c820f05141508aef243a007c083414584461804150811509f619a42fa81450ea6036c6a68e4b1c0e43a437f88811af105163438e3081af088c02480d70ea618040a28e3281af0a840958687135e088c300811501ae352c0a2c5f513e1035e33489f913f5021604c8003010a05140a380d685ab35c417a8ddc828f016c168814709be303c02d852f142a2f1215dc10522cd021604282bb028d0b462fa8c0e857724fc04e42098c0234ea042c05b15b2000c04c8147010a13ec10482a10a66150c02d851b092a0b440dd86211732045469e88fd27090826042805b0b021a1c3aa8e36810b13ec111805b093e14c4302848d04d24af428d92c525d2082409e80851e4a492c0dd8621016a366c08d84af113a0ae66b98cf9045636ba042d3d70109082656f8adb032e2b5a0ffcead0bfd0266001815f13e602645d78f090542486c0408c3b022a19a480c8c2881332ebc90d8049054230ec61c88431e0a218c99840038006065404c416589ea0e4c7a14099800602643758855011e051677880d780b6122460640998006026406b814502ca3c241508b111642117427290b51601076e5ed87e317ed0596001804925e205940ed4107830e041a0edcbad054230dc0c3c1150a5a1a440308667118602045e94165854214b40b281759756063c0de41658a5a045485a8669037a13940ba885d1e3e3de40408bd0828b02640a28f090ea605944d74145813205144da89b3130614bc367869100920a843438f6f09ce198c42e8dff024a3c7c1d788f3132a0ae43178dcc828b026402482a10d0e04ac08a908113f627e469f40d7975e000c04c80d716222c8a06dc1410d3e41b436293a11f95035e001809901ae012415081150d0e13ec06d921720da00ec0968105028a30ec61c93b517f105161d9892f07f2077c19e40db828a0a8408a8c391166139c407884f26122f7206bc09901ae27fa04cc05b1732026497881468133016c58b809902be051c607805b178a14bc0b581391ef20eb443788750f223c343ce8175030e0c1405b8181014a01fc97e409980b6057c0a38099075a2f1204cc05b181e016c5e2805b02723de434b886f10e23c343eb81750662197433482fd054214c496292e927ce30242d08ea30c1615542ab861b1ac9000e001809901b61d4490481cb829a072a06dc0990006016c06d8aab174614cc778921f1d022e7c5cd8b9709de1a4421185bf091e406c4a040db8132000c06d809d029a016c08681db181a016c0a6810d03b6250c1ac921f27ba18846fa81bb8c1a182c5ab40db813a14cc086814d00b606ec0ed81ff18ee34bc09583fb243e3a04302820901b61f6c5e24209a43e14cc36e81770a4e49dc472856719b626320ffc14d06b2393a0edc74f08a204ac6a041bb8a66016c5e6834b18f237e463a874f183e487c7408c15180e16fc21188e081b72ee45f58be717c6182c51340998006036c04c419b800e06ea06dc19b01b5072e150812b0225066e0a68f0902561d4c78482a10227043c6a040db81b6044c5588ab3156a14bc02482a1021e06f2089c0db02262bdc57d81db063d044e08680db029a14bc02482a102561a1c23984e902260b3c57c40db81b62eb406d819b03fe01241508bab021e14bc9b981bd24fe3e720cdc52f01b6066c78180490542043c0e581bd1755072e5da93b51729066e06d819b0d9e14bc02482a1093213a408781bd174e2e2490f8bb10846) (ReplayFast.packedGroup 6 0x2932328d1111e46432c1a98a4e873f0e7c4b145f9858e0fe4024846d23de0ed41d981b90962169c03e85510e12397495b85f88c971d348f7446d858e0ffc397874d08da18460018a3a88db1d34397818f010a29c20c7c00300920a8433382c707f20e1c343818f02560b3c2368691202214ac722418f80920a8416383f9070e053428192f122224de40c786108b6b171499545358a6a19c2227cfd12295112e5b086d084ff06e42da827f0e120a3c225844e85870b0c1ff86478e5e1d3404245d98bb2296a0e0c1b905860c8c30591750bc64c1c0e092a3219918ee939926323d5188e0a9895c872b06e42f181c100760e521cfc96112ca0e7c7914619948a29641a985ee873f253c4ac839f12ad171e0dc89ed051e4a922ddc6371b8d09fe38485cd256e16ea03ec1b9058609fc8f0807d0aa21c241da820f224224344f645518aaa20542f1920e84ff06e4161887b051e45cc2258951076a448441f827e8897171c27b844b00fa178c09485510c76040427046158cc622aa167c2cf150101d603a869c8c2318448088f2310de28fc535880f0cd23b92308c52b149e290c540834d0cd24142305c323020a0c6a1dfc3bf246918267918a74803f007c04245ff8dc63afc1c045f9a50a0c6a2f8c6d316e517be52c8a5b0da229722ecca83149a29043ed8962884f121424384271dc1042e39b886c81ff042c07f45d78d2616b2092c663024917260d68fb88b7b2ef45df8f231781001e003801300a516ee2ab91ea8b7306b42ae81a70ade1a0c18d45b58ac220548bb446989a21a8476843ab8c1a0eac6c98de4889f45cc4a8444587a223ec23493c0873b4a4c227432f86a6111214dc29b073907fe01281fe81b73c0c06d41278db20cba029c053024d052e252814a896b14c425a45ab85c61bdc36341c183820c8c020824a8b53285c02d8ae28b4f01e438a45a18fbe1daa2a6c5f5055e191a29bc69306a6432a00fc109003d018634980608a532b6460684890e7a303a291c743144d140e281895c8a1f125c9c544c380b6130c56c450b8e66303a284c6cf0daa296a263c4c714e5141e39b89428a0b297c9758a0c8a07486c53944ed94f2016c609439ba04e0e6a264c73b0fb5131e3a0873314cd04963988124898b16fc247878888cb198c23244c3832a276a23fc47f2769130602d8a748893112460644bf962e016c50d44bd97ca016c52944bb923212de02d88b4895f245c02d88b0813b0274506449b95ae016c50542cf94860b3c4b24491832a2be2245c463154511fe08493d888f70654561447997320d345e2447788da29fa21fc60f144d034e06989e0828b051421f445f8aae44ea0ddc1bb16910e6e1cd91b717990e6e1cd845e859f04ac16744738c1e2d52236ca41059e258a234d19f226111968fc8f8c88c71b54387445fa1ee2ae2228c05b1491112602d8a70888b1a4c77a419980b60662221ca570961110602d8a7283330664506443f8a563dba1fecebd03990dd61ba83fc881f35cc67f82751aad1026681822b19fd0fee1fd8c9e8807494c33c43fd9c4632f421d8e1887f732b41158ca687db178493386dd02f50f9e1828c6e87c3334c67884a919f50f5663684c918990f1e6b78cf5045636aa1d3cd691b4a08ac677438d8bf20e32151c5af052a3b8212fc25f05450e868d787b30eda33721cec5a308fa39e212cc25927fd0e5e0279366872717ac3108ee1233e3b3a1c8c69b20ca0a34393438f995a33041178c9e8717328463b43859b5608bc67a437586ea386c21e8cba86eb10d421b8cbe86b30d64714436f994e33041168cac86830d04712436d9a22334411b8cfe86d308dc677433f867e36321accd6f045a36aa1a5ce251ada08dc67943419b5208b46b6433f9aa608b46be433d8bce168c2c5861f0c32003c0d582990e550cd62d18ee08667459434443318b4616ac364421b8446086a18fc23f22fd096618f8d0304b2340218fc25d12210c2621d8cd4860b00fc6264163991a058c641425f9342097c12e8d1285ff08cc71442fd885a106a177c1ab1ce617a216dc1571a1108f62ed823d050e499c0bd86dd0dc6251c2fe423b850e179c11d4269809a02fa11dc23b2161093e11c919e815f00c4057840e841302246ac805116a1072e0e5877083ff022405441db8652401a0e5c7b70e2106f623e906a836f03341ec90f082eb05d4305860d1455061e244896082eb28cc3078a7a82bf45bc6bb41478cc60a820a2c6632491045e53985f5143504564f7819515d9044e5698efd15850436445928e81b74f740a4889c81ab016c2978c0e81a712244b840998a5a22cc40c8f050f2e218c0c0850f1edd007e09193b50541000e001801f22ca072a001c08500061d441c24003810a007c04c8002814f088c73087070bd2356a04cc14d044614cc3a8874f013204ac1fd80db014e3d2c08940a7829a04ac08a805b014e30341ac8cec814f0534095822304d2016c606835901a902663a787510a66043404c8d25014e0a8406986fb1a7e199c06c40d3844634ec11982350452346c9a38d23008621a404a8e612479029e1118269259a346c37d82331a7502663a78751021a016c04c82a101a6029c37d8d3f0cce3032069c0e91401029e111934701a6029c76581ed03d6077c69b8d39194a347c21d8337009e467204cc22304d2026408ac0ed0c09))) (q (q (ReplayFast.packedGroup 6 0x26461b8c2715de30ec2df884716dd026612f809916d90c661d183e485db0b241ff83f90e3e0bb4310829f0dbe02040c7807f03f50bb617684cf09ba418a17fc6411c490bb6021807d092a031c05a42dd801e17fa169cd6f05fe371a163c6fd24d10b061798002857b007c02a9187231d09fe2c6933884e710ec196426d8b420d8a129c5f517ed094634d869f07b9093615883991dde206a006c00d095d04c60d581a7251a43ac00f401d849a356c00f400d8ade069c00e800d0aba06b4128813104a645943ec827284a704c4128856f034e15740d687530d0a24ba098c13104a2069c0d6825307ee24bc2b7855d1de20cca129c07d003e06ac0d392991ab504c612981ab035a0dec3a389130ad61594098861d11ba09b43068dae826306ac3a381a9057a4864152857d08fa04c2136c1ab035a0dec489856b0352159430e88dd0c1a384c1368d8e84a701f400f81ab034e06b4129827f1abe08b494c923e84ff094c12881ab035a0dec0d383670f79094e12881ab034e06b46d08d5705ea368a128c07d003e06ac0d4825122ae094c3a3827f0582486406882a484ff23c42b581ab0aca236c30e8201074a2332129c25122ae01f400f856b035615740d688ef0bfa17d491f425180fa007c2b581ab034e157412888ef0bfa356c02a83f701da4e3c39e93d311d9094603e801f03560944478924f0772236c47482af04020b246cc425184a21d4403e801f0356069c164897884a31cdc77888ec848715548ae420d87a23c5a0eec00f035642da0a3c6dd26ad001e03e82c920ce01fc003814712a207742aa932c836714cc90d8ef109f63f1c7da85431d021cbc246849504fe004602d8a3a800f003c0088006828f07ec99781f2803703b402a400f836612ec03e85690ab6180c8b8800f080a3edc00d400f896e06cc49e81471232156c0d985690bf615b4007868300fa23647184147801e051c49c41b38a3622d40d98533119d06ce02d891882e337241f78df2801f003c24a851b0e924efa0aac4351999006e00f8569003601548c78171043904be4988251003d021e00f8041016a02546ad8317025e048c74f8dc31b9a15fc1888db90c9e36646e485d3023200648b880930942021c80f814d09f606cc90d898d0e8a14cc2a180eb02aa41b433641b38082048c00f80b5012a356c18b812f1d3e370c6e6857f062236e43278d991b92174c0498087203e053408b805b05a21c5c9658155880236ec6cc8d0518de0bcc29e849501d632bc015804d034601ac3b2876b0f6e4fa42a987df0b320d7473b82d304be0832097cdc9003e1c0408b83ff00b60b42092c2430f910156129916d003f286c02d8b1723fa286c4c8801f02aa02140aa801f1436016c58b936100b62c5c3a68b2113221a1c4e18e36803f286c02d8b1f058e2c5c00f805503662154584812507fe4e2c22e852f025e0424077815c825f1a4c3318991025d049602d8b170e9a2c8c34982c708ba2154331852f132204942df88c302124f645464125875a04920d9c05b162e06cc4c28b0705ba1a3c3488b0d0e9a40f216ec855058e3e34407884f0b5a11720d9c2c708ba21542eb82c710aa213c4078f8d13110156163845d10aa198c29789911fb24ed4771810910ce218c41280550bae261202ac8550da613ec9ec93c916122154163866309ce205c255845d085a12644c886931bfe10bc3c2853b143d007e50d82dd003e2c7c02d845d162e0efc42a86eb058e129c2dc81b3077a0bb458a88d700aa47c44c342ed90aa0b1c33189911fb24ed4771810910c6485c41289930d2216b20d9c2c710aa26445448fd9276a4e1c4b3401f83060b7450d8195163e0b1c50d805b162e0efc42a899124a22bf40d9801f132610744c3401f8dd6007c90b42dd9436016c58b82ed07663a6c16e8f3710aa1bac3f383f92406077c18c804924e645d410e42ed9436016c9d38b1682b3232c197849d021207142db8c7b02b10b1e1508049097d0b0e3568da2802b14c400a429180b629b213fcb9717462e6c0cb8b9e84fb0abc306820121460e9413e41f58cc619a451f418f8b163a2a0b8c287050a101a047c1710ab101f604782c700fa43d41e283c1076e2c2c36f804907fe0ef413f82c3031e0b1c03e90f5076e0f1458583ff0e5e0ef40fa85d8831f0b1c03e90f5076e0f041e28b0b00921b7c1ff83bd04fe063a0fac2c700fa43d41e283c1076e2c2c36f804907fe0ef413f418f858e0ffc323804905420b1c03e86df07fe1cbc87a8387077a0edc1e2818f0c3217c451d418f858e01f487a83c516161b7c1ff872f12c2063c4aa407d962201f20e0c0d105d904560b592f880fb0b1c8ee839f00fa110c08a407d88da0b1c02483f900fa0eec1d981f5058e07020fad2f100f9007e084801f1e462fe203ec39f00920a8429682c707f211b48f7864b088601f41f2855121e606e42e38109072a197446185b703ea0a44931824c8aa30f941c385c702124ed42de8f231caa0d4c4ec407d888611b416383f9076a47bc02481b90b4e01f42a887092046178c1474443809211b42dc864b0a36110a1cfca710c9611b4163804907f20e1c2fc839f077619440e0c1b90c760702328c0490542485c08486098c1229ca1cfc5f9058e0fe41c3846d009216e415091ef0c96146c1f284430b8e0e54084865d073e18643288a832192) (ReplayFast.packedGroup 6 0x3a42229c2231e81113e11190a68897088c44c428f851e007a221c2231db110ce1119056885f088c765442184463f1220ec2232141094e129801e883339ac00f4407844617a2202c22326ad100e36d801e87f3088c2f543f7844626021f7d121003d0f96111926487c3088c88043dd84464a620fac1f5003d0f16233801e8787088c8bf43c1844645aa1dfc223233d0ef611190e88777088c76343b984463a3a1dbc2231d5502ee05d801e876b17dc00f42498492007a123c247003d070e11181c2847f08fc00f4245848a007a11cc239003d084e109801e8423084400f41b98372007a10cc22304310ece1118600816b088c05a421f8446087a10ec2230439095612a801e8497092c00f42c5858a007a15bc2b7003d083e107801e816302c400f40b38166007a10ac215003d0d761ae801e875b460c33e920087533d54010422598da31bc1128c5c873f14cc38343999b0a32e470693331c1d0e566f986ad1c510dee1bd82a0871b055c0ce437ba4660f8411a8d3b1c3a12a471843799c4a35b41198dc486d747340cf43678bce023a007c00f0a690d76007844e86a7003c20142ef801e0bba185c00f06150cae007832a8667003c38e432f801e1aca196c00f07190c660078f50840b003c1024053801e014a176c00f22650b3e007901484fb003c9e64253801e4e5210bc00f1c0107d6007923883b3003c0ec41bf801e1bda0b7c00f1d7d05660078fe0829b003c7e84135801e19e208ac00f1ee9044e0078fa6818f003c73a40bb801e396a047c00f0ae100860078020810f055c6f9405785920fe41c383ff0ea21b7c02482a1000e01f400f805702561a1c04382cf08ee14ac0fa85f5115629c2043c72f0005015e1fc838707fe1d4439786df00920a84003807d003e021c04792510f1a0ecc05d80c700ae1c8c0ca848a80af27ec4d2805713ad031e06385f502de275423189a2818f043c0ca881315421d7c56840bb940a17d405d89a70ebe276205dc4650921023e04383ff0ea21b7c1fc80490542001c03e801f011e02ec6208be113fe0d4c5038379243e288c1e08c0114060abc10081348177001c36f83ff0e5e0fe41c3807d003e02ec4fe819515f20de4511875f17fd02ee03e801f0bea14b400384e70cc6119475990d110ce218c40b8825095616b4357840b13d216dc04183a88133043c29b408f80920a84043852d07f20e1c1ff87510e5e1b7c24c8007011e053427380bb1446031c04c83b5032a2a8a04cc4e708f602640ca88710225031e51186910a720e1c00389c7134a25f41da816b25ea275c7ad86d510e221d428884cb0f3a1184210811508e227d424a90d681770124150800707f21b7c1ff872f0ea2021c047814d09ce1a4429c8387093201f400f8257114642e42d3887110ea1e740ac89c713ae0edc4be92f5022a132c05b80bb084227d424a80c7016a03d20acc3870d2242e4438807d003e228c273810f032a02642de83b71585053603e801f13f62f7c34b814d114606545fe83b715ed05365119118811f0e1c03e801f0d9e4c642fa885d02de3c7c830870d138a18340ca8a231581021e1fc838707fe1d4439786df00920a84003807d003e023c0a68159010e258c4b085f502dd021e511838709d2444c0df8a7f146229341da80870a124d020dfca23070e01f400f852b0bea05bc5178a1314960ed47bc868d0c3105be295861482b3095c003804905420fe436f83ff0e5e1d44047814d070e01f400f82af0c1a05bc1bc921f02b218846cf82010c3225620b7c3f9070e0ffc3a8872f0dbe0124150800702de258c53f8a4d09d2444c085808710e105be306807d003e0abc29c804905421264003852b0d9e17d4386886f10e621d478688410dda19242a686630b6e292c22989610d2e13a43c2842108664424535414d80fa007c4b28a831502293c274852b0bea198c88883531f91023e02482a107fe1d441fc83870e5e01f400f92510f1a0ecc0a68a8314ba285c519852b011d05361fc925100920a841ff8751070e001c0a689531462112c517414d87f20ecc928804905420ffc3a8838700fa007c157860d02b2053498285ee82b301f48b48dca829b183403e801f055e0fe41d9804905420ffc3a88387000e05346cf820112b2296c5b08a58829b49440038621092a188c1fc838707fe1d441d980490542053452d8f2314b1053603e801f055e01241ff872f000e09f410080b71a422a4c07a41359b7e45a46cb4099826a021e3eb878b104a0d4c0ac40078592001c1fc808725e21c8403f8318810f486c16483f9070e419c08483c300921b7c15080870c1229c2043c00f09f6418c09d807d24361804833804900ea01fc164801f000e0fe41e1838707fe1cbc6ca93770006018c03d81c1210e008407b88c1012e024c29e8d5b0a4e0bb436682a903c602641298081010d0266052810900fa007c0b7808703021e3c3f0836b04520206717862f1c51015e34888a2800f486c02b8419001e01fc1be813b09fe01d4801900b05924ddc833807d000e169c4a881bf1d7e008418890e90dce16ac10b838280af003c90e807f1b2a419c08482c926ee053403e801f09f60204024872125e20ffc1fc841900ea418c30082a10e5e001c2d3895102763afc18880210a1a123424a853d00ae04bc1c180a5203e1b3404c811714e23b4c28140998c42)) (q (ReplayFast.packedGroup 6 0x298c1a68a46868705241a3433d80b60ac4518433799fa08d47194331a5ce150c2a384f90e5e034a18bc2f9000505b621d859d02da170218ac055025e0ef415b42f98626016c17c43139de20ba2182c2b90c560f1a17cc50b18210ba617480d905d20be439d8a8085f3298c174c6ab0a0d0a2e076854684bf36c41158cfa84b744bc3448d2b21b909660d381ab0039045e168805b022d091e2c1804f06d5045673187270bb6045211cc74524bd081636e840684030da46b4416d906e052e3fd8336818f15dc2ba85731c85014e164853a803708e4145853b09f21d2477884f304723eb434d801b27a2441c8d081b7243e4d0c2a4851708d2111c121868b00a60c5c364833d03c607bc09781b901c23f7c500825913361d044d2405382c605b200dc4f90e923bc42798239018e006c00e93430a2e3eac14c846880371d240638fad00361654102805305320802029cfad0b2a1d2406384f91de213cc11c801b025e014c33783150401014e02180c70a423bc43a48fad0d3613e499a84670ac202c4123850f20ce052c02940c7818e1d2444b40c791ee13e43a48ef109e608e47d6801b0d36091c9788fb507b614649a5844704861b241988367003a2d0c06342478986141211cc74909f208e477884f284731d249df87490d3613e407684952686145c2348391088e090c364836703da0152100d40108d1058e2f385db0039006e00681ab034e1d2427c8677003613cc00e401b801a19dc0d581a70e9213e42a484f30035015e2788531228e195c76684b4806b0dec289820100ae091c24f80351d4213342a283b30df6058a100c04703d6127c2528d950251015e24f84a500ae080402b849f006a3a8411c831302c508e624f80351d42144c0b1851d00ae2d0c382859509461d3c344420b88ce0912100c047062204b202bcc8703be07ac100820b0472127c01a8ea118da015c6258c83087607b4642420b83d6082c26b84d90686127c01a8ea118d231c463b83bd064e320c6468c4b05f22f3c5c2843b28063212105c1eb246e135c26c834318d231c463b8327071626fa100c2010086069c28f851d094a135426c838303be025401081eb01be019a100c24503da127c01a8ea109ae133412d8c6d04160ef43638c83190a323412f820103d6312c99981df18d1097e63b81ed190a1ab424f80351d42320c5f8843b03d6312a12dc2450086069c0ef8095089e07ac284420b83da127c01a8ea109ae136463b8c8318e232140f581df246e312c1c5834318d210ec19389bc806b36f401a40af8882303a02bc07d09ae13641a18c8318ee31c46268c690af6022c19382e9015d00fe626820b18dd00d601a8047093e129426c8f87025100d601a84cd09aa125c22b4035806a07ac637403586ba15c4189803f00ae31b412f81a71952068c0f781e118ae320c6428c71189e31a401a840101fa023412d8d5884bf0c141ae405786ba0ab402b403f86ba0ab401f80579d760f9a01fc35d09b239bc26684d508ae116c01f82ad034e31341c581b90a22015c41180e103c6097c15483f713350dee24f82a086bb0d740f784a3093e135c266841d0b2a4d3c344874f0d910d761bd84cd09aa116c2c581a70946127c289835d083b14d42b8437b899a135422d858b0a6a115420e84a3093e15bc2e58c6d0d1209041bd435da69e1a2435e85c306b915c624f81630541115626a84cd03da07ac22d441d8086069c26a84cd08aa116c22b858b03c6107407080b10a11115626a84cd03de03ac22a456f989a089c637456d802226b229ac04726dd13fe6d582271b8d0ffe691822b1a35015e29a83ff09fe015a2b4cd1b02a2329a2b2c6410c5a372a2adc5591d5a34aa2acc6fd0765154e31b862d1c5d15463a68056821b0a14898810c8a13136426a84a50a1110262048cd08a6b14d403e44ff80fa0ecc27f87468a9b1634219453b8e2e015a27fc14f076610cc146858d0e06251a202c53309fd0dce1fc837307f2101476a82188a73004451c453780222e6229ac751076514ae01c804102b913fe0a3870484131a8466d82088997178469544698e924192176cf251d820bb21abc56f09fd0836371820c849b1cd4126401f858a007a104c69b08d105b68c6801c81730d5c26540498b8a02e200ac049002903fe0b680fe8353098c1044007800e122202fc1a900bd0d9e0d58366849743ac12544038b9200320d6c1ad0cae023a0cbc737032d014e0068052814f029c201451ba5b23a7c8348255a31e0952288cc6d18de08a4643450d980a016c535408585e60212284c0670041140e18883e489ff04d41714187830e253a274ccc1195e08cc65340918baa0234979405f8122017c01044e782de0e0a265c05b0692292a25fc05b14510d9e2d18366897713fc833904d19b50d1e35383468237046c01044b7946e016c5c7421f8bce087a222c2cf0315088e1118944857b088c15e41478446051a0cdc2230889007e0cd801e801f003c00f407d80fa007a258d303003d0e4e11183928957088c48e43ed84460fb2250c2231e7d0bbe11182ee81b7088c06d410d8446043208bc223022d124694e801e86670ccc00f448b8962007a14bc297003d0cb6196801e88f7088c79040198446006223bc22313711056111841488e3088c2d9446d84463eda233c22310d105ee111817a88c3088c441445d8446) (ReplayFast.packedGroup 6 0x10f4122820b085e38c40638e1d03be0e540158df3235a36343b7859d27c901660408d11006e03a4660804d1ae200a46f991ad0ece1e8c0bc8e3100fa0bcc16a830100b2195c69d92f119b501f601b8df301d233046b880290102344402691ad0ece1e8c3b287af0f6a067c714854b03ce36348d78e8d1c5e08ec6d64059806e03a46608df302ae014c2b68df31ae20b541808ec51a7500de060805903e601f401b8e2f1b9203ac3198e2480fb030403e8d8c8183020468880e3198201340608dc9006e38bc13582590c6618c41f38e251c66078c6b8801d04aa37cc01480950cb6154470e817102ae160c4cd806b20ce1d9c08d87a3033e0bcc15d82d481c700dc0f483e680fb01f412a40c180b235c401b83e704aa38bc6e486331c4a196c70e858301d633040408d11009a07cc6b8802903a637cc0ab806b0ece1e8c0cf920705aa0c0437f8d3a80b301646c6807d810234440288dc9006e38bc8d787b30eda18cc1f38e2503de37cc660807d0cb6387401591ac80fb02040784059806e078c1f34037806e363402c81e31c52016401b8d8d1b9201f4097815b00b200dc6c6807d010234446d6808d1b920974660804d01820a7c70883eb030a02f43c0879f071a37ca060cdc900b200dc6c6807d1b5a330404080f7018204bc021824301c60b9c70e40e399820204688804d005610ec037814b0ecd03060408d11009a023412e846b092602fc751877f1c3a1da4015830880fb0a5473d831f03c24aba02cc0371b1a16bc6e482590102344400e825502c60a5404a82a3077202cc110807d08ce0304133805907963842060c0371b1a007473d808113ed00de6e480811a22038c06080e51ae200740d487a5005200dc660918b1c3906a61f983eb1c663adc70840e5818202046888dc904c60394078823f1b5a20ac3e18171056903960f780e28183038c2d18dc904b2020468880c1198207bc00e825502c6088c04a83c301d600e47fc8299049e38442a883eb030a01fc039897102de37cc17792710c0a178a060c0e301023444028806901ee03c432d8e1d00560304043806a8183038c040806901ee03c432d8e1d0b4634446e4826300a21d943bd87eb01ca00740b1822307860d9414c8e1107d606141d880c10e1611ac30d40e5810234440288dc904c61d943d781c9064a1dac3ef87670ff601a40e2836905e637cc0b88157064e03941b18ddd1a761aac1db8e87082238c2072c2f30b160204688826300a20ef41888e311bba0c9c0e487ad0f621ecc3e587df0eda4e241af80010d56461466a40e39c52038c09780e501d607140fd40e585fe3722071cdc91c52038c66080e502b703ac17f40e59b9202046888d590f661e0c131805119ee02240d480bd08d6061470882990c421c7c31f8e3281c701a42f38dc9010234446ac87ad0f4603c404a80e307d6384414c821d063e1a646b840e3812a02046888d590f5e1f0c13182b5055e130c70e408181c6372404080e501c23304097815b04ca06f444d83bf08fa39ec2cc8e111b1a0fac027826107f9099604080e51982038467b802501c609546e48e2f07ce078c6c68087009e09942b1415b8102038c070812f1b9238cc0ad86311c5d056e719829b0c7e38a2040c0e31b92056c3028e9f003a095402280dd04f213dc212841f0aaa1624835808084f3181428d415b9c4a038c6e486331c5e0e441278551086a056c74085190a6609e400d871f00b6038c12785510e5e303c2948c0d200a119213cce290b961d520adc43500b6181471280e3072238a46e486331c5e387412785510e5e321c240844f04f21afc35e86bb09c238c41508ad90952065469d8c03086e33040ad89da84f309e41c1444f819e03348af87490c4110d6071824f0aa205c452f427981c610dc21a8cc11c5203740f78254849f38946e486431c65038e1278d7109e6038c66080df19ee009407382c5077e113c7178e5103ce36346f9804f0b3e46b43b287af04f246cc708832706e23772127c4f301ce093c0f68e5089e7037c02a80e71c4a038c66084f3087a07b471444f381be015407180e709ae13cc0f6845889e7037c02a80e7098d135e534805b00a6300a255c1ef0955131e3028e9e895712ac00e44c3808a02d2232c05b0c0a0a8423289da894714cc79d854d0471126e2ac8542890716043438e3119f608dc6ba41ab894608940d585e1011d11a609490ac86ff00ac340919b23590bbe2c382ef035a0dfa214c3711d2e086a0eec1ab09061b9421481dc8153022c01280a888cf0b3c90642079d92081a133c267030a0fac54e40038036000a16fc2f9098d04d609a82df0635116e2ae856b0bf60962182c30502bd1086302849708410c5631082b90376016c0ba42e7892e106a172c4f10a62083c1f7914905ce0b948a384b5229e3b0c18a422384460f0412a445782aa332c71c843b1c7905560aa8cc9087a38ea0aac43702a911562f38eb4883b1c7c31044079be634ec6ee8d8d1982153c013804f27d50fde1fb863d0b750fde71186391b890f9e0408dc887b713fc67a43918c6e19046e4411b823613d403a416d8aee05b21c5c71b25c50e0e286848909350dee1378272855f013c21d802b00de0abc51a87648243013c3d593e28237048408d43698086162c0e1435d918a3cf21a1c3d706850a9615b82a4868f009403540b98172)))) (q (q (q (ReplayFast.packedGroup 6 0x86e22c837509ad043677886f90e5e14cc06dc0b71d02135c2df8267082a4adc1e3917d013a036c2f083bb021a3fe40c684d902f504362f0821b08ba20b40868299192102e637d8ef10a663a041f092cd0bda1cbc23080b905f20bc417d832102e102e605c831d02e10be626b80b70b7e099c27582f900b60acc888864d141a123c90f8a6c85f302dc1318f61109a209478f80b704ce09a404e823f128221b490f8ff916d10bbe023916485db095493e824a85d33bc405b42df8bea000210ac21500b6283a0e5c95d00b605b2054c1cb01510b5600e80e900a90b4633186910e62043e461816d021e06f20ffc1ff041a065414d405380a614a2043c053010d02e602980b88593014c18942c180a60b7a15dc0530629045e0298116856b014c18b42af80a60be2057c053015d0ab602982e88547014c29c418780a6061a04ec05301390a7e02984b684a3014c128429b80a616a2069c05301a50a66029839a852b014c23c41bb80a606ea13fc053095d035602980d484f3014c168426b80a61d2a134c0531285099e029848884cb014c95d426380a6490a130c053182109760298c08849f014c5cc424580a62b6211fc053178908e60298916846b014c5cd422380a62d5a110c05313b908560298ada841b014c4f2420b80a624120ffc05314cd07e602989ac83e3014c5aa41e980a62cfa0f2c053133507860298aaa83b7014c4b841cf80a60f8a0e2c05307bd070e03f84748323084409740a3804205bc0fa821501450636029900e8313006c39e80b682e3014c29b415988b2135a0a2c80d081a135a091c0530306065419840d99fe63a0403340b780a61122033c053016e297c0298067016e303c0298159016e006c091814502e203640b9c05305423f644ed41718e7a014c00d80d8828b006c05b80c102460a840ac847f00a6006c05b8c0c8247056405b801b0a62051409e81891f6a492c39780530a5e135c94a81230a6e30345e2847909d644b20a2c05309e2459405b8145243e1cbc00d84d702da30342578bc518120cbc2398a2682db014c4ed414582920f5c0b940c180a61cf460640b782e21d0c0b680b70312114205bc05b12ba05b402d8a4902e20d6c1eb814902b202dc369817100b6006c26b921f27ba4e64822915f018213c429f85bf031a051453b418d8b7e123c71140b780a605b40b8805b00ce135c526814907ae487c9ee9045032213b419e8607016e28420c4c3d7029213ec3bb8173818241120b6c1710d260d4426b816d22a21fca0b6c15902e20d441c483f502da016c1588a2882db0ab41ec8dc0818306440b6818c80cf01e43a285330dae487c06081b70f323d940a783b5099a133c26986c10c3e3c942d785e50a4e05cc0c482ed00ce0cca0dec05314bd05660ac8a87037905660ac81bd838605c426b81bd00b6296c02d921f1fe23f1c0a78a55148a256430385228387014c5f28a8702b106f637581a902b30f4428093c1243e3fe40cd913111f60564059906b088e49e4258820c8353014c25e419d80a62f920b8c05b003629c208ac3cf0e8a01e4381858d022905b628f838a82c31d142a0415b9fee3b5a0a5cdc5195e10dc6e1403d807200f412a412986e22d0c13f801c80cb04fc0324121837e16d418c8356822b1b8c08a40fb846a0002072cda3045236ea071c177079a0e0205cc72f058202e2063c6d70e8a0306251814e81030a3420e407d80fa4804094407d917604a203cc5330471011e2a88754806f04ec0b0402f84e246e43d9876d009e01aa013c46f04d100060408001006e33040238e2919ee009c6b8802f00aa344403c8d8d1be6055c48387670ed61e8c3cf87b505aa1b2c708818507d2067203cc037008e009c0e281f880b3013413b818527da3a2201bc001004e01540408d1119ee022401b80ef1c4a0afc0f282c9058a01fc03c8d8d07f237cc02c8e2f057a0f041c98017033601f42428447010e384438f83711c66214420293bf07e211a4241408784ee06141f48a9c80fb37cc6c684cf09ba136ca038e330e3e38441a2818506520fa455c40478182330403e80870b0e38c40138d71008e1e8c0bc8df2808f0204688800119ee03046608767008d03060f88036810f00040138055006e079c6c682c503e233046f980871c5e0cd42d182bd1cf2399400d85cc810f02046888001074233da023c087120d00b6028827b16ed009e013858b03c600b46c64027806e38a402380811a22009c660800119ee165c70e843b26d21d9c3fd9344808f00b40ef8d8c805b00dc162800119ee009c660802501023444026802d1a76011c01b83bd038607b471882f3062237cc1ca8e291bba05b42ce8575064e193c70e81cf02421eb421688270cd63a8203ec2bf006d0166028827b16f100b601b81df006e0afc0408d11006e016471280ef1982000467b817f02a2241c3b3877303fe1d943d781091b1a01440d0802d011207b48338df3080e38a44a98879200e076c1378757064a38446d680fb085101660008081091a03cc013c1eb006d000601b80e9198203b471280811a22013402c807d03da38a412280c10002009c69d83bd062237cc7188ddd03be021c35687dd1b1903060408d11006e03a4660804d01da389402c81ed1c5210f403787650f5e077c6f98d8d024216740ed83271d1a38446ee8dad06e220ba03ec1ed1c52) (ReplayFast.packedGroup 6 0x3a7421982731a0609c468940258062009400c80890116086c048803f003200cc0188051008a0d1417c826f00b237c4026815700d61d943d7877b235e07340e480bf1c561664194846b19ce0a347074059809a10ec8d487b30eda01ac0ab8dec806701442c8803280a30064045821b0122022c0288045007e00d400c82f901b6006470d8cf104360004018803f01ce342c04480591c1a0a0c072837281b7011400c808b05f2014404b80310876006410d803f01ce343c24a8001022e0ccc202874504f6188417f4097857e00fa045c1ed007d014601f81ed00320004028803104360e14040c43b01210146678822f1b4d01160ef803e806300fc02283fb0062077c6554031808a32b40d1838f07f6006465d8401193e00fc04b8cb3006233142bf864f010232941f29403196a086c65f80e70b3a328c74687ad0f96208410182d88063025c6598c9f008a32b404581a307f6006465d8401006200fc1de8051013707b410d4051996a329417b80fd01ce328c0bf8a0100a21e1a04bc045195a0fec1c78c9f003200fc2818ca503da0afc10d80e702ba328c0bf8a0104de254a040c0191976331404580311d7220043bc817f0155011602285e10886011401f801904360afc025c0db007e0ecc95081471e75011601f8c9f000208dc65380450032012c10d8cbf03be32ac0738ca301121894661809704ee32e424a8080812f014400c803f23521ecc3c180bd017e061423580810731012e01f823703da329a022c03f193e000411b8ca703da331c0008635197d006600c803f009601140768605098e48bc0008e5104760d0431b83588097026c00c81510e0200fc1cf874f0dba02dc04b804b0b2e07b415f82e71ca24f1420d409780aa0f040a68589012d054600c81170001026e00c80010bea026c2c98151085e012c33f841e82a3006403c801900aa164c01f8ef1016e05341438621092a0e4a0a6c0550002025c0a6834b0c4e01f20a6c49705ce117c004814b857e087204bc11d1ca216fc048c49709ad01f667c82371ae50066210801880db05d402d81ba80673a7401f40198b1e006420b40239afa08ac66f40198032163c01f842d00fa10cc22683b3082a0f746958e9d23b2436c74f8533029a177c1ea80090016008c293803319b2355c04583fb057200fc0738409081e15a4026806d0eca1edc3bd8091017a0d940c1817c80670ecc299803f1d3a0fec1e38433085a15e40198cd301ce3ffc20486fb009a097c183836a80670ae41e3859b076610b41ff822b006636c437d8304806708ac2bc80330f521fb416185c080fb0ecc021c533208d00fe01f807d00860066022858f23b6006405a8093012e0ecc20a814d1215010e03e804307650486151819503c1010e03e84150086407403e85330436025674092b68087010c03e803f01c2125c1d98ef1018e105426b80b7256e0ab42df82670626460415990cf02b60912021c07d007e069c0218591012a125c1d98ef1082a34ac05a84d70a66053422f83631c99025603e8415043601f404a84f709f24ada04ac07d093615041d9407d8242135c03e8001007e02540a88ea30c7a052a0a8c0011b8a0de41148ebb1b5104860008fd5022d025626b803f09d20de4090843d209e0b4a03ec07d092e063a03ec03f0cb6025400085f502a2118404d807d1402072a0a8c001007e010c02084e9039615a40a882331a49025601f80e1000209640f1872f012a13f40e1847708c202dc133809d065e010419540958002078c04a818f89ae000401f818f1d763a8c1a8831283c73ed4072c533022d025601f865b01ca025400e418f803a000401f8309077207ea04ac0950a5602d2090c4e900020c940a540e5807e0da417981e304f2048407080010be603946e18d051afe36ec015804d02ae01ac3b287670ed61ebc3fd87df235e104c6e5818f0d561af41b09233064e0c446dc40e58b1600fc1b480010c5209b40728df5012a063c1b3821f0d7a1aec171426d8242055c0008629056608a401f836905e6078c09083211b4e36bc6be802b031e013c03586ab04d90c8601f8095008602d2090c03f0002096465784e904520da42c58cad012a18a40908cc284f3135c000814b04f218f465e42798002135c0a5823304f20c841bc4279807e135c000814b045204bc04a825906d2162c1988121831e0f0c2f38121043d04be6d384371b51026e2208278807f03e41af803f025e000424a88e5022e14cc19b872f0e9e03c405b809b04ce081404e852702ee112a19bc001066e045c03c82c886bf0d7c125937b1d464dec26b835f07060f6c189837108760dd21c1c0f9092e0ecc778835f0496164422f8d2a86eb327c1138cac86e333c41138da686bf178419e835f0436163c695435f81b60d7a1b1cc4b190610ec64240db8e5e14f41d982410df21d143a780da86bf0cf42f0849709ae34ac120858f046245f431f8312866f0cdc6e7435781da07da0fdc0ed03f50d4611486391b550c261848dcb0c7238aa189ccaf0626371a1a2cdab0876369a19ec58509950cc6198863d0c4e372a198c3311b890cce25f81f0866318a4713432f827a0bc2192c37904660c8621b8d6a863f1814922431d8c16184218cc72f062f02dc18ac26701390c4e21d8dc2861318a43128dc685ff330c70f843b1c550be66558d870876362a178cec10751)) (q (ReplayFast.packedGroup 6 0x15ac009800b0bba0064273846102de0e0417080e306ca157c2b38031058200b42e782570a6204a40148047097624cc0084029849600748ed80288023004409081f880330074125855f0ad6159c01882c10016005c016802702c600fc28c804f00a2071414c82ab01c214c48ed801900a6011c01282eb0055014e9df910724f5014600580130286013201fc4a5004e00742ee85df007e448c0e2403f803a092c2af856b0ace00c40b182ab01c209aa018c461017500b6013801d0bba058c2b5824b008200b40098017094a040c08284e70062013c01f8eac809f15ac06e82ab088a071201fc56b003a092c016803f0062004c02085dd020a139c08084a5004e177c0b1804f022213e402681c505320a9c15580e110b600649df86bb1659013e2b58567003a157c125802d08c202ec01882c1020a155c02385310d060c0c18e404d819a0bc2018c01d0bba058c01882ab0e520cec06683188063092c01880dd008b0a740f94031803a092c01681030bba12942ef8527007e157c2b5856708c202ec0208163006203ac00d80b7092e14f426b85bf256e0112025c0b70e86014a022c3131c5a18c417f4031803600c201fc4b323b500c608185dd094a177c29392cb0ace155c29886830bc500b6125801d0bba159c2b5855f0aae00b405d81ab0a6611c2017c1d503e900b60168163049601042b581c1055200742ef83b303aa028a016c1630ad6092c00e83b3233207d2015d32705f61842014cdcf1c4236cc6bb82070369009e9648163049603740e982a8804b1af430540238b7e02da00cc45702b10016002803f0032008c0f680248047001400c803f0046079c0124023807e0014011823b005a1284013803f000a008c11d802d09420dbc00c8001005200ac19f804f086e4674340402d800a00641ab821a805335ac1168da6804700fc0028019004a00fc00280ed00460afc86780010052330c3138cbc8053008c01f800501da0afc8678001003200a401686271c3100b6015800101be03b40f386271b123434027827b009500a601f800501be03b400c8e1f1c4e344c02682bf219e37d41bf80008047001400c803f004600b46618daf1c3e00a42c1802f01da037c7138d13086e013426b81e70b9601bc1b58df50eb2363c05b8765069a4a0a017c019000a009401f402d800a006401f802f004a32b4002803f01da037c65e8ca308de02340f3802d195500be0118005003200fc01480310436037c0178d0b1c32369c237808d03ce00b46c3402f807e001406f801904360afc0f380451a02340c16d802e808b0134022804b086e11bc26b8e670065012e6c48def2356055c5bd404584f609d46be40339456016c1114031800a03b401f4023804635ca013c0ed0681008e00c8d6b194e0014011803e804b03b410d4023804603b46b640238056355c21b802301be33fa011c04d04ea023402c8026800b008c0798045004a012c6ab80330062008c67f8089009a00646b588f9007e014412b8005078e0dec21d8d5305120e9c0c280bd00b31dfc3b4806e800b00fc0198031004600940228cff00a2012c044800509420ae4083815700b21d94483405984ae01343d7877b237202f46a9818505120e9a028c025009600cc01f80310046011467f8d5701120134002805103ce041c6a9815704de241c3b287af0ef63a348d780bf0b3235cc2358ce680a300940258031008a00646b58081078d012e0028051012e012a028c0050bc200cc0188023004a011467f808918ba00646b588f9007e086c6b68453086e14cc1f684d7047a095c7ff8d730df6009c6ba877f0afe425a022c045000a006401f82bf00a2012c10d4051808a0cf40024045806600c40118025081208ac00c8da70b06001447c83b30a66041c0ab89070ece1e8c0bc819f04be0bcc2c686fb22ca3bc412d4023800a00fc8d180330062006401288f901ce086c0f384a10572041c0ab80510456008c0228da7025e091a028cd57005e354a022c1b10456008c6d3812f009e4c52019c019007e00cc668804503ce0142022c03f0066334400c804500a3039c10d40458062009466c8cdf009e001401f803319a2468c671801919e2160c47c84a119f2167c13881cd0f5a1e8c0cf8ced02f20c0417a8cfb19a633ac76686ff25b60ecc37d82c902bd00ce018801919e2009466c800511f200fc8048497009a160c26b843b19ea16140f38cdf19da055c03587650ece1ebc3d191af02f2067c67c8cfb05ea176c2d181ad19d500160188019004a23e401f80010066001410d834b0d0210dc400876f008a079c66f804f00dd0116000868110021dbc21b823703ce0e5c6a9400580320094000803300aa00c447c803f008a014411b80e7092e0db426b804d011210c421c800503ce354c06b8157068e1d943b387af0ee61fec8d780ab105201f40bf84a7057a0f0419a8d1b22ea066c0f1808708aa0802002c089046e317c62d857b0802095c1408283050e354c6b4807d034206142e8859f017a1dfc3be875d0ffa0014418877303a220a409b82d70d2a02ac07f875a80a331340228001004a015401f8497057e045c29981471de2117c0bd40458032009400080330062020408e403399e208dc6b54025803200fc04d802500620064678808b010233d2012c051008a00c401f802503da006401f821b0b22039c6858d0f1a02) (ReplayFast.packedGroup 6 0x1aa049c0af094e016c0b9408f841e06a2046d3dd0101022e78181a8811304fc038837c810f3cbc03d8020806f00dc0104039807206a2042c01b05e60ad2019c0070065020e0de8081800e0cca03ec2b701a203d2037c0b7055a1cf451e80ae806f046401b400f8e8a0eb4007406b805e0002033c53d036d017e06680f080b3033405980f080a7033c178404d80e201dc09e804c80a30f64886404f844e02a2025c6a70411011600481168087140416e400f8012003a020c6eb010900fe004832c8073002420c402f80120eca014c08309ad009e228823e803f13041304019891e065a00ac019049d001e003803125e20052003c0070139007674084d6800f001c02d921f04b9001e00a805b003a02bc29980071dbe1d147f8819d013a3f1c0e58fff02661e6c26b4007803a02bc157801f013a065477881cb000e02da00fc05b04c20abc00e80af002a3bc405b8691056a3cc40ce83a5193a21c443988251082007c58581ca803f00540a485330012183c235825709de06e47408f25058a135c2df80290d5e17b432e80a6803b005402d86eb003a02dc00d82af04c20214127801f013a0f240ce8463074a32744378f7b1e1a4e6c77182cb0cba0f1200fc6cf002a06548cb81cb10e605047c38144803b1bac307846b04ae1aac39e801d0c42011c71a401d8e7a005406c809d000e00c200cc8070339005602d801d004e00bc00a801f016e0a8400c80af0132034c00f80b7004e00bc003809c803302dc150806104ae002400c848b03650066150852d016e1a4c02d8fd509ae16fc00c87030cba043a00cc0b700b6006200fc039002a095c03f906710ae001409d848b003d00e6013803580b60914018c195039500560178027003a016c29892e909ae005401880b7003602740ca820d10da21cc4068123081a125411040198032076c14d9291259d00c6974801d0d56005401780270032135c02d81db087e4b1410a4019832a006200ac031002a02da018c01b0b620ad200ac027002a0272017c027003a0abc00d80b70e7a02bc3978533005e3f1c0a785470f32181c2468387092a135c02d809d02d604e40ca90fb044100be157801b016e1cf405785330e5e3ffa015c2ef0541009e00e805b004e441c9748e810e5e146429980af0056006c05b82a100c202640e58fa91f9a11fc9bf820b023e0a7a015c0271d0214cc883872f092e4ba400e8047010a016c015886d10de203c13f824f054209f40e584ad081619ca015c05b04c1009e90f801d09ae019c01380b71de200b405782af00b6098449f86cf019205b2013c067055e135c00e86930b7e13ac013884d25ae135c03382af00b6007401385bf09d61a4c42686b5069a127440184030056123c7de8069074605b2015d21f046a088427d81128053191401640278d563c7c0858268803f001400f812c803b016c11f4017863624341914009802e0074004800501d612ac1fb8000803b005c002803901d614cc05a8125012600742c885470a8613342ad401d801214cc1128e4d0df2151a00cc18700b6034a00bc017001214cc00e8e811de2135c05b85bf003207bc002401d802e00242998e811de2135c05b85bf0b220904695845f07b5005e00482551de2031c156810d04610026014802b002e00bc20a8027003a002429987450e9e0afc05b82bb01da3a0426b92b70b7e388a017c027003a14cc14582bf018e0aea013c2bf004e0074004802f01da389c0a7806c805f14cc0a3802b000a0fe423d809f18c63522015c009000a03bc0f5834a804f0024299823b0782179c14386dd02f600d4013834b01de0012013c287003a090c74e401d892a0afc00e814707f214cc01383bf02cd009e1fc8427090a121c30984d502f500760148009003a07b424a9178803b1254004917903d63c3c711801d09ad008e3a78022803b16fc80e80b68013002401384d7091a14cc00e848f0b1a00b480e8703243e02dc1568314803b34ac2ef8433091a123c0b3802c8013002400b82d50009005e0f58004801314cc00e803500120f042f382870dba05ea004c01d091a07ac75d8009050a03ca004c533003a009c00482050e0e16540f5801703be00d475184d7091a08741fc82190ace0ccc80e807908da0dcc29383770d1209a40aa81d902ee0eac1d78abc803b0074014c0e9000900762468533003a0af41e08287013e028436e839318c6058200ec02b004e002400e80178a6600a2004c4d7091e1234004801701420774016c29104b900ae2998707057e051a014c2050e0a1af422f814a804f1234021401d8aa6047200ccdc701f633d2009c1d3056e06e40058253009204d2005c2130015004615b937703e60a4c0eb800b003a1614047804100be04142c285fb024e4adc88382c71d01002e00e85570abe15ac2b381630016004405d8013034a006418580b700960c5200cc72f00360c5a009c01d001617740b1824b01ba033400981f7053a1ca419d83188027157c005824b01c2007406e85dd02c60114396833b09a2136c18f92b68023002c0b1801d029e0eca005c01d02c615ac2af824b0016004494581f50ca60ecc2b2901d0a6602548c04011803a00b401385670ad6157c00880bb00260b244bc40138496007405c80ba8023058c12580e105520074005856b076600ba005c01d0ad6004c00584a5003205bc756824b003a))) (q (q (ReplayFast.packedGroup 5 0x1a1c150908100c204ac04188c5047d0046002800d00b602bc15a801b016e0a840088083022a3ac40d487d1047d004602d8005049d001e00380ae80170adc0dc800b092219bc1a981bf262d001e0c482c0800b00140488007015e125402d825d00463bc405b805b09f63f1c0374009832a0912003c005092a0244019805b048a0974003801b0182002400d80b700b600cc1228013047e00440184013893213ac34985d70272440a008c4fb003602dc179805b06720052003c52f0dd6016c1308007016e00ac2df82d109f60062003c05b0dd60b040198245008a001c004c2a1245a00c2003c05b04c2108c0418033048a08e424c84e520fe004c11f4005800e016c0f88009002e00d400282b7016202cc07b80cb0c0a009400281b903fa00441474025800a4efc22d8021037200940fe4035806601fc01a4017808a005a011c0330069005e15b80f901ea03140658131006600d427d8077006d002602d80090a6628f477882b7003a150c05b84e3002e01f407c806904d2131412e40178a660074973805b147a00cc0ff800901663bc430282a1147a0ab400481b90a664b9c77880b70dd2008c02d860500c61a44087865d002d00ce019803d009a0114003805b00a202cc0f882b7019a096476080f700e60082028c03d008a020415b80cd01e90136022800700b6030c05880f5056e07c201ec033008a020415b803d0162064201ec033008a024424a8081056e096401e8193055e03347fb81a91d82023402d8021004e097413086d5019205b427d8089003202da01ec2b7016600f402f4033800e016c0f880331de20354057801b055e016c2f6808d019a3fdc0d482650de6217478f80271dfa0982019c033008a023405b806b01023fdc0d4805900c60a8402685190a66019c7be82c1012501367fb81a9012202dc2df805b009a134c27d853f00a2062c15682630a4a024c7d9810e809b3fdc0d48045056e024405b85bf092a1514397806d1eca4364026805b004e072c8638260809b01341d1406f80320982036c72f016e024c7d2804680b30adc27885312616016490084b90cfe002c2fd4059856e024417e839d00b101ae003805b00dd00ce022808d000e016c302806b015e14cc51e8ef10dd24b9c00e8543055a02dc37d84d3012e033406781e900da07945138032812f063415b80f50166092400b406b8dd6011403580b709f2020415b80cd08b6025607a81c7016202cc16740718a861454067848509ba071a035c045058a001c02d806b00de03da035c00700b601ac07a806f819a07c2035c6ab0dd61814022805b016202cc06e8ec108b601bc010846700e205cc0d44045808a) (ReplayFast.packedGroup 4 0x440028333049a007a005c0030dd604240048dc10e82380c0008153000e09fc00a8dbb05620ccc1e983d9004e007c02384c90015002600a82c4800f00040cc80028003072c0018001016e4eec585809c800313ec13f8003002a006c00f8b0b10ae0b1403f8075028237040ae8027001e073c0478257000e05c4010800911a2368c65a82a10002046c0588cec800f001c03d80b1001900861a484df004d005e01c8332802b00bc16f400b801605c2009c36504a100461e681a8801f0d940e2400d856e04c4797829704220082004c3491b75001e0448086800b0f440d440018002013a001c1bd0003016c0418001000a0ad2000c001000600140068745001e01e430b803e8003016c002824f015e020c04280b70cca0354001853109e201140068007056a02b400480010dde49a498585a510ce218c25a821702d21e543e78109052a060418780a5035e0adc1764009800a016c12782b5000e02bc0418085000601142f6801103520adc0098015118a074c0b683430011005602d8005049e021405b8665047e0a54166830d0c7236e2009c531000a015c1ae81648023016c0418005049e0214001853109e2127c022820f079e004417283ef0086012c032805d054900468b1913900a9000e002805b049e00443758007000a016c0208003016e)) (q (ReplayFast.packedGroup 3 0x3d844268f1f1e3223fc00b400b80020ba40574007800e0272004c0790e0628f40a785ed0cba12347dd4007a58e001600080af0a664b9c27d801d1de23f1c24a80b7003e00640164001802a0b1400380030dd637043a08e0304fe000400a80050da6002419980cd07a60f64013801f008e13e404a8091092a03240164009800600146e0800904fe000400a8257056236ec6928c6f06b60d541a78157016e05c40138caf09f2004c0dc8149007601cc014804909c2014c215400580061bac6e087411c0600040458011000a009c199801f008e0d3c158860d09f236fc310849500e100260008003000e054c0048dc10016) (ReplayFast.packedGroup 0 0x180070002002c3a18005015e072c299835b003a16fc004801f0d22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26817 : (runProg 6 (evenMask 217) (s26817,get4 s26817 0) p26817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h38 h56 h72 h78 h84 h92 h94 h102 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26817 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R Z5058 u78 78),Z1044,Z1044⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5752,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z7746 u92 92),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z185 72),Z4066,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1175,(R Z5191 u78 78),Z1175,Z1175⟩,⟨Z2041,(R (R Z6570 u30 30) u94 94),Z2041,Z2041⟩,Z2992⟩,⟨⟨(R u65 Z434 65),Z4508,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R (R Z5435 u38 38) u102 102),Z1321,Z1321⟩,⟨(R u45 Z2298 45),(R (R Z7086 u30 30) u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z696 u30 30),Z4952,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1516 u94 94),Z5586,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2531 49),(R (R Z7513 u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R Z5102 u78 78),Z1094,Z1094⟩,⟨Z1784,Z5788,Z1784,Z1784⟩,⟨(R Z2837 u120 120),(R (R Z7781 u30 30) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4120,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1193,Z5232,Z1193,Z1193⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6724,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z500,Z4580,Z500,Z500⟩,⟨(R Z1358 u94 94),(R (R Z5486 u38 38) u102 102),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2325 109),Z7215,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3250⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4973,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1585,Z5615,Z1585,Z1585⟩,⟨(R u49 Z2591 49),(R (R Z7579 u30 30) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,(R Z5125 u78 78),Z1128,Z1128⟩,⟨Z1860,Z5872,Z1860,Z1860⟩,⟨(R u56 Z2859 56),Z7817,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z325 u8 8),Z4202,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u72 Z1235 72),Z5255,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u43 Z2211 43),(R (R Z6852 u30 30) u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3099⟩,⟨⟨(R u107 Z548 107),(R (R Z4648 u38 38) u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1409 u92 92),(R (R Z5524 u38 38) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u112 (R Z2482 u111 111) 112),(R (R Z7264 u30 30) u94 94),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,(R u56 Z3279 56)⟩,⟨⟨Z926,Z4995,Z926,Z926⟩,⟨Z1606,Z5662,Z1606,Z1606⟩,⟨(R Z2652 u20 20),(R (R Z7652 u30 30) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1153,(R Z5151 u78 78),Z1153,Z1153⟩,⟨Z1890,Z6330,Z1890,Z1890⟩,Z2950⟩,⟨⟨(R u72 Z383 72),Z4400,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1286,Z5275,Z1286,Z1286⟩,⟨(R (R u107 Z2241 107) u111 111),Z6959,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4918 u78 78),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1437 u20 20),Z5553,(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u113 Z2512 113),Z7443,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩,⟨⟨(R u84 Z1018 84),Z5018,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1622,Z5707,Z1622,Z1622⟩,⟨(R u113 Z2714 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,(R Z5063 u78 78),Z1065,Z1065⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5761 u38 38) u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u56 Z2793 56),(R Z7767 u92 92),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4080,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1179,Z5211,Z1179,Z1179⟩,⟨(R Z2047 u111 111),(R (R Z6589 u30 30) u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2996⟩,⟨⟨Z459,Z4518,Z459,Z459⟩,⟨(R Z1329 u30 30),(R (R Z5446 u38 38) u102 102),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u45 Z2306 45),(R (R (R Z7128 u30 30) u92 92) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3210 u94 94)⟩,⟨⟨Z764,(R (R Z4958 u38 38) u102 102),Z764,Z764⟩,⟨Z1573,Z5595,Z1573,Z1573⟩,⟨(R u113 Z2551 113),(R (R Z7533 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1099,(R (R (R Z5107 u38 38) u78 78) u102 102),Z1099,Z1099⟩,⟨(R u107 Z1828 107),(R (R Z5795 u38 38) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 Z2844 56),(R (R Z7787 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4148 u78 78),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1197,Z5236,Z1197,Z1197⟩,⟨Z2175,Z6786,Z2175,Z2175⟩,Z3047⟩,⟨⟨(R Z507 u78 78),Z4588,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1365,Z5496,Z1365,Z1365⟩,⟨Z2329,(R Z7238 u92 92),Z2329,Z2329⟩,(R Z3261 u111 111)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4979,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1589,(R (R Z5626 u38 38) u102 102),Z1589,Z1589⟩,⟨(R u113 Z2605 113),(R (R Z7599 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R (R (R Z5130 u38 38) u78 78) u102 102),Z1140,Z1140⟩,⟨Z1870,(R Z5990 u92 92),Z1870,Z1870⟩,⟨(R u56 Z2864 56),Z7848,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4224 u38 38) u102 102),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5259,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨(R u43 Z2224 43),Z6856,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u107 Z557 107),Z4726,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1414,Z5531,Z1414,Z1414⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),Z7286,(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,(R u112 Z3296 112)⟩,⟨⟨(R Z957 u20 20),Z5001,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1610,Z5669,Z1610,Z1610⟩,⟨(R u84 Z2669 84),(R (R Z7656 u30 30) u94 94),(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3553⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1157,(R (R (R Z5157 u38 38) u78 78) u102 102),Z1157,Z1157⟩,⟨(R Z1939 u102 102),(R (R Z6366 u30 30) u94 94),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2965⟩,⟨⟨(R u72 Z391 72),Z4426,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1301,(R (R Z5285 u38 38) u102 102),Z1301,Z1301⟩,⟨(R u43 Z2246 43),Z6978,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3153⟩,⟨⟨Z618,Z4923,Z618,Z618⟩,⟨(R Z1489 u30 30),(R (R Z5559 u38 38) u102 102),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2516 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3353⟩,⟨⟨(R u84 Z1025 84),Z5028,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u16 Z1631 16),Z5711,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2725 113),Z7732,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1071,(R Z5067 u78 78),Z1071,Z1071⟩,⟨Z1755,(R (R Z5767 u38 38) u102 102),Z1755,Z1755⟩,⟨Z2807,(R (R Z7772 u30 30) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4090 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1185,Z5219,Z1185,Z1185⟩,⟨(R u112 Z2080 112),Z6610,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u43 Z3005 43)⟩,⟨⟨Z475,Z4548,Z475,Z475⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨(R u45 Z2312 45),(R (R Z7141 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3235⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4964,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1577,(R (R Z5600 u38 38) u102 102),Z1577,Z1577⟩,⟨(R u113 Z2555 113),(R (R Z7538 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R Z5113 u78 78),Z1107,Z1107⟩,⟨Z1841,(R (R Z5825 u38 38) u102 102),Z1841,Z1841⟩,⟨(R u56 Z2849 56),(R (R Z7792 u30 30) u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R Z4158 u38 38) u78 78) u102 102),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u56 Z1210 56),Z5244,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2180,Z6828,Z2180,Z2180⟩,Z3074⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨Z1383,Z5510,Z1383,Z1383⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z7255 u92 92),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3265⟩,⟨⟨Z901,Z4984,Z901,Z901⟩,⟨Z1596,Z5635,Z1596,Z1596⟩,⟨(R u113 Z2616 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1145 u94 94),(R Z5138 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1879,Z6174,Z1879,Z1879⟩,Z2916⟩,⟨⟨(R u72 Z336 72),Z4248,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1258,Z5265,Z1258,Z1258⟩,⟨(R u107 Z2229 107),(R (R Z6892 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u16 Z576 16),(R Z4906 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1420,Z5536,Z1420,Z1420⟩,⟨(R u49 Z2499 49),Z7292,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R u112 Z3306 112)⟩,⟨⟨Z962,Z5005,Z962,Z962⟩,⟨Z1614,Z5677,Z1614,Z1614⟩,⟨(R u49 Z2682 49),Z7663,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3569⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3883,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1161,(R (R (R Z5169 u38 38) u78 78) u102 102),Z1161,Z1161⟩,⟨Z2009,(R (R Z6498 u30 30) u94 94),Z2009,Z2009⟩,Z2978⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4466,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1306,(R (R Z5291 u38 38) u102 102),Z1306,Z1306⟩,⟨(R u112 (R u107 Z2269 107) 112),(R (R Z7002 u30 30) u94 94),(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R Z3181 u30 30)⟩,⟨⟨(R u45 Z634 45),Z4927,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1503,(R (R Z5565 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2521 113),(R (R Z7457 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3372⟩,⟨⟨(R u84 Z1034 84),(R (R Z5034 u38 38) u102 102),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u16 Z1644 16),Z5722,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u56 Z2745 56),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3715,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1089,(R Z5090 u78 78),Z1089,Z1089⟩,⟨(R Z1779 u102 102),Z5777,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2833,(R (R Z7776 u30 30) u94 94),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z231 65),Z4100,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1189,Z5223,Z1189,Z1189⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6685,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z488,(R (R Z4560 u38 38) u102 102),Z488,Z488⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5473 u38 38) u102 102),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2317 109),Z7172,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3241⟩,⟨⟨(R u16 Z783 16),Z4968,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1581,(R (R Z5609 u38 38) u102 102),Z1581,Z1581⟩,⟨Z2575,(R (R Z7569 u30 30) u94 94),Z2575,Z2575⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1122,(R Z5117 u78 78),Z1122,Z1122⟩,⟨Z1852,(R (R Z5836 u38 38) u102 102),Z1852,Z1852⟩,⟨(R u56 Z2853 56),Z7797,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z319,(R Z4168 u78 78),Z319,Z319⟩,⟨Z1229,Z5248,Z1229,Z1229⟩,⟨Z2203,(R (R Z6848 u30 30) u94 94),Z2203,Z2203⟩,Z3080⟩,⟨⟨(R u43 Z531 43),(R (R Z4640 u38 38) u102 102),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1403,Z5518,Z1403,Z1403⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7260 u30 30) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3271⟩,⟨⟨(R u84 Z920 84),Z4991,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1602,Z5653,Z1602,Z1602⟩,⟨(R u56 Z2633 56),(R (R Z7634 u30 30) u94 94),(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1149,(R Z5145 u78 78),Z1149,Z1149⟩,⟨Z1886,Z6306,Z1886,Z1886⟩,(R u113 Z2937 113)⟩,⟨⟨Z344,(R (R Z4340 u38 38) u102 102),Z344,Z344⟩,⟨Z1276,(R (R Z5269 u38 38) u102 102),Z1276,Z1276⟩,⟨(R u107 Z2234 107),(R (R Z6937 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3137 109)⟩,⟨⟨Z589,(R Z4910 u78 78),Z589,Z589⟩,⟨Z1429,Z5548,Z1429,Z1429⟩,⟨(R u113 Z2508 113),Z7419,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3319⟩,⟨⟨(R u84 Z970 84),Z5011,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1618,(R (R Z5684 u38 38) u102 102),Z1618,Z1618⟩,⟨(R u49 Z2700 49),(R Z7696 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),(R Z4051 u78 78),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1166,(R Z5176 u78 78),Z1166,Z1166⟩,⟨Z2026,(R (R (R Z6535 u30 30) u92 92) u94 94),Z2026,Z2026⟩,Z2987⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4480,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1311,Z5311,Z1311,Z1311⟩,⟨(R u112 (R u107 Z2274 107) 112),(R (R Z7006 u30 30) u94 94),(R u112 (R u107 Z2274 107) 112),(R u112 (R u107 Z2274 107) 112)⟩,Z3186⟩,⟨⟨(R u109 Z663 109),Z4931,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1510,Z5574,Z1510,Z1510⟩,⟨(R u49 Z2526 49),Z7485,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3380⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z5045,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R Z5731 u38 38) u102 102),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨Z2778,(R (R (R Z7740 u30 30) u92 92) u94 94),Z2778,Z2778⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1051,(R Z5060 u78 78),Z1051,Z1051⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5753 u38 38) u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2785 u102 102),(R Z7753 u92 92),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4070,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨Z1176,(R Z5192 u78 78),Z1176,Z1176⟩,⟨(R Z2043 u111 111),(R (R Z6574 u30 30) u94 94),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2993⟩,⟨⟨(R u65 Z437 65),Z4512,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1322,Z5437,Z1322,Z1322⟩,⟨(R u45 Z2299 45),(R (R Z7098 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3207 u94 94)⟩,⟨⟨Z724,Z4953,Z724,Z724⟩,⟨(R Z1517 u94 94),Z5587,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2532 49),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3388⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z1095,(R Z5103 u78 78),Z1095,Z1095⟩,⟨(R u43 Z1789 43),(R (R Z5790 u38 38) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2838 u120 120),(R (R Z7782 u30 30) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z244,(R Z4124 u78 78),Z244,Z244⟩,⟨Z1194,Z5233,Z1194,Z1194⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6739 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z501,Z4582,Z501,Z501⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5487 u38 38) u102 102),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z7218 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3252⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4976,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1586,Z5616,Z1586,Z1586⟩,⟨(R u113 Z2602 113),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,(R Z5126 u78 78),Z1131,Z1131⟩,⟨Z1862,Z5962,Z1862,Z1862⟩,⟨(R u56 Z2860 56),Z7828,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u72 Z328 72),Z4206,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u84 Z1238 84),Z5256,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u43 Z2213 43),(R (R Z6853 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3100 u92 92)⟩,⟨⟨(R u107 Z551 107),Z4688,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1410 u92 92),Z5525,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),Z7269,(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,(R u56 Z3282 56)⟩,⟨⟨Z934,Z4996,Z934,Z934⟩,⟨Z1607,Z5663,Z1607,Z1607⟩,⟨Z2662,(R (R Z7653 u30 30) u94 94),Z2662,Z2662⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1154,(R Z5154 u78 78),Z1154,Z1154⟩,⟨(R u45 Z1904 45),Z6334,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2958⟩,⟨⟨(R u72 Z385 72),Z4414,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1287,Z5276,Z1287,Z1287⟩,⟨Z2242,(R (R Z6962 u30 30) u94 94),Z2242,Z2242⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z615 u92 92),(R Z4919 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1439 u20 20),Z5556,(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u113 Z2513 113),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3337⟩,⟨⟨(R u84 Z1019 84),Z5019,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1623,Z5708,Z1623,Z1623⟩,⟨(R u113 Z2718 113),(R (R Z7704 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,(R Z5064 u78 78),Z1067,Z1067⟩,⟨Z1731,(R (R Z5762 u38 38) u102 102),Z1731,Z1731⟩,⟨(R u56 Z2795 56),(R Z7768 u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u1 Z200 1),Z4084,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1180,Z5213,Z1180,Z1180⟩,⟨(R Z2048 u111 111),(R (R Z6590 u30 30) u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2997⟩,⟨⟨Z466,(R (R Z4524 u38 38) u102 102),Z466,Z466⟩,⟨(R Z1330 u30 30),Z5451,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2307 45),(R (R Z7138 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3211⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4959,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1574,Z5596,Z1574,Z1574⟩,⟨(R u113 Z2552 113),(R (R Z7534 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,(R Z5108 u78 78),Z1101,Z1101⟩,⟨Z1833,Z5816,Z1833,Z1833⟩,⟨(R u56 Z2845 56),(R (R Z7788 u30 30) u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4152 u78 78),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1198,Z5237,Z1198,Z1198⟩,⟨Z2176,(R (R Z6797 u30 30) u94 94),Z2176,Z2176⟩,Z3052⟩,⟨⟨(R Z508 u78 78),(R (R Z4592 u38 38) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1371,Z5507,Z1371,Z1371⟩,⟨(R u45 Z2335 45),(R (R Z7239 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4980,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1590,(R (R Z5629 u38 38) u102 102),Z1590,Z1590⟩,⟨(R u113 Z2612 113),(R (R Z7600 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u94 94),(R Z5135 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1873,(R (R Z5994 u30 30) u94 94),Z1873,Z1873⟩,⟨(R u56 Z2865 56),Z7851,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4232,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1254,(R (R Z5260 u38 38) u102 102),Z1254,Z1254⟩,⟨(R u43 Z2225 43),Z6857,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3104 u92 92)⟩,⟨⟨Z559,Z4730,Z559,Z559⟩,⟨Z1416,Z5532,Z1416,Z1416⟩,⟨(R u49 Z2490 49),Z7288,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3297⟩,⟨⟨(R Z958 u20 20),Z5002,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1611,Z5670,Z1611,Z1611⟩,⟨(R u84 Z2674 84),(R (R Z7657 u30 30) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3555⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3880,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1158,(R Z5162 u78 78),Z1158,Z1158⟩,⟨Z1996,Z6390,Z1996,Z1996⟩,Z2970⟩,⟨⟨(R u72 Z392 72),Z4430,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1302,(R (R Z5286 u38 38) u102 102),Z1302,Z1302⟩,⟨(R u43 Z2250 43),(R (R Z6983 u30 30) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3158⟩,⟨⟨(R u45 Z622 45),Z4924,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1490 u30 30),(R (R Z5560 u38 38) u102 102),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2517 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3355⟩,⟨⟨(R u84 Z1027 84),(R (R Z5029 u38 38) u102 102),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u16 Z1633 16),Z5714,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2726 113),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1072,(R Z5070 u78 78),Z1072,Z1072⟩,⟨(R Z1756 u38 38),Z5772,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2827,(R (R Z7773 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4091 u38 38) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1186,Z5220,Z1186,Z1186⟩,⟨(R u72 Z2082 72),Z6618,(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u43 Z3009 43)⟩,⟨⟨Z477,Z4550,Z477,Z477⟩,⟨Z1342,Z5461,Z1342,Z1342⟩,⟨(R u109 Z2314 109),(R (R Z7142 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3236⟩,⟨⟨(R Z776 u111 111),Z4965,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1578,Z5606,Z1578,Z1578⟩,⟨(R u113 Z2556 113),Z7543,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,(R Z5114 u78 78),Z1108,Z1108⟩,⟨Z1843,(R (R Z5826 u38 38) u102 102),Z1843,Z1843⟩,⟨(R u56 Z2850 56),(R (R Z7793 u30 30) u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u72 Z285 72),(R (R (R Z4159 u38 38) u78 78) u102 102),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u56 Z1216 56),Z5245,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2199,(R (R Z6830 u30 30) u94 94),Z2199,Z2199⟩,Z3075⟩,⟨⟨(R u43 Z519 43),(R (R Z4624 u38 38) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1384,Z5511,Z1384,Z1384⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z7256 u92 92),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,(R u56 Z3266 56)⟩,⟨⟨(R Z904 u20 20),Z4988,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1599,Z5650,Z1599,Z1599⟩,⟨(R u113 Z2617 113),(R (R Z7604 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1146 u94 94),(R (R (R Z5140 u38 38) u78 78) u102 102),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1880,Z6178,Z1880,Z1880⟩,(R u113 Z2921 113)⟩,⟨⟨Z340,Z4249,Z340,Z340⟩,⟨Z1266,Z5266,Z1266,Z1266⟩,⟨(R u107 Z2230 107),(R (R Z6908 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u16 Z577 16),(R Z4907 u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1423,Z5539,Z1423,Z1423⟩,⟨(R u49 Z2505 49),(R (R Z7402 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u112 Z3309 112)⟩,⟨⟨(R u84 Z967 84),Z5006,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1615,Z5678,Z1615,Z1615⟩,⟨(R u49 Z2688 49),Z7672,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),Z3884,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1163,(R (R (R Z5170 u38 38) u78 78) u102 102),Z1163,Z1163⟩,⟨Z2017,Z6522,Z2017,Z2017⟩,Z2982⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4472,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1307,Z5300,Z1307,Z1307⟩,⟨(R u107 Z2271 107),(R (R Z7003 u30 30) u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3182 u30 30)⟩,⟨⟨(R u109 Z657 109),Z4928,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1506,Z5569,Z1506,Z1506⟩,⟨(R u49 Z2523 49),(R (R Z7458 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3373⟩,⟨⟨(R (R u84 Z1036 84) u92 92),(R (R Z5035 u38 38) u102 102),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u16 Z1645 16),(R (R Z5726 u38 38) u102 102),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u56 Z2747 56),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R (R (R Z5094 u38 38) u78 78) u102 102),Z1090,Z1090⟩,⟨(R Z1780 u102 102),Z5778,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2834 u120 120),(R (R Z7777 u30 30) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4112,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,Z5224,Z1190,Z1190⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6690,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u107 Z3031 107)⟩,⟨⟨Z489,Z4562,Z489,Z489⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5481 u38 38) u102 102),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z7193 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3242⟩,⟨⟨(R u16 Z789 16),Z4969,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1582,Z5610,Z1582,Z1582⟩,⟨(R u49 Z2576 49),Z7573,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,(R (R (R Z5119 u38 38) u78 78) u102 102),Z1124,Z1124⟩,⟨Z1853,(R (R Z5837 u38 38) u102 102),Z1853,Z1853⟩,⟨(R u56 Z2855 56),Z7798,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z320,(R Z4180 u78 78),Z320,Z320⟩,⟨(R u72 Z1230 72),Z5249,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2204,(R (R Z6849 u30 30) u94 94),Z2204,Z2204⟩,Z3083⟩,⟨⟨(R u107 Z542 107),(R (R Z4642 u38 38) u102 102),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1404,Z5519,Z1404,Z1404⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7261 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u84 Z921 84),Z4992,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1603,(R (R Z5655 u38 38) u102 102),Z1603,Z1603⟩,⟨(R u56 Z2634 56),(R (R (R Z7643 u30 30) u92 92) u94 94),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1150,(R Z5146 u78 78),Z1150,Z1150⟩,⟨Z1887,(R (R Z6313 u30 30) u94 94),Z1887,Z1887⟩,Z2942⟩,⟨⟨Z346,Z4370,Z346,Z346⟩,⟨Z1278,Z5270,Z1278,Z1278⟩,⟨(R u107 Z2238 107),Z6939,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3139 109)⟩,⟨⟨Z593,(R Z4911 u78 78),Z593,Z593⟩,⟨Z1432,Z5549,Z1432,Z1432⟩,⟨(R u113 Z2509 113),(R (R Z7425 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3321⟩,⟨⟨(R u84 Z971 84),(R (R Z5013 u38 38) u102 102),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1619,(R (R Z5685 u38 38) u102 102),Z1619,Z1619⟩,⟨(R u113 Z2708 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4052 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1167,(R Z5177 u78 78),Z1167,Z1167⟩,⟨Z2028,(R Z6537 u92 92),Z2028,Z2028⟩,Z2988⟩,⟨⟨Z406,(R (R Z4484 u38 38) u102 102),Z406,Z406⟩,⟨Z1315,Z5312,Z1315,Z1315⟩,⟨(R u112 (R u107 Z2275 107) 112),(R (R Z7007 u30 30) u94 94),(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,Z3195⟩,⟨⟨(R u109 Z664 109),Z4934,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1513 u94 94),Z5576,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2528 49),Z7488,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3382⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z5054,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5740,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z7741 u92 92),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1063,(R Z5061 u78 78),Z1063,Z1063⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5758,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z7762 u92 92),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u84 Z187 84),Z4074,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1177,Z5209,Z1177,Z1177⟩,⟨(R Z2044 u111 111),(R (R Z6582 u30 30) u94 94),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2994⟩,⟨⟨(R u65 Z440 65),Z4514,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1323,Z5440,Z1323,Z1323⟩,⟨(R u45 Z2300 45),(R (R Z7109 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3208 u94 94)⟩,⟨⟨(R u16 Z732 16),Z4954,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1518,(R (R Z5590 u38 38) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2549 113),(R (R Z7531 u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1096,(R Z5104 u78 78),Z1096,Z1096⟩,⟨(R u107 Z1815 107),(R (R Z5793 u38 38) u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2841 56),(R (R Z7783 u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z247,(R Z4142 u78 78),Z247,Z247⟩,⟨Z1195,Z5234,Z1195,Z1195⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6755 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z505,Z4584,Z505,Z505⟩,⟨Z1360,Z5491,Z1360,Z1360⟩,⟨(R u109 Z2327 109),(R (R Z7229 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4977,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1587,(R (R Z5617 u38 38) u102 102),Z1587,Z1587⟩,⟨(R u113 Z2603 113),(R (R Z7597 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,(R Z5127 u78 78),Z1133,Z1133⟩,⟨Z1863,Z5974,Z1863,Z1863⟩,⟨(R u56 Z2861 56),Z7834,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u72 Z329 72),Z4208,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5257,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨(R u43 Z2214 43),(R (R Z6854 u30 30) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3101 u92 92)⟩,⟨⟨(R u107 Z554 107),Z4692,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1411 u92 92),Z5529,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z7270,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,(R u112 Z3293 112)⟩,⟨⟨Z936,Z4999,Z936,Z936⟩,⟨Z1608,(R (R Z5664 u38 38) u102 102),Z1608,Z1608⟩,⟨(R u84 Z2663 84),(R (R Z7654 u30 30) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R Z5155 u78 78),Z1155,Z1155⟩,⟨(R u45 Z1905 45),Z6338,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2959⟩,⟨⟨(R u72 Z386 72),Z4416,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1292,(R (R Z5277 u38 38) u102 102),Z1292,Z1292⟩,⟨(R u43 Z2244 43),Z6967,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4920 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1466,Z5557,Z1466,Z1466⟩,⟨(R u113 Z2514 113),(R Z7450 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩,⟨⟨(R u84 Z1021 84),Z5020,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1624,(R (R Z5709 u38 38) u102 102),Z1624,Z1624⟩,⟨(R u113 Z2719 113),Z7709,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1068,(R (R (R Z5065 u38 38) u78 78) u102 102),Z1068,Z1068⟩,⟨Z1745,(R (R Z5765 u38 38) u102 102),Z1745,Z1745⟩,⟨(R u56 Z2796 56),(R (R Z7769 u30 30) u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u1 Z206 1),Z4088,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1183,(R (R Z5214 u38 38) u102 102),Z1183,Z1183⟩,⟨Z2049,(R (R Z6594 u30 30) u94 94),Z2049,Z2049⟩,Z2998⟩,⟨⟨Z471,Z4532,Z471,Z471⟩,⟨(R Z1332 u30 30),Z5453,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u45 Z2309 45),(R (R Z7139 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3232⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4960,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1575,Z5597,Z1575,Z1575⟩,⟨(R u113 Z2553 113),(R (R Z7535 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1102,(R Z5109 u78 78),Z1102,Z1102⟩,⟨Z1837,(R (R Z5817 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u56 Z2846 56),(R (R Z7790 u30 30) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4156 u78 78),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1201,(R (R Z5239 u38 38) u102 102),Z1201,Z1201⟩,⟨Z2177,(R (R Z6809 u30 30) u94 94),Z2177,Z2177⟩,Z3067⟩,⟨⟨(R Z510 u78 78),Z4600,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1381,Z5508,Z1381,Z1381⟩,⟨(R u45 Z2336 45),Z7246,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4981,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1591,(R (R Z5630 u38 38) u102 102),Z1591,Z1591⟩,⟨(R u113 Z2613 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u94 94),(R Z5136 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1875,(R (R Z6066 u30 30) u94 94),Z1875,Z1875⟩,(R u56 Z2866 56)⟩,⟨⟨(R u72 Z334 72),Z4244,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1255,Z5261,Z1255,Z1255⟩,⟨(R u107 Z2226 107),Z6858,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3105⟩,⟨⟨Z565,Z4732,Z565,Z565⟩,⟨Z1417,Z5533,Z1417,Z1417⟩,⟨(R u49 Z2495 49),Z7289,(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u112 Z3300 112)⟩,⟨⟨(R Z959 u20 20),Z5003,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1612,Z5671,Z1612,Z1612⟩,⟨(R Z2675 u120 120),(R (R Z7658 u30 30) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3564⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3881,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1159,(R (R (R Z5165 u38 38) u78 78) u102 102),Z1159,Z1159⟩,⟨Z2000,(R (R Z6414 u30 30) u94 94),Z2000,Z2000⟩,Z2973⟩,⟨⟨(R u72 Z395 72),Z4458,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1304,(R (R Z5289 u38 38) u102 102),Z1304,Z1304⟩,⟨(R u43 Z2251 43),(R (R (R Z6992 u30 30) u92 92) u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3179⟩,⟨⟨(R u45 Z625 45),Z4925,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1491 u30 30),(R (R Z5563 u38 38) u102 102),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u113 Z2518 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3357⟩,⟨⟨(R u84 Z1028 84),(R (R Z5030 u38 38) u102 102),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u16 Z1635 16),Z5715,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2734,(R (R (R Z7734 u30 30) u92 92) u94 94),Z2734,Z2734⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5071 u78 78),Z1076,Z1076⟩,⟨Z1771,Z5773,Z1771,Z1771⟩,⟨Z2828,(R (R Z7774 u30 30) u94 94),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4092 u38 38) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1187,Z5221,Z1187,Z1187⟩,⟨(R u112 (R u72 Z2084 72) 112),Z6677,(R u112 (R u72 Z2084 72) 112),(R u112 (R u72 Z2084 72) 112)⟩,(R u43 Z3015 43)⟩,⟨⟨Z478,Z4552,Z478,Z478⟩,⟨Z1343,Z5463,Z1343,Z1343⟩,⟨(R u109 Z2315 109),(R (R Z7143 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3238⟩,⟨⟨(R u16 Z778 16),Z4966,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1579,Z5607,Z1579,Z1579⟩,⟨(R u113 Z2557 113),Z7565,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,(R Z5115 u78 78),Z1111,Z1111⟩,⟨Z1849,(R (R Z5827 u38 38) u102 102),Z1849,Z1849⟩,⟨(R u56 Z2851 56),(R (R Z7795 u30 30) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (R Z4160 u38 38) u78 78) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5246,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2201,(R (R (R Z6839 u30 30) u92 92) u94 94),Z2201,Z2201⟩,Z3077⟩,⟨⟨(R u43 Z522 43),(R (R Z4626 u38 38) u102 102),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1385,Z5512,Z1385,Z1385⟩,⟨(R u109 Z2361 109),(R (R Z7257 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3268⟩,⟨⟨(R Z906 u20 20),Z4989,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1600,Z5651,Z1600,Z1600⟩,⟨Z2626,Z7609,Z2626,Z2626⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u94 94),(R Z5141 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1884,Z6190,Z1884,Z1884⟩,(R u113 Z2924 113)⟩,⟨⟨Z341,Z4251,Z341,Z341⟩,⟨Z1267,Z5267,Z1267,Z1267⟩,⟨(R u107 Z2232 107),Z6933,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u45 Z3121 45)⟩,⟨⟨Z579,(R Z4908 u78 78),Z579,Z579⟩,⟨Z1425,(R (R Z5543 u38 38) u102 102),Z1425,Z1425⟩,⟨(R u113 Z2506 113),Z7411,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u84 Z968 84),Z5009,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1616,Z5679,Z1616,Z1616⟩,⟨(R u49 Z2694 49),Z7686,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3885,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1164,(R (R (R Z5171 u38 38) u78 78) u102 102),Z1164,Z1164⟩,⟨Z2020,(R (R (R Z6533 u30 30) u92 92) u94 94),Z2020,Z2020⟩,Z2984⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4474,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1309,Z5301,Z1309,Z1309⟩,⟨(R u107 Z2272 107),(R (R Z7004 u30 30) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u109 Z659 109),(R (R Z4929 u38 38) u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1507,Z5570,Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩,⟨⟨(R (R u84 Z1037 84) u92 92),Z5040,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1647 u30 30),(R (R Z5729 u38 38) u102 102),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u56 Z2749 56),(R (R (R Z7738 u30 30) u92 92) u94 94),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R Z5099 u78 78),Z1091,Z1091⟩,⟨Z1781,Z5786,Z1781,Z1781⟩,⟨(R Z2835 u120 120),(R (R Z7778 u30 30) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z4116,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1191,Z5225,Z1191,Z1191⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6705,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3033 107)⟩,⟨⟨Z495,Z4568,Z495,Z495⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5482 u38 38) u102 102),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2323 109),Z7201,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3244⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R Z4971 u38 38) u102 102),(R (R u16 (R Z802 u8 8) 16) u48 48),(R (R u16 (R Z802 u8 8) 16) u48 48)⟩,⟨Z1583,Z5611,Z1583,Z1583⟩,⟨(R u49 Z2579 49),Z7574,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,(R Z5121 u78 78),Z1125,Z1125⟩,⟨Z1856,Z5850,Z1856,Z1856⟩,⟨(R u56 Z2856 56),Z7803,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4184 u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u84 Z1232 84),(R (R Z5250 u38 38) u102 102),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2205,(R (R Z6850 u30 30) u94 94),Z2205,Z2205⟩,Z3089⟩,⟨⟨(R u107 Z545 107),(R (R Z4644 u38 38) u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1407 u92 92),Z5521,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u112 Z2475 112),(R (R Z7262 u30 30) u94 94),(R u112 Z2475 112),(R u112 Z2475 112)⟩,(R u56 Z3275 56)⟩,⟨⟨(R u84 Z923 84),Z4993,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1604,Z5660,Z1604,Z1604⟩,⟨(R u56 Z2639 56),(R Z7648 u92 92),(R u56 Z2639 56),(R u56 Z2639 56)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1151,(R Z5147 u78 78),Z1151,Z1151⟩,⟨Z1888,(R (R Z6314 u30 30) u94 94),Z1888,Z1888⟩,Z2946⟩,⟨⟨(R u72 Z380 72),Z4378,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1281,Z5271,Z1281,Z1281⟩,⟨(R u107 Z2239 107),Z6942,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (R Z4913 u38 38) u78 78) u102 102),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1434 u20 20),Z5550,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u113 Z2510 113),Z7430,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3322⟩,⟨⟨Z988,Z5014,Z988,Z988⟩,⟨Z1620,(R (R Z5686 u38 38) u102 102),Z1620,Z1620⟩,⟨(R u113 Z2712 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3581⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4054,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1172,(R Z5180 u78 78),Z1172,Z1172⟩,⟨Z2032,(R Z6554 u92 92),Z2032,Z2032⟩,Z2989⟩,⟨⟨(R u1 Z414 1),Z4490,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1316,(R (R Z5423 u38 38) u102 102),Z1316,Z1316⟩,⟨(R u107 Z2277 107),(R (R Z7008 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3198⟩,⟨⟨(R Z665 u78 78),Z4935,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1514 u94 94),Z5584,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2529 49),(R (R Z7492 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3384⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z5055,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R Z1676 u80 80) u92 92),Z5750,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R Z2782 u120 120),(R Z7744 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1064,(R Z5062 u78 78),Z1064,Z1064⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5760,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2787,(R Z7765 u92 92),Z2787,Z2787⟩⟩,⟨⟨Z194,Z4076,Z194,Z194⟩,⟨Z1178,Z5210,Z1178,Z1178⟩,⟨(R Z2046 u111 111),(R (R Z6586 u30 30) u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2995⟩,⟨⟨Z455,Z4516,Z455,Z455⟩,⟨Z1327,Z5443,Z1327,Z1327⟩,⟨(R u45 Z2301 45),(R (R Z7119 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3209 u94 94)⟩,⟨⟨Z750,Z4955,Z750,Z750⟩,⟨Z1572,Z5591,Z1572,Z1572⟩,⟨(R u113 Z2550 113),(R (R Z7532 u30 30) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1098,(R Z5106 u78 78),Z1098,Z1098⟩,⟨(R u107 Z1827 107),(R (R Z5794 u38 38) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2843 56),(R (R Z7784 u30 30) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z264,(R Z4144 u78 78),Z264,Z264⟩,⟨Z1196,Z5235,Z1196,Z1196⟩,⟨Z2155,(R (R Z6784 u30 30) u94 94),Z2155,Z2155⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z506 u78 78),Z4586,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1362,Z5493,Z1362,Z1362⟩,⟨(R (R u109 Z2328 109) u111 111),Z7236,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4978,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1588,Z5622,Z1588,Z1588⟩,⟨(R u113 Z2604 113),(R (R Z7598 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1134,(R Z5128 u78 78),Z1134,Z1134⟩,⟨Z1869,Z5986,Z1869,Z1869⟩,⟨(R u56 Z2862 56),Z7847,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u72 Z330 72),(R (R Z4223 u38 38) u102 102),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u72 Z1241 72),Z5258,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u43 Z2222 43),(R (R Z6855 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u107 Z556 107),Z4724,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1412,Z5530,Z1412,Z1412⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z7285,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,Z3294⟩,⟨⟨Z954,Z5000,Z954,Z954⟩,⟨Z1609,Z5665,Z1609,Z1609⟩,⟨(R u84 Z2664 84),(R (R Z7655 u30 30) u94 94),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3547⟩⟩,⟨⟨⟨Z139,Z3878,Z139,Z139⟩,⟨Z1156,(R Z5156 u78 78),Z1156,Z1156⟩,⟨(R u109 Z1931 109),(R Z6362 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2962⟩,⟨⟨(R u72 Z389 72),Z4418,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1293,Z5283,Z1293,Z1293⟩,⟨(R u43 Z2245 43),(R (R Z6973 u30 30) u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4922,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1477,Z5558,Z1477,Z1477⟩,⟨(R u113 Z2515 113),(R Z7452 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩,⟨⟨(R u84 Z1022 84),(R (R Z5021 u38 38) u102 102),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1625,Z5710,Z1625,Z1625⟩,⟨(R u113 Z2720 113),Z7729,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1070,(R Z5066 u78 78),Z1070,Z1070⟩,⟨(R Z1754 u38 38),(R (R Z5766 u38 38) u102 102),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u56 Z2797 56),(R (R Z7771 u30 30) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4089 u38 38) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1184,Z5216,Z1184,Z1184⟩,⟨(R u56 Z2055 56),(R (R Z6598 u30 30) u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z2999⟩,⟨⟨Z472,Z4541,Z472,Z472⟩,⟨(R Z1333 u30 30),(R (R Z5456 u38 38) u102 102),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z7140 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3234⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4963,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1576,Z5598,Z1576,Z1576⟩,⟨(R u113 Z2554 113),(R (R Z7536 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z5112 u78 78),Z1105,Z1105⟩,⟨Z1840,(R (R Z5821 u38 38) u102 102),Z1840,Z1840⟩,⟨(R u56 Z2847 56),(R (R Z7791 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R Z4157 u38 38) u78 78) u102 102),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u56 Z1205 56),Z5241,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2178,(R (R Z6820 u30 30) u94 94),Z2178,Z2178⟩,Z3073⟩,⟨⟨(R Z511 u78 78),Z4616,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1382,Z5509,Z1382,Z1382⟩,⟨(R u45 Z2339 45),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3264⟩,⟨⟨Z883,(R (R Z4983 u38 38) u102 102),Z883,Z883⟩,⟨Z1592,(R (R Z5631 u38 38) u102 102),Z1592,Z1592⟩,⟨(R u113 Z2614 113),(R (R Z7602 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1144,(R Z5137 u78 78),Z1144,Z1144⟩,⟨Z1876,(R (R Z6134 u30 30) u94 94),Z1876,Z1876⟩,(R u49 Z2902 49)⟩,⟨⟨(R u72 Z335 72),Z4246,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1257,Z5262,Z1257,Z1257⟩,⟨(R u107 Z2228 107),Z6882,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 Z570 16),(R Z4904 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1419,(R (R Z5534 u38 38) u102 102),Z1419,Z1419⟩,⟨(R u49 Z2496 49),Z7291,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u112 Z3302 112)⟩,⟨⟨(R Z960 u20 20),(R (R Z5004 u38 38) u102 102),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1613,(R (R Z5672 u38 38) u102 102),Z1613,Z1613⟩,⟨Z2681,(R (R Z7659 u30 30) u94 94),Z2681,Z2681⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3882,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1160,(R (R (R Z5166 u38 38) u78 78) u102 102),Z1160,Z1160⟩,⟨Z2006,(R (R Z6458 u30 30) u94 94),Z2006,Z2006⟩,Z2976⟩,⟨⟨(R u72 Z398 72),Z4462,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1305,(R (R Z5290 u38 38) u102 102),Z1305,Z1305⟩,⟨(R u43 Z2252 43),(R (R Z7001 u30 30) u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3180 u30 30)⟩,⟨⟨(R u45 Z628 45),Z4926,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1492,(R (R Z5564 u38 38) u102 102),Z1492,Z1492⟩,⟨(R u113 Z2519 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3359⟩,⟨⟨(R u84 Z1031 84),(R (R Z5033 u38 38) u102 102),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u16 Z1642 16),Z5716,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u56 Z2736 56),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1088,(R Z5072 u78 78),Z1088,Z1088⟩,⟨(R Z1778 u102 102),Z5776,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2831,(R (R Z7775 u30 30) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z227 65),Z4098,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1188,Z5222,Z1188,Z1188⟩,⟨(R u112 (R u72 Z2093 72) 112),Z6678,(R u112 (R u72 Z2093 72) 112),(R u112 (R u72 Z2093 72) 112)⟩,(R u43 Z3018 43)⟩,⟨⟨Z480,(R (R Z4558 u38 38) u102 102),Z480,Z480⟩,⟨Z1353,(R (R Z5465 u38 38) u102 102),Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R (R Z7144 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3239⟩,⟨⟨(R u16 Z780 16),Z4967,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1580,Z5608,Z1580,Z1580⟩,⟨(R u113 Z2558 113),(R Z7568 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5116 u78 78),Z1114,Z1114⟩,⟨Z1850,(R (R Z5835 u38 38) u102 102),Z1850,Z1850⟩,⟨(R u56 Z2852 56),(R (R Z7796 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z300,(R Z4166 u78 78),Z300,Z300⟩,⟨(R u84 Z1228 84),Z5247,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2202,(R Z6840 u92 92),Z2202,Z2202⟩,Z3078⟩,⟨⟨(R u43 Z528 43),(R (R Z4628 u38 38) u102 102),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1397,(R (R Z5513 u38 38) u102 102),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7258 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u56 Z3269 56)⟩,⟨⟨(R Z907 u20 20),Z4990,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1601,Z5652,Z1601,Z1601⟩,⟨Z2628,Z7631,Z2628,Z2628⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R Z5142 u78 78),Z1148,Z1148⟩,⟨Z1885,(R (R Z6198 u30 30) u94 94),Z1885,Z1885⟩,(R u113 Z2928 113)⟩,⟨⟨Z343,Z4328,Z343,Z343⟩,⟨Z1270,Z5268,Z1270,Z1270⟩,⟨(R u107 Z2233 107),Z6934,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u16 Z582 16),(R Z4909 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1426,Z5544,Z1426,Z1426⟩,⟨(R u113 Z2507 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3317⟩,⟨⟨(R u84 Z969 84),Z5010,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1617,(R (R Z5681 u38 38) u102 102),Z1617,Z1617⟩,⟨(R u49 Z2699 49),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3886,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1165,(R Z5172 u78 78),Z1165,Z1165⟩,⟨Z2021,(R (R (R Z6534 u30 30) u92 92) u94 94),Z2021,Z2021⟩,Z2985⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4476,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1310,Z5310,Z1310,Z1310⟩,⟨(R u112 (R u107 Z2273 107) 112),(R (R Z7005 u30 30) u94 94),(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,(R Z3184 u30 30)⟩,⟨⟨(R u109 Z660 109),Z4930,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1509,Z5571,Z1509,Z1509⟩,⟨(R u49 Z2525 49),(R (R Z7460 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3378⟩,⟨⟨(R u84 Z1038 84),Z5044,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1660,(R (R Z5730 u38 38) u102 102),Z1660,Z1660⟩,⟨Z2769,(R (R (R Z7739 u30 30) u92 92) u94 94),Z2769,Z2769⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1093,(R Z5100 u78 78),Z1093,Z1093⟩,⟨(R Z1782 u102 102),Z5787,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2836 u120 120),(R (R Z7779 u30 30) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z4118,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1192,(R (R Z5227 u38 38) u102 102),Z1192,Z1192⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6722 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z499,Z4578,Z499,Z499⟩,⟨(R Z1357 u92 92),(R (R Z5485 u38 38) u102 102),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2324 109),(R (R Z7206 u30 30) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3246⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4972,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1584,Z5614,Z1584,Z1584⟩,⟨(R u49 Z2588 49),Z7575,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,(R Z5124 u78 78),Z1127,Z1127⟩,⟨Z1858,Z5852,Z1858,Z1858⟩,⟨(R u56 Z2858 56),Z7816,(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4188 u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5251,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u43 Z2210 43),(R (R Z6851 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3095⟩,⟨⟨(R u107 Z547 107),(R (R Z4646 u38 38) u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1408 u92 92),Z5522,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u112 Z2478 112),(R (R Z7263 u30 30) u94 94),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3277⟩,⟨⟨(R u84 Z924 84),(R (R Z4994 u38 38) u102 102),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1605,Z5661,Z1605,Z1605⟩,⟨(R u56 Z2645 56),(R Z7649 u92 92),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1152,(R (R (R Z5149 u38 38) u78 78) u102 102),Z1152,Z1152⟩,⟨Z1889,(R (R Z6315 u30 30) u94 94),Z1889,Z1889⟩,Z2949⟩,⟨⟨(R u72 Z382 72),(R (R Z4392 u38 38) u102 102),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1284,Z5274,Z1284,Z1284⟩,⟨(R u107 Z2240 107),(R (R Z6950 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z613 u80 80),(R Z4915 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1435 u20 20),(R (R Z5551 u38 38) u102 102),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u113 Z2511 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3325⟩,⟨⟨(R u84 Z1016 84),Z5015,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1621,Z5705,Z1621,Z1621⟩,⟨(R u113 Z2713 113),(R (R Z7702 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u84 (R u72 Z184 72) 84),Z4056,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1173,(R Z5190 u78 78),Z1173,Z1173⟩,⟨Z2038,(R Z6558 u92 92),Z2038,Z2038⟩,Z2991⟩,⟨⟨Z429,Z4492,Z429,Z429⟩,⟨Z1317,Z5432,Z1317,Z1317⟩,⟨(R u107 Z2278 107),(R (R Z7073 u30 30) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3205⟩,⟨⟨(R u16 Z682 16),Z4936,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1515 u94 94),Z5585,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2530 49),(R (R Z7503 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3385⟩,⟨⟨Z1042,Z5056,Z1042,Z1042⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),Z5751,(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7745 u92 92),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26817 ok26817)
