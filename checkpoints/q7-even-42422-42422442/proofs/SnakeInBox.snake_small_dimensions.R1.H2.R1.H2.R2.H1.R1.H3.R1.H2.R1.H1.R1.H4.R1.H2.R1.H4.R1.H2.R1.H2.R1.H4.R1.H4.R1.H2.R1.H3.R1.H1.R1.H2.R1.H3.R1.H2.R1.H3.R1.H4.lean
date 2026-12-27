import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s25843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211577) (lf 57349) (lf 57349)) (node (lf 1053944578863022218) (lf 113262583201856) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121510062301325) (lf 950356287525617672) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040960235) (lf 8560118003799113007142) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 3178869) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308953267) (lf 7822257240352062128152) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 116009885728810) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488242360368) (lf 1062977062656868412) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282159239) (lf 954870333587488792) (lf 12282159239) (lf 12282159239)) (node (lf 8254890043) (lf 1144006672784932904) (lf 8254890043) (lf 8254890043)) (node (lf 2056413) (lf 738665109706276872) (lf 2056413) (lf 2056413)) (lf 16577781943)) (node (node (lf 88859811084653856798556166) (lf 138548666662936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 9298113876334496874550) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 882782497342455820) (lf 7047258181) (lf 7047258181)) (lf 16980517089))) (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 7315267597) (lf 123158993305676) (lf 7315267597) (lf 7315267597)) (node (lf 100949364644900102929465414) (lf 122604942229516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104396091627) (lf 8707691958588081111082) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 134152365310100) (lf 9372062965723380514840) (lf 134152365310100) (lf 134152365310100)) (node (lf 581655) (lf 1004410480854859824) (lf 581655) (lf 581655)) (lf 16175145169)) (node (node (lf 7969822186296669536392) (lf 138551552344110) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362559519) (lf 9150593959243499175976) (lf 4362559519) (lf 4362559519)) (node (lf 8389369941) (lf 882780298319200264) (lf 8389369941) (lf 8389369941)) (lf 16711884985)) (node (node (lf 57727112241189) (lf 11274666024) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 9150503897146556252218) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 8781442890692871716878) (lf 15369543845) (lf 15369543845)) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3539287) (lf 11074084997) (lf 11074084997)) (node (lf 25841409253391) (lf 136354475212896) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434569) (lf 950356288330924052) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856700463) (lf 7674674293757002055728) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1204243) (lf 548910) (lf 1204243) (lf 1204243)) (node (lf 35737953558553) (lf 1144001175226794014) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023575) (lf 1062965522885083192) (lf 2023575) (lf 2023575)) (lf 68727597867093)) (node (node (lf 1810573) (lf 1116999922857476160) (lf 1810573) (lf 1810573)) (node (lf 8523276319) (lf 1080966172666970158) (lf 8523276319) (lf 8523276319)) (node (lf 1827023) (lf 6789140486433576091660) (lf 1827023) (lf 1827023)) (lf 9372081034555501134010)) (node (node (lf 57728185999369) (lf 13422362670) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 9298059838636526469184) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 8560036937906308562980) (lf 1908841) (lf 1908841)) (lf 3195157))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 7583834161) (lf 9297870665461944008728) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 1062972118612672548) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374734) (lf 936849882932019256) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10268876933) (lf 13826023502) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 8855392005370522796062) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 1071972723750453328) (lf 15101272265) (lf 15101272265)) (lf 16980549845)) (node (node (lf 319523) (lf 1117024662070427760) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 1144046255204073518) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 8707628891700623392780) (lf 1892581) (lf 1892581)) (lf 17114816759)) (node (node (lf 101716705222793) (lf 131953610063926) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535388872717) (lf 8855446073854818779212) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 8707691955289546227748) (lf 136905372803301) (lf 136905372803301)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315267627) (lf 136352327729216) (lf 7315267627) (lf 7315267627)) (node (lf 130305886822541) (lf 1044957718224109576) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846282987) (lf 6789194546121779052586) (lf 16846282987) (lf 16846282987))) (node (node (lf 900803497552822404) (lf 3252619) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12416606373) (lf 9371783742546483036184) (lf 12416606373) (lf 12416606373)) (node (lf 134704470204565) (lf 1004417077522071594) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 8707800059272789360708) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10330428896601853558792) (lf 819744752982736926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 9150422822457658785832) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728715) (lf 6789149491433807593480) (lf 1728715) (lf 1728715)) (lf 66528440393785)) (node (node (lf 127005875314855) (lf 100066161770526) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490512007) (lf 9298276005921082507318) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 1071933684510588940) (lf 7852564549) (lf 7852564549)) (lf 16712081601))) (node (node (node (lf 872488965) (lf 3490125) (lf 872488965) (lf 872488965)) (node (lf 7315365901) (lf 139651667968076) (lf 7315365901) (lf 7315365901)) (node (lf 113813078204559) (lf 1062965519932293132) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057823949) (lf 1062942977796046890) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 6862945487022662680606) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827033) (lf 1044957720908464176) (lf 1827033) (lf 1827033)) (lf 8892402629997261095088)) (node (node (lf 1269899) (lf 1008913531129298998) (lf 1269899) (lf 1269899)) (node (lf 8523358263) (lf 9372062974519473537064) (lf 8523358263) (lf 8523358263)) (node (lf 1843421) (lf 1098953083654209544) (lf 1843421) (lf 1843421)) (lf 8389615731)) (node (node (lf 31338833174537) (lf 109962437656616) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614601) (lf 9371873833230728282170) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 6494019607249497178132) (lf 7047274535) (lf 7047274535)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3318163) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810447) (lf 138554572243056) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192781) (lf 1004393987374891044) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332567834702) (lf 882802288551755824) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 8855256897381701435422) (lf 66524279136281) (lf 66524279136281)) (node (lf 8120901717) (lf 116012436029500) (lf 8120901717) (lf 8120901717)) (lf 13724936101522781798484)) (node (node (lf 10551960965571011592206) (lf 1135017070347386952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575921) (lf 927847081589604398) (lf 4362575921) (lf 4362575921)) (node (lf 12986944728738600517712) (lf 8707601870102859120652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675347548)) (node (node (lf 128104447402149) (lf 15033172014) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181279307) (lf 8855355995265201438784) (lf 7181279307) (lf 7181279307)) (node (lf 66528037642313) (lf 7231889378995314442276) (lf 66528037642313) (lf 66528037642313)) (lf 3408153))) (node (node (node (lf 13355835527) (lf 3260777) (lf 13355835527) (lf 13355835527)) (node (lf 12886352040) (lf 864774695634190360) (lf 12886352040) (lf 12886352040)) (node (lf 1080987069898670280) (lf 1004399485067329574) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 8560226100085774745656) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080579607) (lf 16107724912) (lf 2080579607) (lf 2080579607)) (node (lf 136901614297241) (lf 9371954882630858309662) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711884953) (lf 1071986467847127148) (lf 16711884953) (lf 16711884953)) (lf 8121147507)) (node (node (lf 1368227) (lf 86871619387416) (lf 1368227) (lf 1368227)) (node (lf 97926681115941660810297348) (lf 8264979114614571089974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 6789194529629104635916) (lf 1925351) (lf 1925351)) (lf 17114833137)) (node (node (lf 8560118009301034123428) (lf 105565599039546) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344237589254090412032012) (lf 9150593983432754987092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 1071946878650122276) (lf 136905372803273) (lf 136905372803273)) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 4093992973) (lf 113263120072776) (lf 4093992973) (lf 4093992973)) (node (lf 8707800064226900869260) (lf 950350790235832332) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15772246187) (lf 8560081977201117233194) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 16443138213) (lf 9150485864056349065240) (lf 16443138213) (lf 16443138213)) (node (lf 9002984002601856041108) (lf 1071979318270083114) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16175194289)) (node (node (lf 10330573028832560971784) (lf 954870333990141982) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 137451504222362) (lf 7822320299542938452008) (lf 137451504222362) (lf 137451504222362)) (node (lf 1663131) (lf 765686707470549000) (lf 1663131) (lf 1663131)) (lf 13872496543863466033208)) (node (node (lf 1035927981128999074) (lf 112160789856286) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1646665) (lf 7822284280641524072506) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 9003074034455920082956) (lf 16443580645) (lf 16443580645)) (lf 1144052860462170304))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060971) (lf 136353267253326) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125297806) (lf 950356287928270862) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399416036) (lf 8707746001783609655338) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 112159649513604) (lf 10939990040) (lf 112159649513604) (lf 112159649513604)) (node (lf 135802102669479) (lf 819741997224280094) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728711) (lf 1071979318672736304) (lf 1728711) (lf 1728711)) (lf 16443662515)) (node (node (lf 12550660251) (lf 954870335869190202) (lf 12550660251) (lf 12550660251)) (node (lf 3959873583) (lf 954863182198259758) (lf 3959873583) (lf 3959873583)) (node (lf 16980353229) (lf 639588116927201292) (lf 16980353229) (lf 16980353229)) (lf 16980599027)) (node (node (lf 26940786647049) (lf 123156577386536) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 9371954898024021098554) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257863) (lf 8707655917696434176020) (lf 15638257863) (lf 15638257863)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 139654889193596) (lf 7449468943) (lf 7449468943)) (node (lf 114912858317001) (lf 1004399484933111844) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 1071953475719888944) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10182981044251920580612) (lf 12885426211) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524279021593) (lf 8264979101420431556638) (lf 66524279021593) (lf 66524279021593)) (node (lf 6510288921) (lf 129756532932668) (lf 6510288921) (lf 6510288921)) (lf 16980549875)) (node (node (lf 1581215) (lf 1117004870861127756) (lf 1581215) (lf 1581215)) (node (lf 12953526449) (lf 927851479636181038) (lf 12953526449) (lf 12953526449)) (node (lf 1585320401457315920) (lf 747674507984289804) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 14020088509751603462204)) (node (node (lf 101716168335497) (lf 17046683694) (lf 101716168335497) (lf 101716168335497)) (node (lf 13758980235) (lf 9298113881832055013440) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820872) (lf 8781415881189735350308) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359007))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 131954281685160) (lf 6863008534118911098904) (lf 131954281685160) (lf 131954281685160)) (node (lf 1745107) (lf 1062965521677123622) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 9003074058645175894072) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10268893331) (lf 16912449603) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 9298275992726942973982) (lf 12416524441) (lf 12416524441)) (node (lf 1007699) (lf 6493884492663606050824) (lf 1007699) (lf 1007699)) (lf 16712130803)) (node (node (lf 10773348921001831055364) (lf 105563317338136) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 117111478853765) (lf 7527136373262611120182) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925315) (lf 8560081960708442816524) (lf 1925315) (lf 1925315)) (lf 17114800353)) (node (node (lf 8560118009301034107016) (lf 116560715481146) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082885) (lf 9372081013107238862932) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052579048063144) (lf 8707908128071660404772) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 1335431) (lf 1335431)) (node (lf 3288637453) (lf 138551887888456) (lf 3288637453) (lf 3288637453)) (node (lf 1695823) (lf 1004399483322499084) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 801734196187250730) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 16443023509) (lf 9298113859841822457880) (lf 16443023509) (lf 16443023509)) (node (lf 729111) (lf 1004403883784994864) (lf 729111) (lf 729111)) (lf 132507057856689)) (node (node (lf 10268876937) (lf 878307491728326696) (lf 10268876937) (lf 10268876937)) (node (lf 8389107771) (lf 8855364989270316662824) (lf 8389107771) (lf 8389107771)) (node (lf 6510321749) (lf 8560081958509419560968) (lf 6510321749) (lf 6510321749)) (lf 16712114409)) (node (node (lf 1384489) (lf 131951999451166) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 7600959380553625829434) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 747675607495917582) (lf 15906676933) (lf 15906676933)) (lf 1135043461647171776))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 3288719375) (lf 136353669906516) (lf 3288719375) (lf 3288719375)) (node (lf 44535523156041) (lf 1062965520066510862) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399366860) (lf 9003074050948594499626) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 86871016292486) (lf 13087522846) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076626847213796245654) (lf 1008893184392413214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023647) (lf 116010825252920) (lf 2023647) (lf 2023647)) (lf 9224480056519836713138)) (node (node (lf 1269901) (lf 900827140743299136) (lf 1269901) (lf 1269901)) (node (lf 8523309103) (lf 1144014369366392878) (lf 8523309103) (lf 8523309103)) (node (lf 778319) (lf 666609714691473420) (lf 778319) (lf 778319)) (lf 17114816747)) (node (node (lf 57727112224777) (lf 139649252048936) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 9372062984415078187066) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 6272640672762163413028) (lf 16040911015) (lf 16040911015)) (lf 3211535))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622121) (lf 6862900447727854010392) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595529) (lf 950373881590972452) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773485263) (lf 8707908134668730171440) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220755) (lf 13422362691) (lf 1220755) (lf 1220755)) (node (lf 11511308769138242289688) (lf 7379562407478526738462) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 15101272277) (lf 134154579509308) (lf 15101272277) (lf 15101272277)) (lf 136905641205973)) (node (node (lf 1843353) (lf 1117009268907638868) (lf 1843353) (lf 1843353)) (node (lf 581699) (lf 1144027563506122798) (lf 581699) (lf 581699)) (node (lf 942181) (lf 765688906493804556) (lf 942181) (lf 942181)) (lf 16980484317)) (node (node (lf 128104984289445) (lf 112162400469046) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 9372026963314640552008) (lf 1679437) (lf 1679437)) (node (lf 132506789404873) (lf 8707655926492527198244) (lf 132506789404873) (lf 132506789404873)) (lf 3227941))) (node (node (node (lf 79791760605869319544422404) (lf 3375473) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11289920815357227327522) (lf 9297978751853001097240) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1744981) (lf 792726999281303594) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1044949469739221052) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 1531963) (lf 927833887449923624) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 666607515668217864) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114783987)) (node (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 7527172402059630149686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8929278100447367282850) (lf 801717703512834060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 17114603713)) (node (node (lf 102266058326154) (lf 138550948364346) (lf 102266058326154) (lf 102266058326154)) (node (lf 130305886871693) (lf 9372063014101892137072) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052578913616040) (lf 6789194543922755797030) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309875))))) (node (node (node (node (node (lf 90117) (lf 3277113) (lf 90117) (lf 90117)) (node (lf 3288686629) (lf 116561118134336) (lf 3288686629) (lf 3288686629)) (node (lf 130306155323533) (lf 1004399483054063624) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846266603) (lf 1044926379994873894) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261111941) (lf 3195253) (lf 110512261111941) (lf 110512261111941)) (node (lf 12550824083) (lf 8264979098121896673304) (lf 12550824083) (lf 12550824083)) (node (lf 134704738771141) (lf 122606955495466) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312604388730732592) (lf 1071984262045827132) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1253401) (lf 1134990677303123992) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 8264961092519480180776) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810587) (lf 8560027915313891016712) (lf 1810587) (lf 1810587)) (lf 9372063017957968363702)) (node (node (lf 88859811120682653817520134) (lf 139648178307096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302198343) (lf 9371900852629469298742) (lf 5302198343) (lf 5302198343)) (node (lf 7047258149) (lf 936825693676208140) (lf 7047258149) (lf 7047258149)) (lf 16980517057))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 4093943821) (lf 131955086458956) (lf 4093943821) (lf 4093943821)) (node (lf 100948774286038799349235726) (lf 950367282910494732) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057873101) (lf 882798990016872490) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 134152767963284) (lf 9372080980121890029592) (lf 134152767963284) (lf 134152767963284)) (node (lf 974871) (lf 950373882396278832) (lf 974871) (lf 974871)) (lf 16175145137)) (node (node (lf 3959676955) (lf 900827140072210486) (lf 3959676955) (lf 3959676955)) (node (lf 8523358267) (lf 9150666016837537234984) (lf 8523358267) (lf 8523358267)) (node (lf 8389369933) (lf 936823494652952584) (lf 8389369933) (lf 8389369933)) (lf 9187586568371679461560)) (node (node (lf 31339370061863) (lf 100066832859176) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 8265069188806141919290) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1892455) (lf 1044913185855340558) (lf 1892455) (lf 1892455)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810471) (lf 138553498501216) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192783) (lf 116008409333780) (lf 62128917192783) (lf 62128917192783)) (node (lf 61030076637231) (lf 8560118009296671146032) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3422724115) (lf 1597486) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 6863008537417445982238) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002143725928598) (lf 116011630624828) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 66528306045013)) (node (node (lf 14832279693) (lf 1135014321366990912) (lf 14832279693) (lf 14832279693)) (node (lf 8523210783) (lf 1116994970222805038) (lf 8523210783) (lf 8523210783)) (node (lf 2089183) (lf 738667308729532428) (lf 2089183) (lf 2089183)) (lf 2072701)) (node (node (lf 97318121824421) (lf 13690830894) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443753096) (lf 9371846814931498893376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642343) (lf 6494019616045590200356) (lf 66528037642343) (lf 66528037642343)) (lf 3277077))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446953) (lf 9371657641756916432920) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 1099000915631702052) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788341966) (lf 1044936275599523896) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1220741) (lf 15033172035) (lf 1220741) (lf 1220741)) (node (lf 106115288719529) (lf 9150539910550412492830) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711950553) (lf 1062977069569114216) (lf 16711950553) (lf 16711950553)) (lf 16443547861)) (node (node (lf 352291) (lf 1135039060579942512) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 1135043453861691438) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 8781415867995595816972) (lf 1925349) (lf 1925349)) (lf 17114816751)) (node (node (lf 128105521225897) (lf 136351656640566) (lf 128105521225897) (lf 128105521225897)) (node (lf 59928820162573) (lf 9298167931624653324364) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388457) (lf 936838887815741476) (lf 132506789388457) (lf 132506789388457)) (lf 3260711)))) (node (node (node (node (lf 1106053) (lf 3506497) (lf 1106053) (lf 1106053)) (node (lf 4093992997) (lf 138551351017536) (lf 4093992997) (lf 4093992997)) (node (lf 130306960629901) (lf 1062965519663857672) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943819) (lf 792726996932493354) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812293645844612) (lf 3408249) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12416606357) (lf 7379562404179991855128) (lf 12416606357) (lf 12416606357)) (node (lf 9003002018649834406084) (lf 1044951123436044330) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194345) (lf 9002947964452679057476) (lf 16175194345) (lf 16175194345))) (node (node (lf 10330573011789929414664) (lf 878301993499017246) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816283967642) (lf 9371783751342576058408) (lf 102816283967642) (lf 102816283967642)) (node (lf 2056403) (lf 747672308961034248) (lf 2056403) (lf 2056403)) (lf 66528306077753)) (node (node (lf 127004935774343) (lf 102265185058846) (lf 127004935774343) (lf 127004935774343)) (node (lf 15503843527) (lf 9372062982216054931510) (lf 15503843527) (lf 15503843527)) (node (lf 7852564517) (lf 1098955282677465100) (lf 7852564517) (lf 7852564517)) (lf 16711950529))) (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376584917004) (lf 116562057658446) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 131405532717199) (lf 1062972117002059788) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091597) (lf 1071950177185005610) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1207006482449645572) (lf 3506559) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 3825655847) (lf 8855193846986918133790) (lf 3825655847) (lf 3825655847)) (node (lf 1777863) (lf 1062965522348212272) (lf 1777863) (lf 1777863)) (lf 7852679219)) (node (node (lf 1532059) (lf 878307492936286266) (lf 1532059) (lf 1532059)) (node (lf 4362461215) (lf 9372080988917983051816) (lf 4362461215) (lf 4362461215)) (node (lf 14832804045) (lf 6051171644292049518604) (lf 14832804045) (lf 14832804045)) (lf 8389615723)) (node (node (lf 57728185999399) (lf 112161460944936) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035269) (lf 9150539925943575281722) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 765693304540315668) (lf 7449927719) (lf 7449927719)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 3154436111) (lf 139654083887216) (lf 3154436111) (lf 3154436111)) (node (lf 62128917192777) (lf 950352990869733412) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 936845484885508144) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1220629) (lf 12483584058) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 9297978755151535980574) (lf 35737953443865) (lf 35737953443865)) (node (lf 5973385241) (lf 122609505796156) (lf 5973385241) (lf 5973385241)) (lf 13724936103172250566740)) (node (node (lf 10671546511) (lf 1144024269602144328) (lf 10671546511) (lf 10671546511)) (node (lf 4362543153) (lf 954868679756480558) (lf 4362543153) (lf 4362543153)) (node (lf 12986944728738600517712) (lf 9002749775282748817420) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675347516)) (node (node (lf 101716705222823) (lf 16107044910) (lf 101716705222823) (lf 101716705222823)) (node (lf 5167996939) (lf 9298077853035035983936) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642281) (lf 7674611236765148987428) (lf 66528037642281) (lf 66528037642281)) (lf 3424537))) (node (node (node (lf 11208417415) (lf 3309929) (lf 11208417415) (lf 11208417415)) (node (lf 131954281685160) (lf 927825091356901400) (lf 131954281685160) (lf 131954281685160)) (node (lf 1080987069898653896) (lf 1004403883113906214) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 8707800052675719594040) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3691192343) (lf 16643981379) (lf 3691192343) (lf 3691192343)) (node (lf 12953526441) (lf 9150666011339979096094) (lf 12953526441) (lf 12953526441)) (node (lf 761931) (lf 1099008065611399276) (lf 761931) (lf 761931)) (lf 8523817079)) (node (node (lf 1400995) (lf 10200924184) (lf 1400995) (lf 1400995)) (node (lf 97926681115943859833552900) (lf 9150422830154240180278) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 792710504258076684) (lf 1990887) (lf 1990887)) (lf 17114833121)) (node (node (lf 8560081976655523119240) (lf 109963645616186) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827885064449117683724) (lf 9372026969911710318676) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803241) (lf 1098968476816998436) (lf 136905372803241) (lf 136905372803241)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 7315365931) (lf 123158724870216) (lf 7315365931) (lf 7315365931)) (node (lf 8707854109071898132620) (lf 950352989259120652) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 8707655929791062081578) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 16443138197) (lf 9298059816646293913624) (lf 16443138197) (lf 16443138197)) (node (lf 9003002017000365523092) (lf 1098994318964588586) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507191877809)) (node (node (lf 10268893333) (lf 1134996726899245086) (lf 10268893333) (lf 10268893333)) (node (lf 1126002723126591642) (lf 8265042157312772997160) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056347) (lf 8707628889501600137224) (lf 2056347) (lf 2056347)) (lf 13872496543862660726840)) (node (node (lf 1035920284480454790) (lf 113260301500446) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729259987013) (lf 9150449853951027707962) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 6272631653468280750094) (lf 15638241477) (lf 15638241477)) (lf 1144052860462039232))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 139651802185806) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125265038) (lf 1004399483456716814) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152652) (lf 8707800044979138199594) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1171471) (lf 10201096216) (lf 1171471) (lf 1171471)) (node (lf 828762948696850582) (lf 837756396002197534) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 2023635) (lf 1098994319367241776) (lf 2023635) (lf 2023635)) (lf 16846348531)) (node (node (lf 12550627475) (lf 1008913531397734458) (lf 12550627475) (lf 12550627475)) (node (lf 3959873567) (lf 1008906378532012078) (lf 3959873567) (lf 3959873567)) (node (lf 1810637) (lf 8707502790911056789516) (lf 1810637) (lf 1810637)) (lf 16980599019)) (node (node (lf 57727649128485) (lf 131952670539816) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668971721) (lf 9150666026733141884986) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257831) (lf 936830091722719252) (lf 15638257831) (lf 15638257831)) (lf 3195149))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 1450033) (lf 6198817661073102192664) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 116009483075620) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735783) (lf 1098975073886765104) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1243039678052057092) (lf 12886237248) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 11511056563710617518104) (lf 8855274911780210950174) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8120901705) (lf 129757338239036) (lf 8120901705) (lf 8120901705)) (lf 16443662549)) (node (node (lf 1843359) (lf 1135019269370642508) (lf 1843359) (lf 1843359)) (node (lf 1581241) (lf 1144024264971190318) (lf 1581241) (lf 1581241)) (node (lf 1843409) (lf 6494019602851450667020) (lf 1843409) (lf 1843409)) (lf 16980599029)) (node (node (lf 128104447402121) (lf 102266795671606) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772278987) (lf 9371900858127027437632) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820840) (lf 6789194542823244169252) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408159))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 40134926082057) (lf 40134926082057)) (node (lf 131954281685160) (lf 7379517368183718068248) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728707) (lf 1098994318696153126) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 936856480001851452) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671562903) (lf 16913031292) (lf 10671562903) (lf 10671562903)) (node (lf 16711622825) (lf 9372080983420424912926) (lf 16711622825) (lf 16711622825)) (node (lf 1007691) (lf 630578718649188360) (lf 1007691) (lf 1007691)) (lf 17114800375)) (node (node (lf 11342749829) (lf 109961363914776) (lf 11342749829) (lf 11342749829)) (node (lf 125908377247941) (lf 7822284278442500816950) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925283) (lf 8707655913298387664908) (lf 1925283) (lf 1925283)) (lf 17114800321)) (node (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 9298240000213807661152) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 8781713118765142343716) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162419)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 7315267621) (lf 139651399532616) (lf 7315267621) (lf 7315267621)) (node (lf 61028331806735) (lf 950357387305697292) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584194637) (lf 8707664936990316838954) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 101167016476820) (lf 9371900836136794882072) (lf 101167016476820) (lf 101167016476820)) (node (lf 680007) (lf 116010288382000) (lf 680007) (lf 680007)) (lf 16175177937)) (node (node (lf 12416393353) (lf 107214597963822) (lf 12416393353) (lf 12416393353)) (node (lf 8389140541) (lf 9371873823335123632168) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 8707655911099364409352) (lf 6510321741) (lf 6510321741)) (lf 16712114393)) (node (node (lf 26940786663461) (lf 136350046027806) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 8265042167208377647162) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 765690006005432334) (lf 15906676901) (lf 15906676901)) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3359063) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 138552693194836) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 1062972117136277518) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 801737494722134064) (lf 1957999) (lf 1957999))) (node (node (lf 113259295359110) (lf 11275624488) (lf 113259295359110) (lf 113259295359110)) (node (lf 1107986675685179542) (lf 1080950779504082974) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1826967) (lf 122607895019576) (lf 1826967) (lf 1826967)) (lf 2007157)) (node (node (lf 10403094669) (lf 918841539252813888) (lf 10403094669) (lf 10403094669)) (node (lf 8523309087) (lf 864793387331960878) (lf 8523309087) (lf 8523309087)) (node (lf 1040479) (lf 8707529812508821061644) (lf 1040479) (lf 1040479)) (lf 17114816699)) (node (node (lf 31339370061833) (lf 12214255662) (lf 31339370061833) (lf 31339370061833)) (node (lf 7969930299079227113608) (lf 7600959383852160712768) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 6494001601647080685604) (lf 16577781927) (lf 16577781927)) (lf 3244303))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 62126769446959) (lf 7379409281792660979736) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 1004417077119418404) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 9003074054247129382960) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295408787) (lf 13423370312) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 9371810767442782191646) (lf 12953526455) (lf 12953526455)) (node (lf 14564368585) (lf 1062965523690389572) (lf 14564368585) (lf 14564368585)) (lf 16712114405)) (node (node (lf 1843393) (lf 1135023667417153620) (lf 1843393) (lf 1843393)) (node (lf 614467) (lf 1080980466318344238) (lf 614467) (lf 614467)) (node (lf 942183) (lf 7231889365801174908940) (lf 942183) (lf 942183)) (lf 1139548161054703836)) (node (node (lf 101716168319113) (lf 113261912113206) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162635) (lf 9372062992111659581512) (lf 59928820162635) (lf 59928820162635)) (node (lf 132506789404841) (lf 9002803831672416895012) (lf 132506789404841) (lf 132506789404841)) (lf 3260709))) (node (node (node (lf 92919001325703) (lf 3457393) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289920813158002606098) (lf 9371765728147973521432) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135043605) (lf 1004399485335765034) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 1062963868517138492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 878288798956634136) (lf 12282159251) (lf 12282159251)) (node (lf 4094124083) (lf 954855485616799784) (lf 4094124083) (lf 4094124083)) (node (lf 1827037) (lf 6125057697579801018376) (lf 1827037) (lf 1827037)) (lf 16577880247)) (node (node (lf 56628540203047) (lf 123155503644696) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 9298059833138968330294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 8707664920497642422284) (lf 1876069) (lf 1876069)) (lf 16980582641)) (node (node (lf 128655344099490) (lf 139650460008506) (lf 128655344099490) (lf 128655344099490)) (node (lf 121510062301381) (lf 9372081028500401651824) (lf 121510062301381) (lf 121510062301381)) (node (lf 1925227) (lf 792724797909237798) (lf 1925227) (lf 1925227)) (lf 3326259))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 155655) (lf 155655)) (node (lf 4094042155) (lf 123158187999296) (lf 4094042155) (lf 4094042155)) (node (lf 130306960629957) (lf 116007604027400) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 1062940778772791334) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261243017) (lf 3277173) (lf 110512261243017) (lf 110512261243017)) (node (lf 16308986035) (lf 9150422813661565763608) (lf 16308986035) (lf 16308986035)) (node (lf 134705007206597) (lf 950367284923760682) (lf 134705007206597) (lf 134705007206597)) (node (lf 16175194349) (lf 1071986461069115452) (lf 16175194349) (lf 16175194349))) (node (node (lf 13745439023113) (lf 1135014318682636312) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840811) (lf 9150404808059149271080) (lf 3959840811) (lf 3959840811)) (node (lf 2056415) (lf 8707601867903835865096) (lf 2056415) (lf 2056415)) (lf 2039929)) (node (node (lf 88859811120685952352403462) (lf 92369580261406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893181639) (lf 9371954895824997842998) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 1044912086343712780) (lf 7315693637) (lf 7315693637)) (lf 16980385985))) (node (node (node (lf 7158066364012550996100) (lf 3440973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315365925) (lf 136353133035596) (lf 7315365925) (lf 7315365925)) (node (lf 100949364644900102929465358) (lf 950373879980359692) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639757) (lf 936842186350624810) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 1499191) (lf 756691601904173086) (lf 1499191) (lf 1499191)) (node (lf 103367511432038938879508502) (lf 1004417077924724784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132506789224625)) (node (node (lf 1302683) (lf 918841538581725238) (lf 1302683) (lf 1302683)) (node (lf 4362526767) (lf 9372026945722454507560) (lf 4362526767) (lf 4362526767)) (node (lf 15101305045) (lf 1044909887320457224) (lf 15101305045) (lf 15101305045)) (lf 2056315)) (node (node (lf 26940786663433) (lf 102265856147496) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527527676485861384) (lf 8855364999165921312826) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1062927584633257998) (lf 7449944167) (lf 7449944167)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3391835) (lf 10000375941) (lf 10000375941)) (node (lf 3154468879) (lf 139653010145376) (lf 3154468879) (lf 3154468879)) (node (lf 53331750395977) (lf 122605479100436) (lf 53331750395977) (lf 53331750395977)) (node (lf 61029808201775) (lf 8707691961886615994416) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12013707411) (lf 12215148598) (lf 12013707411) (lf 12013707411)) (node (lf 31339772715033) (lf 7084369466302363254814) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288981) (lf 122608700391484) (lf 6510288981) (lf 6510288981)) (lf 13724936103172250681444)) (node (node (lf 120956615032972) (lf 1144021520621748288) (lf 120956615032972) (lf 120956615032972)) (node (lf 1581121) (lf 1144016568389681198) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 7674584201973245181964) (lf 1826975) (lf 1826975)) (lf 68727732084845)) (node (node (lf 101716168335525) (lf 13825065006) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 7822338327135587500096) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 6789167521225479897124) (lf 66528037642341) (lf 66528037642341)) (lf 3293461))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 11216124835161333678120) (lf 7822176175558769311768) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1080978823360118984) (lf 950352991003951142) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1144045712696983758) (lf 1062950674377441336) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 14295408773) (lf 15033983072) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184567) (lf 8855446048566051340318) (lf 136902151184567) (lf 136902151184567)) (node (lf 16711885001) (lf 1062977070374420584) (lf 16711885001) (lf 16711885001)) (lf 9298276040563618513108)) (node (node (lf 417827) (lf 1135043458626453624) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 1144052852273938478) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 9002776796880513089548) (lf 1990885) (lf 1990885)) (lf 1148555360443678942)) (node (node (lf 128104984289417) (lf 138550679928886) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 8855392031758801862734) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 1044925280483246116) (lf 136904835899561) (lf 136904835899561)) (lf 3309863)))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 1138821) (lf 1138821)) (node (lf 2885984269) (lf 139650862661696) (lf 2885984269) (lf 2885984269)) (node (lf 8707854109071898132676) (lf 950349690724188172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 7231916403891613597738) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812294652502150) (lf 3424633) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16443187379) (lf 7822284261949826400280) (lf 16443187379) (lf 16443187379)) (node (lf 8117540287063797563540) (lf 1062965521945559082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507192074449)) (node (node (lf 10330573028832560988180) (lf 878304192522305566) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 137451504287914) (lf 7527172394363048755240) (lf 137451504287914) (lf 137451504287914)) (node (lf 1728667) (lf 8560036922513145774088) (lf 1728667) (lf 1728667)) (lf 13872496543863466164312)) (node (node (lf 127005875298439) (lf 105563719991326) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165191) (lf 9372080996614564446262) (lf 13893165191) (lf 13893165191)) (node (lf 6778560549) (lf 8707745985290935238668) (lf 6778560549) (lf 6778560549)) (lf 16175079617))) (node (node (node (lf 2483101701) (lf 3457359) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 123159127523406) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 1098994316951322636) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 1098971775351881770) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472331) (lf 1335363) (lf 13758472331) (lf 13758472331)) (node (lf 7986421815) (lf 9150341752166807830558) (lf 7986421815) (lf 7986421815)) (node (lf 2023641) (lf 1062972119417978928) (lf 2023641) (lf 2023641)) (lf 16577896691)) (node (node (lf 10671579283) (lf 900827140340645946) (lf 10671579283) (lf 10671579283)) (node (lf 8523358255) (lf 837769590141796398) (lf 8523358255) (lf 8523358255)) (node (lf 16980353237) (lf 6272532573176966791180) (lf 16980353237) (lf 16980353237)) (lf 8389615675)) (node (node (lf 57727112241161) (lf 113260972589096) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 8855446063959214129210) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 8707628896098669903892) (lf 16040927463) (lf 16040927463)) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 138555109113976) (lf 7449468967) (lf 7449468967)) (node (lf 12396716465226540220488) (lf 1004396186398179364) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 110620845065368920025317422) (lf 1044931877553012784) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1243006692703223812) (lf 12482797626) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023593) (lf 9371765731446508404766) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510288969) (lf 127557509644348) (lf 6510288969) (lf 6510288969)) (lf 139104933028083)) (node (node (lf 999886538786652302) (lf 954875284275494988) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738222010417) (lf 1135012667535654958) (lf 35738222010417) (lf 35738222010417)) (node (lf 1585320401457348696) (lf 6272640659568023879692) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675216444)) (node (node (lf 97318121824393) (lf 16643981358) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893214411) (lf 9371864829330008408128) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 8560054952304818077732) (lf 62129453998121) (lf 62129453998121)) (lf 3490073))) (node (node (node (lf 13356032135) (lf 3342697) (lf 13356032135) (lf 13356032135)) (node (lf 16107577512) (lf 954846689523777560) (lf 16107577512) (lf 16107577512)) (node (lf 696403) (lf 116009617293350) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 8707908139066776682552) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080563219) (lf 16644595832) (lf 2080563219) (lf 2080563219)) (node (lf 12953526425) (lf 9298239963929923944478) (lf 12953526425) (lf 12953526425)) (node (lf 1007709) (lf 1099008066416705644) (lf 1007709) (lf 1007709)) (lf 8121147495)) (node (node (lf 1466531) (lf 100065759117336) (lf 1466531) (lf 1466531)) (node (lf 117111747322053) (lf 9371783759039157452854) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 7231916387398939181068) (lf 1892547) (lf 1892547)) (lf 17114833089)) (node (node (lf 8560118005452542083208) (lf 112162668904506) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114947084) (lf 9298276022413756923988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789159081) (lf 8707745998485074772004) (lf 132506789159081) (lf 132506789159081)) (lf 3178801)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 7315218445) (lf 131954818023496) (lf 7315218445) (lf 7315218445)) (node (lf 8707854107422429315212) (lf 1004396184787566604) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 8781442906086034505770) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 12416491669) (lf 8265096191712208519192) (lf 12416491669) (lf 12416491669)) (node (lf 729159) (lf 950357389721616432) (lf 729159) (lf 729159)) (lf 16175177961)) (node (node (lf 10268893321) (lf 1135014319085289502) (lf 10268893321) (lf 10268893321)) (node (lf 4362575931) (lf 9150485872852442087464) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956932425629850) (lf 6789194527430081380360) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496542763149099064)) (node (node (lf 8486322021408760414342) (lf 116558836432926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 9298023806540972556346) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 738668408241160206) (lf 15638241445) (lf 15638241445)) (lf 1144052859925168320))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 26941189316623) (lf 123159530176596) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781650092016033906830) (lf 116008006680590) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399416012) (lf 8707908131370195288106) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 43433863667727) (lf 13087473688) (lf 43433863667727) (lf 43433863667727)) (node (lf 1107986675685277862) (lf 864777994169073694) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1728663) (lf 116010422599730) (lf 1728663) (lf 1728663)) (lf 16577880243)) (node (node (lf 12550627467) (lf 1080971125435793466) (lf 12550627467) (lf 12550627467)) (node (lf 8523309111) (lf 1116992771199516718) (lf 8523309111) (lf 8523309111)) (node (lf 2072797) (lf 6272559594774731063308) (lf 2072797) (lf 2072797)) (lf 16980598971)) (node (node (lf 31338833158153) (lf 136350717116456) (lf 31338833158153) (lf 31338833158153)) (node (lf 119311039013001) (lf 9298239979323086733370) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577847527) (lf 1062930883168141332) (lf 16577847527) (lf 16577847527)) (lf 3244301))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (node (lf 4362477615) (lf 711652307095502872) (lf 4362477615) (lf 4362477615)) (node (lf 132505178595533) (lf 122606552842276) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058063) (lf 8707746005082144538672) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678253408260) (lf 12885450816) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 11511308769138242404392) (lf 9150422816960100646942) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 5973286937) (lf 130856044576828) (lf 5973286937) (lf 5973286937)) (lf 139104933028069)) (node (node (lf 12953313433) (lf 1144026468625399884) (lf 12953313433) (lf 12953313433)) (node (lf 1581233) (lf 954876376337989678) (lf 1581233) (lf 1581233)) (node (lf 843877) (lf 6567806579146423091212) (lf 843877) (lf 843877)) (lf 16980599021)) (node (node (lf 101716705222821) (lf 105565330604086) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893197963) (lf 9298239982621621616704) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 792723698397610020) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178789))) (node (node (node (lf 9740061028098481635332) (lf 3285391) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 7822239225953552613400) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 792726998475997226) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 1044942872669356092) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 17046986878) (lf 10268893319) (lf 10268893319)) (node (lf 16711622809) (lf 837761893560336424) (lf 16711622809) (lf 16711622809)) (node (lf 614427) (lf 8707493781512778776584) (lf 614427) (lf 614427)) (lf 16712130791)) (node (node (lf 15369314469) (lf 112160387203096) (lf 15369314469) (lf 15369314469)) (node (lf 117111747289221) (lf 9298023804341949300790) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990851) (lf 8781442889593360089100) (lf 1990851) (lf 1990851)) (lf 17114734817)) (node (node (lf 3959808043) (lf 131953878499386) (lf 3959808043) (lf 3959808043)) (node (lf 130305886871749) (lf 9298276029010826690656) (lf 130305886871749) (lf 130305886871749)) (node (lf 9150634525732254580904) (lf 765703200144965670) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3195187)))) (node (node (node (node (lf 1204363) (lf 3408201) (lf 1204363) (lf 1204363)) (node (lf 4094042125) (lf 113263388508236) (lf 4094042125) (lf 4094042125)) (node (lf 61028197556239) (lf 950360685840629772) (lf 61028197556239) (lf 61028197556239)) (node (lf 8389501005) (lf 828755793951522858) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 134152768077988) (lf 9150593950447406153752) (lf 134152768077988) (lf 134152768077988)) (node (lf 974931) (lf 122607358148656) (lf 974931) (lf 974931)) (lf 16175177905)) (node (node (lf 14563877001) (lf 116561319460910) (lf 14563877001) (lf 14563877001)) (node (lf 4362559543) (lf 9150539916047970631720) (lf 4362559543) (lf 4362559543)) (node (lf 8389402717) (lf 828737102253850632) (lf 8389402717) (lf 8389402717)) (lf 16712114361)) (node (node (lf 31338833174565) (lf 138549069316126) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 8855337977568157040698) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 8707628892800135020558) (lf 16443547845) (lf 16443547845)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 139652204838996) (lf 61026184060943) (lf 61026184060943)) (node (lf 62127843434573) (lf 1004392886789505044) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 8707664940288851722288) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113260302033034) (lf 13087604776) (lf 113260302033034) (lf 113260302033034)) (node (lf 1107986125593821334) (lf 1116979577059917854) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 950373882933149752) (lf 2023623) (lf 2023623)) (lf 66528306159701)) (node (node (lf 1220749) (lf 954870336271843392) (lf 1220749) (lf 1220749)) (node (lf 3691372575) (lf 900822184887795758) (lf 3691372575) (lf 3691372575)) (node (lf 778271) (lf 6272631652368769122316) (lf 778271) (lf 778271)) (lf 16846315707)) (node (node (lf 57728186064937) (lf 12482723886) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560226109437932765320) (lf 8265042170506912530496) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 6789149506826970382372) (lf 15503777959) (lf 15503777959)) (lf 3293455))) (node (node (node (lf 9597689991) (lf 3228003) (lf 9597689991) (lf 9597689991)) (node (lf 4362477609) (lf 8855148807692109463576) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556937) (lf 1044957720103157796) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788374758) (lf 936846584397135922) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1253525) (lf 13690830915) (lf 1253525) (lf 1253525)) (node (lf 12416639145) (lf 9371846796239801221150) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 1099000917779185732) (lf 16711885013) (lf 16711885013)) (lf 16712114389)) (node (node (lf 123158188507288) (lf 1144030864524427348) (lf 123158188507288) (lf 123158188507288)) (node (lf 1614019) (lf 1144030862041055278) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 7674611223571009454092) (lf 942187) (lf 942187)) (lf 2089087)) (node (node (lf 128105521160357) (lf 116560447045686) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551710789) (lf 9372081006510169096264) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835915945) (lf 828752495416639524) (lf 136904835915945) (lf 136904835915945)) (lf 3326245))) (node (node (node (lf 110511187370119) (lf 3482023) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550856883) (lf 7084387477402337886232) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726248130400632900) (lf 950357389318963242) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 1071971067906097212) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546503) (lf 900827138058944536) (lf 10671546503) (lf 10671546503)) (node (lf 4094124075) (lf 1080956277062221864) (lf 4094124075) (lf 4094124075)) (node (lf 1810643) (lf 6272631650169745866760) (lf 1810643) (lf 1810643)) (lf 17114783975)) (node (node (lf 88858040197222780681601030) (lf 131951596797976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 9298077847537477845046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315726437) (lf 828739301277106188) (lf 7315726437) (lf 7315726437)) (lf 16980582625)) (node (node (lf 128654337392778) (lf 109964048269376) (lf 128654337392778) (lf 128654337392778)) (node (lf 130306155323589) (lf 1004392885984198664) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 8560081975002093977638) (lf 7449976939) (lf 7449976939)) (lf 3359031))))) (node (node (node (node (node (lf 155659) (lf 3350935) (lf 155659) (lf 155659)) (node (lf 3288686605) (lf 131954281152576) (lf 3288686605) (lf 3288686605)) (node (lf 121509793800333) (lf 1004410478170505224) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 6567833617236861780010) (lf 15906726059) (lf 15906726059))) (node (node (lf 756688309476966532) (lf 3309941) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8929061901273685835922) (lf 9297996766251510611992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007206549) (lf 950373881993625642) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107217) (lf 1099008059235991612) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 31337759285257) (lf 107212987285534) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 8264979106917989695528) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826971) (lf 6494001586253917896712) (lf 1826971) (lf 1826971)) (lf 66528440393833)) (node (node (lf 100616656707719) (lf 10603577374) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503794375) (lf 9298239977124063477814) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1062926485121630220) (lf 7315693605) (lf 7315693605)) (lf 16712081633))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 7315169293) (lf 138552156323916) (lf 7315169293) (lf 7315169293)) (node (lf 131405666967695) (lf 1044951121422778380) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 1044928579018129450) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3825655859) (lf 6715371534432717832222) (lf 3825655859) (lf 3825655859)) (node (lf 1777875) (lf 1044951123838697520) (lf 1777875) (lf 1777875)) (lf 16174948529)) (node (node (lf 1269907) (lf 954870335600754742) (lf 1269907) (lf 1269907)) (node (lf 4362526751) (lf 9298275998224501112872) (lf 4362526751) (lf 4362526751)) (node (lf 15101305037) (lf 1062924286098374664) (lf 15101305037) (lf 15101305037)) (lf 8523849851)) (node (node (lf 57727649128487) (lf 105564391079976) (lf 57727649128487) (lf 57727649128487)) (node (lf 110514274869385) (lf 9150512904345811009594) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 1071934784022216718) (lf 7047274567) (lf 7047274567)) (lf 3547567))) (node (node (node (lf 11074117765) (lf 3440987) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 136355548954736) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 1062965520469164052) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438094895) (lf 9002839867066505691184) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013756563) (lf 12214362166) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 8264961087021922041886) (lf 66524279136297) (lf 66524279136297)) (node (lf 5973385289) (lf 114354779979836) (lf 5973385289) (lf 5973385289)) (lf 13724918087124272316500)) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 900825483422728238) (lf 4362575929) (lf 4362575929)) (node (lf 1843297) (lf 8560027917512914272268) (lf 1843297) (lf 1843297)) (lf 68727329366077)) (node (node (lf 92919941079177) (lf 14227767342) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 8265060184905422045248) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738633) (lf 765702100633337892) (lf 66527500738633) (lf 66527500738633)) (lf 3326229))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607913) (lf 8264898033328603856920) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080987069898670284) (lf 950356289538883622) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 7674728341350577111096) (lf 1974385) (lf 1974385))) (node (node (lf 1745045) (lf 16107044931) (lf 1745045) (lf 1745045)) (node (lf 101717107875993) (lf 9298167906335885885470) (lf 101717107875993) (lf 101717107875993)) (node (lf 14564270233) (lf 1099005866588143720) (lf 14564270233) (lf 14564270233)) (lf 2023543)) (node (node (lf 1351843) (lf 1144052856904466556) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 7084387493895012302902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 6567833600744187363340) (lf 1876163) (lf 1876163)) (lf 17114833145)) (node (node (lf 6789194545579406164104) (lf 139650191573046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100344827939109294114947140) (lf 9371900865823608832078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108474212521) (lf 1062939679261163556) (lf 128108474212521) (lf 128108474212521)) (lf 3326247)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 7315218469) (lf 112163608428616) (lf 7315218469) (lf 7315218469)) (node (lf 8117504253868195217548) (lf 1004392886252634124) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846250155) (lf 7674638261661448142890) (lf 16846250155) (lf 16846250155))) (node (node (lf 900812294652502148) (lf 3449251) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12013838485) (lf 9298023787849274884120) (lf 12013838485) (lf 12013838485)) (node (lf 9003002018649834406036) (lf 1071972721200316458) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16175194321)) (node (node (lf 10330573028832560988168) (lf 878307491057238046) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 137451504287898) (lf 7600959370658021179432) (lf 137451504287898) (lf 137451504287898)) (node (lf 2056395) (lf 6494019600652427411464) (lf 2056395) (lf 2056395)) (lf 13872496543863466164280)) (node (node (lf 819747502366670982) (lf 109961766567966) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 15503777927) (lf 7379562422871689527354) (lf 15503777927) (lf 15503777927)) (node (lf 15906709733) (lf 8707800028486463782924) (lf 15906709733) (lf 15906709733)) (lf 1144052860462170336))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349391) (lf 131955220676686) (lf 26941189349391) (lf 26941189349391)) (node (lf 8191291231262545068174) (lf 950352989393338382) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167116) (lf 7674728333653995716650) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13758472325) (lf 10200834072) (lf 13758472325) (lf 13758472325)) (node (lf 93696104703966975552176150) (lf 9371702681051725103134) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777815) (lf 1071972721602969648) (lf 1777815) (lf 1777815)) (lf 16846332147)) (node (node (lf 10671579275) (lf 918841538850160698) (lf 10671579275) (lf 10671579275)) (node (lf 8523358239) (lf 864791188308672558) (lf 8523358239) (lf 8523358239)) (node (lf 1810645) (lf 6493893502061884063756) (lf 1810645) (lf 1810645)) (lf 17114833147)) (node (node (lf 31339370061861) (lf 116559507521576) (lf 31339370061861) (lf 31339370061861)) (node (lf 119310502109321) (lf 9150593969139103825978) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577798375) (lf 792714902304587796) (lf 16577798375) (lf 16577798375)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 139654620758136) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396716473473078755400) (lf 950356289404665892) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 1062946276330930224) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1243039678253408274) (lf 13087752250) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 66524816023577) (lf 7084387480700872769566) (lf 66524816023577) (lf 66524816023577)) (node (lf 8120967257) (lf 127558314950716) (lf 8120967257) (lf 8120967257)) (lf 16712114419)) (node (node (lf 1302681) (lf 1080976073842098252) (lf 1302681) (lf 1302681)) (node (lf 1441187618913452080) (lf 1144019866924613678) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401457348688) (lf 6494001588452941152268) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050138345532)) (node (node (lf 128104984289447) (lf 16912449582) (lf 128104984289447) (lf 128104984289447)) (node (lf 15772262603) (lf 8265069192104676802624) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 8707628904894762926116) (lf 66527500509225) (lf 66527500509225)) (lf 3522841))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16107700401) (lf 1134990677302951960) (lf 16107700401) (lf 16107700401)) (node (lf 680003) (lf 1044957720237375526) (lf 680003) (lf 680003)) (node (lf 62129856913489) (lf 9003056044246666379320) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691241495) (lf 16912769148) (lf 3691241495) (lf 3691241495)) (node (lf 16711688377) (lf 9372026940224896368670) (lf 16711688377) (lf 16711688377)) (node (lf 680011) (lf 6272523563778688778248) (lf 680011) (lf 680011)) (lf 8121147447)) (node (node (lf 1351717) (lf 102264782405656) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 7379562420672666271798) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 7674638245168773726220) (lf 1990891) (lf 1990891)) (lf 17114800369)) (node (node (lf 8560118009301034123400) (lf 113262180548666) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 100344827939109294114897932) (lf 9372062998708729348180) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835670185) (lf 8707800041680603316260) (lf 136904835670185) (lf 136904835670185)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 1204359) (lf 1204359)) (node (lf 4094042149) (lf 136352864600136) (lf 4094042149) (lf 4094042149)) (node (lf 8707854109071898083468) (lf 950356287794053132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 9002803834970951778346) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 16443187365) (lf 9150539907251877609496) (lf 16443187365) (lf 16443187365)) (node (lf 974937) (lf 950360688256548912) (lf 974937) (lf 974937)) (lf 132507057856721)) (node (node (lf 101715094462601) (lf 1144021518340046878) (lf 101715094462601) (lf 101715094462601)) (node (lf 68723839311931) (lf 9150503887250951602216) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 792708305234821128) (lf 1810525) (lf 1810525)) (lf 16712130805)) (node (node (lf 1035927981061849222) (lf 123155906297886) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259986953) (lf 9371810782835944980538) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 8707601871202370748430) (lf 16443613413) (lf 16443613413)) (lf 1144050660901912768))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060967) (lf 131955623329876) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 122605076447246) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598604) (lf 8781713122063677227050) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9961593105863866925062) (lf 10603749406) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1107986675685277846) (lf 900806791724908574) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827015) (lf 1062965522482430002) (lf 1827015) (lf 1827015)) (lf 16846315699)) (node (node (lf 1269909) (lf 1116999922454822970) (lf 1269909) (lf 1269909)) (node (lf 3959808031) (lf 1135007169977434158) (lf 3959808031) (lf 3959808031)) (node (lf 794719) (lf 6493920523659648335884) (lf 794719) (lf 794719)) (lf 17114816755)) (node (node (lf 57728185999397) (lf 138549740404776) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 9372026955618059157562) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 8560226080294565445652) (lf 16040911047) (lf 16040911047)) (lf 3162383))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 7583703087) (lf 6715326495137909162008) (lf 7583703087) (lf 7583703087)) (node (lf 123709085573321) (lf 1004410480049553444) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735759) (lf 8707800048277673082928) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10268876947) (lf 13087801408) (lf 10268876947) (lf 10268876947)) (node (lf 11511308765289750265880) (lf 9371783745845017919518) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901657) (lf 130856849883196) (lf 8120901657) (lf 8120901657)) (lf 16980582645)) (node (node (lf 1581209) (lf 1080980471888609364) (lf 1581209) (lf 1581209)) (node (lf 565315) (lf 1117005965339246638) (lf 565315) (lf 565315)) (node (lf 876645) (lf 6789167508031340363788) (lf 876645) (lf 876645)) (lf 16980549869)) (node (node (lf 97318121808009) (lf 109963377180726) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634004080183119200394) (lf 9372081002112122585152) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751456828358694338600) (lf 8560081973902582349860) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195173))) (node (node (node (lf 9740205152082650513412) (lf 3342703) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11289668611578869858322) (lf 8264961083723387158552) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728659) (lf 950356289807319082) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 1062957271447273532) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282175639) (lf 17046683715) (lf 12282175639) (lf 12282175639)) (node (lf 9150449853405433495704) (lf 864783491727212584) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1007643) (lf 639585917903945736) (lf 1007643) (lf 1007643)) (lf 16712130743)) (node (node (lf 1026913085091496068) (lf 113259898847256) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8412670172896167502018) (lf 9371810780636921724982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1597603) (lf 9002803818478277361676) (lf 1597603) (lf 1597603)) (lf 17114734785)) (node (node (lf 90068884532267569981440010) (lf 136351925076026) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 9372081019704308629600) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150666052579047833768) (lf 8707628905994274553894) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3277107)))) (node (node (node (node (lf 1335435) (lf 3424585) (lf 1335435) (lf 1335435)) (node (lf 7315365937) (lf 116561923440716) (lf 7315365937) (lf 7315365937)) (node (lf 61028197523471) (lf 116007872462860) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824881924623630630988) (lf 7674674290458467172394) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 134152768077972) (lf 9298275989428408090648) (lf 134152768077972) (lf 134152768077972)) (node (lf 974919) (lf 950367285326413872) (lf 974919) (lf 974919)) (lf 132507057660081)) (node (node (lf 119309428007049) (lf 123158389325870) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362559535) (lf 9371900844932887904296) (lf 4362559535) (lf 4362559535)) (node (lf 6241820749) (lf 8560117987306438590472) (lf 6241820749) (lf 6241820749)) (lf 16712016057)) (node (node (lf 22542605918217) (lf 139648580960286) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 8265060181606887161914) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 792711603769704462) (lf 16443547813) (lf 16443547813)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 131956428636256) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 950352989795991572) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574767) (lf 828759092486406192) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113260302033030) (lf 1335342) (lf 113260302033030) (lf 113260302033030)) (node (lf 1515577) (lf 1134993975837835294) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 1044957721445335096) (lf 1630359) (lf 1630359)) (lf 68727329415253)) (node (node (lf 1810581) (lf 1008913531800387648) (lf 1810581) (lf 1810581)) (node (lf 8523276335) (lf 1008908577555300398) (lf 8523276335) (lf 8523276335)) (node (lf 1843423) (lf 6493992581253686394892) (lf 1843423) (lf 1843423)) (lf 16846250171)) (node (node (lf 57727649128457) (lf 12885426222) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262138234951729288) (lf 9150485886046581620800) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 747687702123823140) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3309923) (lf 10134560903) (lf 10134560903)) (node (lf 7583703081) (lf 9150296712871999160344) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579145) (lf 1062965521542905892) (lf 132505178579145) (lf 132505178579145)) (node (lf 1080995317913796814) (lf 1062947375842558002) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 14295441557) (lf 13691805772) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 9150503881753393463326) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 1062965524495695952) (lf 14564368537) (lf 14564368537)) (lf 16980549861)) (node (node (lf 303139) (lf 1144030866671910996) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 1135039055815114798) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8560054939110678544396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529118)) (node (node (lf 128104447385737) (lf 123157516910646) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 9298113888429124780108) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108608430249) (lf 8560118002699601379364) (lf 128108608430249) (lf 128108608430249)) (lf 3162407))) (node (node (node (lf 110512261111943) (lf 3506545) (lf 110512261111943) (lf 110512261111943)) (node (lf 12282388627) (lf 7379535382582227583000) (lf 12282388627) (lf 12282388627)) (node (lf 102762089264516544363790356) (lf 950360687853895722) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 1098992666072973372) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12282224791) (lf 918841536568459288) (lf 12282224791) (lf 12282224791)) (node (lf 4094124059) (lf 1134999473395974184) (lf 4094124059) (lf 4094124059)) (node (lf 1810635) (lf 6493992579054663139336) (lf 1810635) (lf 1810635)) (lf 17114783927)) (node (node (lf 88859811120685952419553314) (lf 136349643374616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172895966150788) (lf 8265096208204882935862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 8707691942095406694412) (lf 7852597349) (lf 7852597349)) (lf 16980582593)) (node (node (lf 1053944578863022218) (lf 112163071557696) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724033677) (lf 950352988990685192) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960491) (lf 8707655927592038826022) (lf 7449960491) (lf 7449960491)) (lf 3178809))))))
set_option maxRecDepth 524288 in
private def p25843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7f2218c541086110b62a0842c8867150421944358a8210d23b2c5430ec90a1e0b682868df31be47a3420182d60802782c1691e091f460b587d09d37151474d45e989ca17a4391414d8a8a0532247c4dd0a5e11c4073848e9f3f052427a8422891f1b7424747cf89a23a3c3e788569ed714bc23880e71ed53e762a0838509853e6e038836307753e6607f82b69e6311ec6594829913e2154414482b9056227a429c5950be5207640e83a08f9714dc7988853109e215444788910f963d4e26b82d100e6173c7a9454d8a6e15327cbc2c70dde1c427cac2b50e99149e293845308193e4e0658f3e9f231ccc3988578903f223c40f41099ea204227c6c6271f193e3e26a810e9ea73d4c0874f8d8c4215e27c5cf1f0e253e261638f878dde1c4a79cc4df1e7111fe236847e9ea7128c3894f4982ce0a723d0c29d1ea60a7a004c00910921e8279cc6e11e7118e60b586389daf03a40864839870a3d22415c85510711266452882a822305ac76b410982221264084448b88e2122a78ac4711e293e1642b880d069d21ee43e887a913309f444c4f3988e214b479c4e9d9bfa070474e4f8388b23a9278ec0eb055e06b4087489985be3c7215ac2b511313e067b287109eff151407f813102993df625f84bd056d3dee296875a9ef30f3428a4f7786c60e0c2e483a09eeb1cec0958f349ee71cd479a4f71815e0512407c4710a5e203a15ac89b11150ace15984c105693dbe2808503061d3db623686c109013dae370848e9ed309f416f829e9ecf19a43a44f659d5e222a791c537099e14747914ec988e23b227b1c46d06ca11f27b0c03d01611ff645287fc9ebf222c388483b914a20ec25246fd8df21bf42bc481588e22052407c0df09be123a406c80f101920b643e882c9ebb134c7adc5c90e251526266844b0a913d6623a85149eaf16cc2f94f559d1a00927a9c0e302ed3d464278f4f911e1f2a7a6c6f50de215e27a5c5291e7d3d2632b842c8e6f1ce439b85789e8f11d439b86b89e8b09247284f438a861cec3b24f4188e214ac2474f3f88e2123a245c36d09153cf6238848a9e7721544294f3981be123a047c38909850236046800b011d1b3e36786db0af13cde13e830a862f1cb418b874c9e6b09f418747c9899611b43e448a790a621544054833914e20ca451c8a511453cce37b80ff04fa0b8415b4f3189a21532797c38507813cb6756874c9e57226c44c481d9066226c40e4f299d5a3a3a41ac88f10693c9e23684c509023c967588e8e914f226c45347c989020434419889b0f913c8e3a6854d1d5b3ab444c46d584fa0ada366c6cd0daa15e2790c7111e3f214c42a88909e3b03dc78dc6ff056d3c66393874c9e2f136c297848c9e2b14ac1b6848c9e27026c31c4f1180ee1f7e3ef88930f5116ee2de85bb09853c3e306865c8f9b21543e64f0d8b1e17c2780c2ab0b563c02785c0a30a293c2627284c289ff16e430684ff032d3c1e30381fa9e0b16cc0e78ede9e0713942f787229e03057c0ce824d02fd3bfe04f81fc9033212440c4efd90c21f5277dc3f90816145277cc38707813bde1fb85148403026c1004ef587120092779c35708f60da2778c4db0985219e44488669ddf18043184eed826a04cc01247b3912a1eca775c161055209e2774c59b0c613b9e33885d29dcb183c28a4883910622544324edb9db609921bfc35d08120dfa1b5c3570b1211ec1b54ee3880a0fd428a47f391261fca3e7c10f0f4f1e9c3e748878a1e104a364c6c901a61e8c4434ee186ba0dfa442c81710ea221276fc0670325218644987de8f4b157c3d288609dbb180c30285149db71f7c44987ec831b15e4012818d0af200943808ed982020aea3f4c8950fd13b360e181671db205dc2b085631d993b66005800d032615a40fe479b8fe61e6c3df80d29daf181c0fe47f7818609da3cfc79f0fed3b56095830e9da71fcc44987fe9da30d7402785a106f53b3e1ae804f0b420df23e2c34504d11e8e3d187c48feb22543fa4ecd832613fe00a81fc882f12bc15d4411882e13fc2084ecb9d660512764c4db102b14bc24747b58f6a222440a485d82ce013c2d081768fb322243ec47d18c2202940ff479d8f3a21742af46398c1a07f231ac6350ac618e205fc8a50fa102f605e8015017d3b1e7648ec7088e10e45174ec99d8e285421e8a109d8f28745118441141d3b1602985a903013b0e25484a702523b0605285149d7f1ac42c886e48403181c100482190fa20822fcc6a10bef17e42b085f69a07069c0cd8d029d7b14fc22983cd085d3a962a08ea49b7305840af81631b713aee30781fc9cdb3aec33d86791cd93aee72186751c891c0e26185150d6615e439c87029d730c4c305c73f0e7a15e21e1c3870712065a1dec3c309560ef2304c60b0c12145275bc3d30a2a182421a4eb589ce0482759c12702520092758c84d1d5f226c4194ead91362132755c16702d207b2754c54309861d8428a4ea78a820e141e68451085d3a961c284329d470e1429f8457085d3a8639a875a9d3f0f342064e9d9a0e34540d58d188cc7183410046618cc615a4330482f83f207f4095860f0c221452186c813112a20ba185c30d0a260c2a74dc0f9025a053274cc65901753a5e312862d0af13a5626b82c90e213a4e337866b1d013a4617881209d1f14dc26285190a993a3604c809d0a29) (q (ReplayFast.packedGroup 6 0x4b60968f9e97cf3c842a6486b8baa01dc213c7af10d503f6213846681f303f407c4b5d97ce19045ae507f907e1c4a7c0c6c11f0141f603883ba9f033e0423e507b8ade18ca83cc7390ec941de30e874ea0e341c483c90771c16088c6a950798406086410b8d58a0ef082c1068d6aa0e341c46ea8d3f0422370a838d0711a7a08746e350758406086c10b8e28a0e7082c1078e4ea0e3081c1028d42a0df394c6bb82111c2d41b659a8b8b97160d0c19c8ac297172ac419d8b2c966b41ac19a834115652af655e8b6b17160ce459a4abda0d62d0c1998abca0d70cf4198833f15ad415e82b810c8b63133c26484d7152916be2d885af09852fa628c8480952f2a5c2688be8a0d3208c1f650678dd61bbc4f3506581d60432831c36508fd2cc61a083431661418678f854a9fd71b047f5505f89ae216c7a787130946043282ec30f1d760c2a818c09b2061416e26486c10a423faa815c38508b20f0278bc12b204d0dc6815854c81cb0dc40728f16a0b318ac74f50579e9e213c74750558d821c42829c09f004941463038ee885cb1bdc172903504fa1c8c159829f053a012c2ca81c902ed413e1428578a09b026c0fe504b88aa10c2824c3610a29411e14d873d208b167c37250439d8a410678f8e8ea07f14642a5503d8cae10b281dc4c10299409614f82a304fe05cc8128024a073145418890378c2202940fe5035895e12b436a4f7382623dca819c6eb0e2140c62b181fc8107020c01245e78bbe179c2bc502f82563dca816c6010af140ae78f8e94a053003481250278e760c3a812c533015a3b2a811c2d10b961c52810c5330a29407e4278f4f10961ff4075810d021e032c038829f03de09d40bc82ae8cb705dc00581928cb3196c32c8578a03b22743a4501b912e1d2280cc72d108520fe41f8890a02f16741bb501586f60512809c4bd078140461c2842ca01f14ac7a0848d0d760d8c681500d89e60fb2805c85b103e340a804c04906f1401e0578024a00b14442095003809240062ce837c9f573eac2404fff86fa16642094ffd80ce065a7fdc5cf1f113a7e22a8e9e8bcb17942bc4ff98b423b827fbc29b1d7e0a8a7fac82d10a13fce21d88929fe30e142334fef8c0218ca7f6c06103d13fae7c0848086f701241bd482b90561d227e2c09701613c6e1f684f30e91135607f8f1a874b135435d849306c60e947e283a29fd3062438085be9fcf010c0444fe58dfe1d927f1c05d0111023e032808e9fc33e4428a4fdf880602c27eec4db01ce3c527edc3cf0af13f6637d82810d713f5e74680b09fab13647b54fd38af219461e9865108593f46098827d1efe0c3c185873f1dfd217e42f88649f9f1c9c7e6c6eb08493f2e098814c9f9300fc0444fa78ad61b9207dc0fb1f4d3ee60568fb89f8f027c31c4fc589421c2c0874fc38c2a19fa7c9c6bb1f2510ae304842b07ad3e1e1648f869f830e142174fbf89b63daa7dec72f0f2d3eee1b28fac9f730f442074fb781d60b240874fb5908a21927d9c5970c613ec61e7851490eb040443a4faf8e4e1d227d6c5190d823a3c758ceb108f93eae757884d0a993ea623f8eaf109a152a40ec51f06ca207423f40f981f20092446c4e50bde22341df4fa784fe03227d2c59d06f53d967b2847c9ebf0f3421647c989961b0429084810f923abc2518f5e9f471464360854b1d6212027cfc0f90191197e304865e911322242494f278bc607c278ec39710753b660c38ed89a07340c3864f078c2e19f244ac85b112a22941b186bb09253b163608e949d6f3c7c2a74d03893e0e82452c5c90e29226e39a830e912b207c42d85c90742127c38947f18f461fc2449c3c70841223e13e82b2911b12f439148899da20a8a43ec03f0086123243bc3731e7921d607d802490e30b1478e45398a723e7a417c16b105d21be28c8f2690db150475b483988b220e242ac16b1e0d13fe0b584fe8fef0694681475f82ca1fda2a8c1ad1d8905f60b0817c8a9f14dc2a8427b82ca09ea13cc16504f109de0b28276830305840c0418582c206120bfc16102fd07de0b181f686cf0d5c1b3436986ae0da2211c53908451206236848088fb11b423e453b8a6e153a0a4c53d0291109629d875e884314e421041718a7210920afc15f02e120fe42a883e8f5b22243d64845912a2112409c89510251f0644a87c08faf22543eb485f912a21ba413c87d104d20f6447883c90b7223c446484191362102411c89b10451fae44d87ea908722944214807900e21da424c80710d9206e403881a9063212441847bd90921ef23d7c8490f5d200e43a88028f8721d43e1455f9126157a42cc89310e11ede44987b68abf21642af484790be157a422c85b0abd13e642384f89087210c27c4841908a13e2252c841094920f641e84a4907f20fc2524fa18b52060e0b081828a9314dc2a44f4789a2152e29b854a8917136c295848a9d2b1bbc74a4f1788e23c5a1b5c03906d53bfe0b58efe9dbf05a476f4f1382d63c4a1e1c16907853aee0b58eba8cc705ac331437786ba0dda1bec35d06f91ae623a86b8819311dc064417782ce05da0cac1690329065e0b4819683f305ac0fc419382d2064a0c8c1690321063e0b4818e892711c4249448d88e21232248c47109210f5e1b083d686f30d741bc437b86ba0dea217c541085d07ee0b581fa83ff05ac0ff41fd82d6) (ReplayFast.packedGroup 6 0x7f401e807b161a4432615c1f903f600348804c0f99323084607822518551f165888310896f12dc3e28cba980707f41894b9782da05ac1894b11813604423e2d0cf096e0d1478690e1095212ec29f854502ba04843e281d7053605b458685070a0a0c4404d81fd0ae2426a2a8c1610aa11b2635586c8961b141c25d8283019112de25b82f1194112de3e2910b096d189e0308086896f189c58684b7219e0d14588828d04fa0bdc08d8345172e16cc28285430a7e13ec3c98c6f0eb52e5e5cb8c02980f15a40fe4b118a0e14141874b0da19e3c342838505008e0a240bb9031062512de31390cf1e1a0d1425b85430a7e13ec25487970f262c34333800b004e422401e8049008a437434a87570d360f04150827d032a168c5888cdd02be1f744248c3d180e32a410b8cce980f301c2ea4c3d994a085c6654c07873e0e646034b1198c6317461e8c5718b611ec1cc8b108c4f433c7868345096e12e42a1853f189200440098047008a442c3cb879321ba188434286950eae189c2df904f0541437688390e721b93126624910b85ea32861a2853f0a8a0572624cc49161b3c341a285430a7e1e5c3c9910b19422c3488390e7843e085c6304b0d9e1a150425b853f09521a5434d86270c560d246678ccb1ed60dfc5868cc49943150425b853f0952327486e86950d36189c873862b19523dac1bf8ca1161b0ee41cc8b0c98930d142a1853f04ba1e5c3c98c9d2216437434a8c48a2170a2414a82972215443e0b581ff221b15c4012510b8a0a13ec3ad82a10c4e05da884c20318a9426e78683450a7e12ec2a284a921c20574090803d2135441e6698c9d04363152882cc8319a6082464e51038b3e05da850c047214144062b18176a1bb141427d8cad0eb6089486e4ced85e2057266ec57b0b1a162c2c38cdd19da01241bf50ff813607e287ec59521f7011c0bb4f859f0a3a3a87cc5b3032143d687a8c191842085c60750f5a1ea314410e8c54a1ef00540fe50f58432088c64e50f18a8614fc3c985eb0f2943962ca81df21bd436628284b90a8614fc27d84a90eb6436286fc04102ed326664c82270446334a786c34521c532fe2b48632993331541148c609813079435282728d331a641394b97972e30240d88c5c972f06cc5cb482d878e1c9c4164c6f8d2a3c32635c3b7011531a66358c9918d206ac6544c6b98de31ac0d38cbe98df068c0de8c6e9807314460181b91951436e2d98194a1af0c844fd4adb8a86151487290d721be436c56d50d7a1ca150c2a28ac516ee0cec5b345598ab209ea5fec06103292e5e0df8bfc969f150c2a290cf172e435c5a750dd852e31425cbcb97219f433c8784b978a8615145a78acf06862e5a5a7c5430a8a2d3c86e8f3521e62ad41948ab0a1e70cbc1a08b2ea1e3150c2a290f1168a0cbc55950f18a861514190832315812bd62a18545161e2b0457a8b38a1df08e41228c7a9e6b141c2828f34a1db01840c950eb80c243a62d98192989343a48758c49036631ba875c1a703363172874cc511952068463450e78d36329257cc63f0c7a2be257ecafd0c8e2c6277ecefd20d932ee65d8c9d068e3262872c54521ca0cbc1948323158543962a18545219e2b041938b38a1c7141c27d814521c314fc2a280dd02b9437e1a08335159d43762a1854516762ad419d8b4e9627014c58950db86662e5a86cc7230f25435e19b833915b543560e6806121a716e40c950d1855605fa867c5430a8a0cb4195831f15ad43360298182a19715042a1866099770d241a58cbaa19319c4863c5a50ba941b602b824f16252bd61998b44954b2bd4580833b15492c4e2d58180961f150c2a2906c961b2c4c587843b1619431604f8662a1870a540a250c18a0e13ec0a250bf8532051281fc4c5207d42f64c289b90682268a85dc8490fcd42e62dc8edea16f0a74244829a8f6b00d41b387b501551ec603b881b0f61108e1c1843f08451956320844302e10e2e32a838b0859402e29583cd08aa18a41b9840c9fc314c47f04ff58762164c021837c915713342a748a989a61724805482d888618f44168425092e127c2a58ff5084120b645488ab105a3cec21084950a9542d66b58dd5044e393a775c6ab1dd539ae7358e410cee39a2859c6072163166c31950af81be123284cc87b10a1341e09c8efa99f7341c0d981a7037e33ea683d099037206846835099a13233fa856cddb044635da855d0ab1c4e37941018e4ca15742ac10282171b9942ae6eb820b1c21351e6a38de51b0a08647264d47a15635c410b8d46a157088c10e8dd6a13f42ac84f8d59041e350a84fc215213d42ae6c38de7041a38a2854d0a90422088c6e750a99ac2082c6a450a7842a39ea852c40308cd428e08c8086a143166c0bb4f8b858e3e2a84fc2271b8d41868308712a13b18340fd509b80f6009284cc1ad1b753e2e26785cb1f1615327fec5b91ff9425e4be844912e94256267854ca127146c2a54fb58a3611242a54f939f6a17520f5c16902ce07aa7adc85b1e9e3e4a75bc4cf08963adc7ad5069a0d22132848c4d702193e4e26b8e951f260432412c85b1049423e2f683c0a11b11a478a8466a1170f540124f1589b63c52844c04500921232843c72d0e99421604b80baa10713442a6508182be175442487dca08312bc25f83be9f57410474a4f9f8a323eaa790ceff0621))) (q (ReplayFast.packedGroup 6 0x21c45804371a2421f148a4896906e245363c1899c86e3133c28d83710d761b047648994a29345248a5c7770682260a8a4d0830682213c42d8e950d763b248a386c10f061ddc528514584ce45128a3c33d138d4516175901e9fdb3fb40f851439d620cec540514192de260419d876d1305295619c8a54a2431f148909140a2731cb489c514187b226248978777226d41de3969076a24344843e2513d8eee260a20bc4ad082d3fb67f68088a24344843bb913d06860cec1ec912f137944fe14882b2a27b0f64897912aa277049c07d5121a246448289cc3191e4544368868e34a0ef0c6483b5137933e262c89ac339130d44ce8959131867644b2897c2db225144b61a189bca25727ec19b89d0a25304ac13e8f6f06160a6c0a291278136011c0584faf8d8218747d74eb18d823ac2892c9e722470d0c4dd51218eee279a7f8cc8705fa33223e2c7c502a2281a760c3bf1fe20ef23e2c7c5140d3ac639384cf0a3615344268f2b0c3a1d225f3c51b088a44825dacfbf06fe0ef2387c06101150f767958eaf0a461324360847d07ba1c3a5c3c44506ca3ac42a547c58f8a26625b0c6eb17cd2d7e2188435070a11aa5a0c4710a8614bc4174aef8a861cec76083108f8b2bbc3e287430e0a1e3c5a08337139522264448f3e96833dd44fa43dd87ba1d22577c9e1067a272a572c2c91dad222626d888895a701840cb47c58f8a2bb45698b8715ca2ed419b8b5e95cb3dd45fd834316bd2b4e19e8b5e95933b4424947c582ae1f1255dc167053529762228a148f8b2d04572851b14ba135c2a6884f10b63d3c3e28ad30eda2aec57747338a6a42cc3ad85130e6631bc0a247c58f8a40bc56447c58e6a04ac29a80eb05923a5484886bb01961d6c3e2814496832d043b6911e968340bc3b68b6106760d0c5a04b61976e0cdc5b05121873a0fba55dc3391575420e28d9082a23f292c1a089e0a1c33b5c7a8908295474384551511d8d823d9288dc5c90b9626a288cc00b001a02e288bc4e108ae3cba806c5531cad13b6276900ca22b154c73d50e38a52136487142b5856a1d22889c44713f944466ec8b8b1c252dde37786eb16ed36766d28d970416367270dd1111c520bec70d5111860a0bf472f510d9c421c2c71c51098c3619fa879d0d909be3e948794283850644226bbcd7708f634da885c5630ad217d2884c0f10191441e0b68169057140667248e5308f636ba38ac449087a28b2387c46d0a3e210224bc70f092e1c527b2c51f099217241b28f650e29242e09190188ea313243a849099212242c012491586420c9c4e949139226245401250f381be2052870cf7514f1408e29183651f013e2e29484d901ce3cfa736c6ef1f1539ae7368e6a9f7713347dd481d89ae408a263c4c71039229626688a4a1470d0c8795073807e428a5c5c20320e52a5e2d88a96966b2e2c3ae8b349f5b13147d64f8789ae3e1a7dbc4d71f6d422e2a190e08bcb16742f25035813e07e27dcc2db20693ea62998fb89073150c41c4ef1898a14647d4452589b2149237cc2850df110ce2198431071a422a2a4c5490896214443d8682905709f40ba8173105510ae2388ef081431454050842a8dab1bfc36a50f185460a6c35886e4a1cf0d7429790e381ce1232870c47306be13a437984c2a1bb253c4a9861b12c5253e30e8619129d436629790308a4f0d741b08526a19f42a484f47518d821d42860c54120d142be32e84349ddb004c2b38cfb83ae05da3fbccfb1dda1fdc6e081b11a1942961ae835f09ce0efa84dc16f213e08948544cad8a8611cc1af86ff195941a629a836108e6413e09587350a2940c626f90ae9f471cbc2a1836108e614d409285149e1b146c21d83c720d240fa413c82710a13bb667d8d191bae067c6fe4ced83b21e8266ec1d921f932ee274847306be1bdc656c0f7098532a607f82ba99432c441894c9984ae384a637c09b03fd3186167909090570acc0c381891dda182c18747518a4220ac24045258a4a12322f2c48906f917762ee85e48e971d2c276875098bb186433f4c55899e3e8a628c13d05452c3e5878c4d21ea026c0888b0c989b314462a8c83042e313262ac2052211314664e8c51041631ea5a7c00b002a02c2586d107161a085c1128cac961b314410f8c6086ff01242cc837e95b72c3c56d90f5161a3274628820b044a31ec5888cac961b2c3c56d90f5161a3154102821f189a2c446304b0d961e2b6c87a82170406441c5888c8295b714fc2a28b4f19da141c2828b0d06222d3c62e8adb097214fc25d854509520aec0e38c6e961b2c3462e90ff218131be090815c961b2d3c62e90c102e6059c586809b18de00942b881fc98df14fc25d854509520574631c07b024131761478c5d05322d3c637885518c531be282828f0a0e0c3a631c50509f61d6c87890d898bb141c2828313097212ec15b8ada969f2d3c62e829518c605dc2b181fd01364302631c4fb18ba0a54283804702892d3e5a78c5d98ba05dc2cd859f0b2a436262ec047009643025a7c5070a0a0a241898b4e98af32241058cca989327ec19989e6987b150429f90a4961f141c2828c3d06220d545a74af58a8615145878af5189241ac19b8b6c8cb716cc0e185950cb530f61aa8c3c9893150c2a28af520d62c3c5664c3d82d614fc25d85450952438c0ae90e104d2026c178812103f2) (q (ReplayFast.packedGroup 6 0x3e6c0874457878e1dac1ea443d8ed2281a1e3c3c707970cac19089bc87930cac4de43c794160f241ea83cb13d21dd407481230a46280c503846d0d820f7430b87d3160e05241e283c701663a8c50043cb93d2135c396852314060f2c3608835113a1d2430b8775140d0f2e2918a0313fa1b047b143c993d20f547c590e307920b2435d872d06c60d7426c84710a4610f40728775140e185c3a48829079510f61b1852313fa1dd45038617222622a480e43cb8eea234c4ea8a07070a28041e3843d07cd0f267c586bb13d2187429180e909ae048c3969077056a225c44f889d093a1bb437480bf0f9a216c2408149021e125c1ad83c707920f2c19b807100a217044688a01016e445c3dd89fd0b8e1e721eac9e9067628321c2c6ff0a5214fc7ce838508ae040443a8eb307aa14543b1842ca25f1bac5065121866e2d2a878c6ef05861c4283bc52320ed433e2a880531e2142be1639083828e0572371c0e70dc53e962808fa4a0f709741a7505b8546165c878501b8d821d3280ac51102891b8e3718814801300243f24ff9825214527d2c513028921c67d2887109190b1e0ab82c6832b16ec0ca4f4b8ada0d7c2b88361215d3c9e21a868f085d3afe04b8e709d63075c39c43dd8a7a048c39683dc9ce3017405c42c782b60b1a723c04f1ff10fbe1c68024858f0b1c3b68e4707de2912737d0370a29391e163902f058e1db48a24c5586a62e32163c2c71485312629784931d922bfc80a4bb19fda01fc0f84b8d8a5e039c444452589b23d2c7d28524970b39c472386771cdd2d0609d85149663159483d43ef86860d0459943eb87d613ac1f74a95952a0cec1998b84952b2ec41a08b68858f056c5988b4102b60b1a1b8c4c91ed90b1e163813d16620dc430b8a95171a36447438bf786aa087472d4b8d86e2199c3a183d90c692a5609e86670e860f643828afb12160a4c14c8a950f1e3c5c0fd4b8382562dfe39d83109663039c1634371868a051c1b84b1f8c0e07fa438c4af095a0ae48838870952b18748674a778d5e1d021c4c38900fe0efa163c15b058d29b6624833b0682274a490c05d010d242e2b1856f0dc91ce62cf90fa858f0d4c4908345028e0f6c30b873912161d0c1ec87050f1e0d5453682a314ee04ac39d912f06222c7c1638b310d822a541648b7e9663396c743817309f208746c84a778e722d041a2814707b6185c49083d9121629b453b8e86963f2d04738492186a61c1439c874312160d140a383db0f1e0d5438283d90e862bec30b89211eea3c5c1488ebf21e215845698b3113612b4e0f48ad303e1248638283d90e862bec30b8b1f12422e0c382859f0dca15bc0fd4b83a1e2158c0fd4b418d8228d2598c5cb04be3962595c59d00923b8257dcafb22a51ce60ad8738960f1cb4240901a951312a428a473986a61c143a1890b0f1e0d140a383db07b20d545368b2b0a5e11c454483d90a5e222430b89210e72051409481f88e7314bc23881390e7124865988db11c9e384c49082fd05920b440838b69160e346c88881c7227d2cc64f98b31166f0a4470d47398a861f4404d85150e7207fa598c31920ea379a595c52f08e22a2430b8b1f9cca29de18c89f294db1d0c31a42c794da29dc1638a6695ff165c2cc849295f715942b7862e951304ac39d8aef16820c42536c2c905a22c0a490c3191505242e1a281470cce0dc60ad8370890314f448543718f8a0dc41ed8997090245323a8c3890781120624087270196039c4ca8c550ea20f7c7d644818eee267a1edc3710f8a0f6c24080cb22961646077908305923d4484844818f8a0dc41ed84810eee0d043c18bf6890325ec37780cb0592416c0738a3487b70dc43e29121090225b43e28371224212041ed8591123b40bc4c042b5856a1c422c8c7c5227a039c758834314d913e604d80b087b712048a084810196039c3bb9143099e146c29e8a891536048c396846d18aa3db43a883db106a13e2240d1490b22120448e83430f062cda48ec7770f062e32240c12b01d2133c0659083109e3d3c08580711dae0b4415f884d1d5e146c3bb80e704fa40bc1878afb06862bfc133827d061605ac48e892109012bee13e830b02d62cac5f88967090320ac24086bb053916468a484cf0196420c4268eaf0a363db42c880e70eee2cc45c14591a106213475784cf0a36032c7b6812b01d2213c7a7810b00e23b5c16882bf01ce09f4187859106862bec133891d84fa0c2c0b582b303122474305882b1e4d164613e830b02d60acc3bb895f163e20ac1338189053a07c42c8860aa2931ddc89951218f8a1ddc3e291492242277c8178a42a2430dc407380cb148a28d4393861d0ea10dc61b89121132d455e1988ab8a24344841b887c50eee0d0452251558a5e2b267648ac8a2a7165c3725151871a10d2890c3712242265a8a7c52f0a2944861b887c52242277a8a4c777228b27cc19d8a44a243448419d8777148944861ec912f13e521c60c3802486e344843e2837110e225a42679145212611144c75145909e216c74a86bb1f0e170416486ef099e45144c785cf130921c6438914a97bb14bc24948718eee420c427885b1d2a3e1c1a086bb059203bc267884f1e9e043c37785370f0621c423686c1107a0e5c5ee4871899e1bbc16485c1228a213c7a7884b0ffa0f648a3833d0a5e124c76882a104ea) (ReplayFast.packedGroup 6 0x2e344e342e3899e42bc427885b13da0b8c4e98ec51d2a3e1c2c889f10d7617240658ec913d50b8e4f682e30d761b045c689f085c71bfc30b8449099e42bc428887b109a3cac28e83450a8e13b43a4874b0e4a1d9431d821d0cfd05c60b883371396133c857884b017e03a40b88123029202cc19b851d109a3cac199884f05c626ec753872d1e9e216c46586bb0d820e944d08f5313810e9616d86ff08390b8e28e84cf215e2134795817106661cb4299884f103e0b8c4ed844311961aec36089dd0916039c2498f7713ad0b8e0b883370dfe44e435d86c1074a0b8c20eced9118622fc8b789c6874b1b0435d84cf215e212c05f80e90246052428e885110f6213c7a7885b0e861c1416d83a505a2172c7a98ed70e26032c24e848108a228ac221841d04be1a02228c5470916423450885f7088639a21d2c6bb0a663d3c40f84cf0e0a151c4d688350886122c07384691352446c2fb83a5112a041c6db4171899e42bc428887b13ea05c405987d313de3a9c4f585c9089626f412882390d0105c629984cf215e2134795884b017e1474074814909ee05c44f783cd137a0cf44e986ff0a7227ac228916d13e21b047d6874906c62e7229cc4cf215e213c7a7885b109a3cac28e8f53134a0b8c76c8539119718643a4453985c6232c46786bb0d8245bc4f84171899e42bc42580bf029213dc27a884f10b6213479584990a3a110c29c842302e2127c4f58f670d761b0424589f0a2e31d2435d8b8ca277036489d4b8d85b62e328b7c0e72049407e2e0901e9ecf3d9c386500b879a114480845e58a1e104c22f85130a1e17940a243c7a0160f1a7acc5790c163d628b6c53306da3c5409e840ea07b0f3422a903ca02b039c4454ff7a02a103a2ecc5d907793e2687e8ff68a9317242a44f55896a03d47aa4bc98b963e223e2c7c5179145ae0958b96a2d31aec87845e5882a013602685e4a2cf112c2a751658a6245927f9c8070fcd22ae1c188ab109612647f951658c563a828b1cfd922c33a5c3ad413381ae04ca59cc32b065e2ce2453c8a71d1d457e17881ec9ffb0b747fe515d834a2c4a8adc5cb04c61a028acc16d02d60c2a7bdc6e11ef51d3618c874c974b16642cb8f3c973b18542064b4d866e2d325a3cbc306862d1a5cccb99089610fc5d24b999732110c5ce44ed8a3a133c0a383db0c2e11242a584ed1099438618c874ea0ab14748704ffb80ba0092269c4c920a90a0e2698ffa83ef09240fb413382660a0a7ffcfff081d453612a89cea0130ffc8045101808e026c88081fc8ff314843608316819f1d7c06187f90f46033c06680391f59452e2258894a293097413089b2a2870b7436a43d79d1a0f5a8a0c067017144f64b5825b12f944be3f9875ea23b133c857511786da4362889c4b10a29438e2908316a15f14742a648099012216c24b508983c617da291c0cb1dad13ce291874f09e60f9a811c263069d0b1e32b8898856b0ad40ac82c690430d94811451f8a3e0d942e48820a047132428f847c9e373c6c28a501d8d763da606e8f689ecb037481190d890fb14bc26f90f310fa048244cc6ff1e850b1e1638a05203a0b1c50282b51eca2264831c32113e5408e2a180f70dfe0b7c21583a71d69407619389de86ef16641bb4feb8a6a222a410c4d310413f3607b82e702413ebe7a18f9d9e260c427cdc0f7010a0b9c75a4f65858e28147b1c32f1489340e2918316911704ac0a248378dbe1b442bc42b5858e0ad4857482188fa20dc75788211116340a7aec5cb092d3c6e39d8aef06223bd630883d6878f182c28a42b5856a0f1c468c32b12d50f1e4b882b591a20f1c15a8f7506560c9c4dd4ea38656272a5ebccd91966087c6754893893e224a583c37f0289234641f82b4912f0d7c77a483f865e0e1241ac9af0d8226da414ca51087b0d044f243858656274215ac4c70ed60e141e3843d098e14a43ba84e1025603a429e8f75056a281a276c8231e563c6a15ac4d71416275450185230dde0b2436082b509d90e161e3843d098e0f641c2878193aa171e19e89be870b14a4095873b0a7e11c428a836101ca2e5c27086ff070a1d9457783110c1a0f5a15ac43714060ad450545258d82282a276c46d09ae171c3888381107d131e3ce8a0c88af115c5eb443d878e131c7ba8835087a0f1c26383d9025614943c089fc856b147c30b86c11fd61c4415a80cb1116051441180a909d91e06501876b105110f61e384c71eea10f43c08835859227523c0c3d9078e04ac29284c71eea280c4fe84d713aa1bbc8118a0a898f0f641e3812b0a4a14a43c088d1098e0b2441a48258c2a0faa263c8d12226135c41280cb1406131c44b8bc2898f147c2e49063098e3abc24f888b1eb92096889812b028a02a450189fd06ca3d9435d8a0d1d421bac30a8f5d104a0faa468c7050cce1e42414d11d14151e061e38781059220a441ad02f13a920a64fe83c702560f642928a03141a282c1b2851f09ae1b0423e8835113a3eba3c0c7811051225e1a0902f16dd1e063c08a0690530f1c1ec812b0a4a282c50189fd09ae44bc811452581ce14923e6c2dd1db11496294814509b24224292479d868626fa22bc34316990f1e1e384570f3a1dac3e647d3816a26f23e6c9fb065a26f23cec32108ad1bb60a484f71f991ba62cc858f0771171e26b87111116224475787cd08fa)))) (q (q (ReplayFast.packedGroup 6 0x3eb436080cf00721c3406685810f8e1f0c40d87db06ce057c1cc831b1cba378c1488e7e893b0b3433383d90a7a277426790af109e216c4268eaf10961b0424e44a1825614cc23890d9101e0fdc35d85150e4a0c6c791443d80aa051c2a3815d0cce0f6429e89d501de0d042768a030256037456d8533111611c486c83f70a2a1cec50643db80e20482171c0550a8e051c081815c80b3133c02c8f4f109e3a3c5e88327170101660748c611dae0b245ba405582ae016402a834312d5015602c875d0a8e055c1a2814700aa199c1ed843d094201542a38157068a051c33383db00b20d0421e82e3205e2762171c75d0a8e0d140a3866707b612842a38345028e199c1ed84f701d21bac29e8a2705c6287c16d80e7225113de1a089d8887b01543c18059087a13da291c5ed077110f60ab805500b244c407486eb0a8e0d140a3866707b614f429182e30686271c13e8fb90616439c0b5843c8a47015402c913111de23cc291843d85b6039c21e85908a4723cc477805500b244c42678a3b05b63a3c21e884f136e16447a782d10a450e4e1e6904a85c7133c857884f10b62134757884b0d821c3438882d105c501661c9815700b2260a1e3c4710a820f3422a838b078d13b626790af109e216c4268eaf10961b0427645a78a823de22c8c27d0a66222c14d829f015e440a276cf97093b0b8c386449b8a820f3422a838b1d3e18a43118f58872701543c1805913a20e4c19e89e6872701642678a51215e01542a38157068a051c33383db145227441c9884f1e9e147429988f911ea03a438282db04fa3ee47be843d13720b443e59055021e286c065807108be3c544458f89078110f613e82b302560c3c299882b03120a7414d860b0b2e04f42f24373866e0ccc4dd40598eee015602a805909da447a0b7cefb0eb5015602c87050a8e0dcc24d815700b2015448e849c80ab016402a87050a8e0dca02ac4ed00b205bc02a86e1105101560b7805518a905be276805902de13dc21e416f8d7613b402c816f09ef0d04891405580b21c142a3805506e71d0c3c7405589da126c02c805501ce3c5429c8373089628621b9c0e71e2a133c38285470a9e0dcc427885b1d2a13da29cc7350dc23dac254845089ef419c4eb85c90e190dce0738533202a1aec24984091d421e3a02ac4ed01d2126c02c80550896110c1b986bb087a0d044ee89d713b63a3c8058ea7109618ec05980bf11461bb221eca3d1f56279a1b9c533025605bc1a0843d13ae276c39a8ea11d4e1894790416f899e28f40b78e8e80ab13b402c8055099e153c427885b1d2a449202ac4ed0936016435d84cf0a9e214443d884f1e9e212c29983d901d204ac29e906702de0d0421e89dd1d420d4c236805506e620ec065863b0c7a0e047f589db09e3100c1fc842c82df419c427885b13ce0b245e48f8706aa05bc4dc44ed893601643828547205e1e3a250c9ed067628a224ec983068225b224dc0592265107e29985110272105202ac6c308da03a4267853d1dae042c77882d10e1200bc41d839500aa0e963d8836687270d0c19b89fa86e714cc30a867d0e163b5c065847b028a100c1bf8e6685c71474267846d1eda3eb441d80390b02169c1c9822b8baa0d9c0f9c81310c905c61e781fc82df0bac80f405982e21cec2a18157068a133c2a3853d05c61474857884b109a213c42880bf1e56216c43d816f116622bc4be837312da03bc37781f312ea425c30b822b0e1a13b43a587490b86171427b84f10e561ca4422833d029220ec3dc809300b202dc10e841f18b908ae0ab86bb0d8231544bc41f38dde133c857884f10b607cc38685c90b8617144b9822b1fba25e2115c3d9115e22cc26790af109a3cac757851d1eda3eb401c8367103218643a4872b0e52211a0f9c6bb0d8211444bc416f85c605c40ab83450a8e051c1b9816f074a055c0b882e306e605bc26790af109e216c4268f2b1d5e147478b812b0e760c443b683450a8e07cc74a881d13b2268c30b84ed0e9602a4115841d8a5e4052115c70513ba3db4065822b05222bec10e822306aa3762115c2eb054642cc5fb41f382e20b8c1b9816f0d761b0462a841c82df133c857884f10b61cec2a1816f13c23b1474a8a370d7611420b7c4cf215e213c42d85430e763c5c24d8e95103a268c29980e9109a3cac75787eb109602fc28e812b06221db438288cb05d613dc0a4816f0526051405681f308e239ba0f9c90b03f905be299812b0e760c440f9854308a227747b680cb028a0a8c054816f0c3208ac11c89ba89371aec360841d08a314cc0958471202a039c77b8492883b451c4ee43739eea05c2171c1710eda3dd44f2833d139d05c60ab84cf02e225bc4be876d13021474857872d109a3cac199896d05c625d41ee861722e225e2171c4cf0eda2604857884b017e0ccc4b6851d109a3cac16d884f103e1cb4091897d0e9a14cc28e88b1116a133c29e86bb0d8225e424580e712e63d04249829f0b92112c255836306e60a041d084a109360e0c0a4884112ee02cc1e28659086905c60b882e30eda0cdc4e742e38eda27e20b8c157068a151c0a3817105c60e961ed8a2285c705c426790af109a3cac427851d02ae0b8c3968333074a27641ee861713ba1d2429780e70d76222476482bf2296275a1d2c4cf215e0cdc28e884d1e561cb446586bb0d82) (q (ReplayFast.packedGroup 6 0x115e02a84c687bb011c7e243d5868628321b8c0590e9e0dc41c0c0dd1fd614d42b9437180b21d3c06e8feb0e6a04ac067837106eb09f416f8311224e0a6a1b8c0590e9e03747f58f39026604ac39a8b9700aa2b6c8348535019e133c5bb86510dbe3a3c426884f1d5e216c1888b1101360c3c3ad828d0d762cac410870d0bca17041b880810b850dc62739041024101661c0805906e20f5406580cf099e03740738375109e3d3c3a68321150d0e0602a837100b22d345ca43758a9a3a3c28d8bde80b301541ea837100b2032c06e80e7064e1cac7ba8847109e3d3c3a6832f1545016606580dd01ce2a3c02c8f7508ad0dc61ea837107020c8406580dd01ce0dd21c0c37107aa147426780cb215e21347578f6d019e01540738b9107ba2f121b8c3d5027e04f41c080cb099e42bc4278f4f0e9a0cbc28e884d1d5e3db406e80e706e23dd454d43818a3a133c1ea80cb215e21347578f6d00aa0e0406e80e715190e0617c84cf019642bc4278f4f00aa2b9428e84cf019621347578f6d01ce0e045b943dd87ba44823c0c33716cd15ce39d812b0a860c447378f1309663d0a1eac0cf00aa151c0a3815d07aa0c9c190832f065626ec4e88f7513790f5650584cf0ae621341ea878113fe03b43d88a0307ba27a23c0c3d51eea1e021eac3d50fd60b7c89447eba14628323d8c2df01ee3d9443e46df96e60d045e94651979a0d045b845e596de0d045e14573a15e153428d8bca89bf0f4405344b7a2c61b442bc86df22c50fbe239904886eb133c28e90af109a213c7578f4f1eda1d3454040cf8bca0c841ba80cf1eea0f242f243db8cae0e4a1bac0cf0e9e0dd42f284b707b6435c19785e487b70b7c06e913b0a6604ac39a8feb1ed209f48348b97015a02bc36f8311053600944178177094e1faa1d1c2cd1eb90dd61ba80cf0bca1d3c197870521ae0b7c06e83a31ed209f482343c7a08a0a6a1d1c12b0a6603747b4888b04fa242c0568c0287073a3c51d4375819e1d3c2f283831e720dd2171c2e31fd50dd6267832f07460dd4857916717f50dd640786bb21b20d8c197884f078e0c841ba8bb6878f112c454437585be44ec86c837506ba037c26f8533202a09f405690b710ba059c42043a3a22e0cbc50d43838e9e3ce42f284cf065e0e0c8578a50870717943a780df222e203c86c835d019e0cbc50d859d0a660f1c1ed838307460f3422a838b0826188c16f86d30c5a15e21c1d0d906c6037c1c143db878e213c40f85e50e9e445c40790d906ba033c1978a1b06ea133c09c80ad07fe0f6c1d1854105c644ec36987410ae60fbc32843a386422ea21c1c84f103e137c267843f07061ec41d185cf00e23f344dc43c78256213c40f85e50e9e037c88b90d906ba033c1978a1b0a66133c1ed8a33078e05b40b3888985be0a6a1edd0d906c6037c26f80f7087e0e0c1d182df07b5211e26790af1d1e0cbc5f848459992082c64348418fd60092414c41508220f34234481d9d0e38b41048e52903310fc50047eb80f63f322e5c5cb134d1f4e0958f9c8dab195c3cc45e580aa179419b89be8bcb17940678055141640bc4f445e58e9e015436a85e48f63207c42d84df201d1b5639683191e461aec360880f14051796067874f00aa1792316c16d1575179616f80f70bca1b544f445e58e861c142a387928b8701f401243818a3a213475784cf1eda0e02292c51d0bc90e065c88f7517a60d0c5a540cf8b860c9c2e180cf00aa1d3c50387b107023a3c5014381940e0ccc4f484cf109e216c06e86ef0a6604ac4458133015a02bc56d83810e6a41a45cb802501ea14944fe84e7112e01f475a82bf0e261c442e086bb0782100c750452581ea1cd426785c91d6e1c3415f86bb1d420a8c3168efb02ee129c631438181ba04ac299888b015e02b409984cf109e216c5e4884d1e56212c3d886ef01de14f429289fd140611b441d83811416146427384cf0d823eb430c870d06c61d242e083bf0e4a01f40428b9712320092292c84f10b6133c2e4870d0a4a280a3d8c0dd0682133c79c8f150f6242bc8b38bc08f63203c35d80dd1e2a1bbc299884f10b60ccc38685c9171e2f0c095888b0e76150c171474f80aa151c841474d81d23182395c05914f11ca61678a708e131cb4376c51d215e1a06756874e88fb146423e45f788ee11d414345c380aa033c0a3854702ba170c4ea832113a51796396861921c1170e06e85330e0a04ac4458adb0b861cd483485e513ce1a043ad85f71df51a0639a8b9715b61b7c2fb8515079e1bf47d745f789663eba2f2c5470b8b1d743cb45c38e0a13b62a38798819f13b419384ed019e1da459c44ed89da033c02a83410ed22832276c05513a90dc619384cf215e2134757851d064229c4445901501960dc453a449d879a115420940cf80aa033c24e86ef09430cac4dd449d8dde275221ec31513f1033e067843d064e279221ec05514150b8e29984711dee4362067c055019e2454076c9d5066627a2067c4cf215e213c42d81470a8e01540ae80dd05c614cc17c812b11162b6c21e83270942033c38886c113b9033e19384cf215e213c42d884d1d5e14741ec82cd093a03b44ee8f6d1f5a1b0427680cf00721c341f980cd0b021f0c3ed815f06363c8c3928515196a33641488c5289ef021475a44ed859a133c857884f10b62134757851d1eda) (ReplayFast.packedGroup 6 0x2aa635d847c902b039c40a4aa389ca0f0254dca9b066e0ce45574a9b95520d0c5854a8782da05a41594a8182622dfa53ac55b030528f603e82b4935f06f44d741098212153251dc7d10c0e3c2c0ff40198032007c05d4a39a292269c12f8a06946f263415a89fe922b245451b8ac3063e2ac251bc31d064a2aca51ac2151b8528ce4858fb294532cec55a8333165d280e0788f5493e31a9c13745f38be617c437b8f0893bb27747498e790cd239ea4eece7d1d0619d474249c7938e41d45c58e0a938f37546f382091b8d26be338834d0ba60b644cac80310d10da6015857f073a11ec1b481f30bad25e64bc8a03135e227c51c8979140601f4514489f93e225e45018773147a0bbc44f827d0dee3e644e38994913f227c4ee453b889214ea44fc97914061dcc51e8151068226521c1c383113d271e1a189c693e325e45018151132a27c419b89c69457133422290771d5a424a4bcca2b12f228f2515ca2b13e20c7c4e34a2b938e0c947ba89dc92e7450c4b94a2982b628d250fc0eb059204324d7c1511329260681d876492f30cb44e34977896a129c74849758c5215e24b9cfe50dfe42e415e491d95fe124c79f840909b60dea48cc5b31dbd232e2c488ca91eb164c1be48ef87be0e6c1b348cb88f63bcc44286ca8d8f11ec77988850d8d22fe77e815e9163106c4e248af88362872454c015001a021a35ad09f215208a41098d3c8d5b1ab435a82a08b17162c01b815e9147160c0af47eb85521faa44ac19d02bd224e160906490ff0174842487d824a0532066c0c3019921e62718ec108d521de01080130161004600f80110161211e2ce837a89c71394271846a87a70f4c21a4841802e007405d482b8cf60e7c50a4825899e41823f5c8610fe643342ad827a8f8b014403bc02900ed1ec62be85a9073e19d42ea454f813e07fa275c54f09d51d3e39d85431e351d36098873b1e863f1c188473f83464342399c60f03fd1cae2a2812507dd109626b82cf0e210dc645184990c8e0dc4212470d8c0e180c188438d885a10c41c680b88c7318e436fc015032508d602b8235030116466e98ddf034e36f22a7c54f0b22085c10c8d868b23153c6b982232169153e1128227043635aa275c4eb0a9e34fc11490b48a9f087c2c844eb9bb2352410e8de6892b183c0fd442190f221fc24c8f3b0a76153c275849508411b66014857d07ca0e741b346558e6a40e21e3c3c7053d172e09580ad20b914e600c801f017113d636c84dd10ed020629c808089db13145f4447d898a11f2263c62d20490b8e1648f5a83cf059c41540db86da039478a84db1f52032c06d889720fa042a077ca770e821adc14f40df89da0b8c3b381e709da037c09582e30a661cd42d384b30ca9037e0f384ed05c601f451880df1eea278a06fc54301be28e4747884b0ed2291c07784f513990b8e276807d03ce055c17184c70a8241a436f44c783ce055c26385cb03ce13b403e815705c61dec263870d028e02f4330826f065e274413080b50c823682386c32f14951b7e33e84e902561cd45cb853301ba0bd444586d70eb60a7c39182a30c4a0a142ee90fc8cfb04ac39a8b970a6612cc25c86f50de214548348e97079e19f2171ca4f065e282206fc7350256037c17146cd8b723c3a33ec6cd0eb5172e197832b16b113de04f914089db079c0ab85cb09ee13b437986559e861cec29987d30ca3037444545cb89ee1dbc2e584f700fa3dd419389e28bcb02d44e645cb89ee1dbc03e81e702ae282227bc1e702ae151c3c984f701ba13a407b82e902421bdc2998f69111609f436d80af05360ae40e381768b2308846a144f5893202fc05a814909ea19522a4c73d0e7e177430586f50e4513fe1b0835d08290e0e79d90ae8703151c1a2815c85170f348a841e78702051c2a3815d0ee601f44bf81470a8e057478b8f7502561dcc3b6853300fa03a426883550a92051480a80cb051e0a2c1c1884f1e9e3b5c26880cb0706213c7a7810b00e204ac39d83110a8614cc73784b31e8613fc0f389e3058a26d22a4c5330ae5147e28e851917d90e0628f807d0a8e051c0ae902f0efe0e0228fc4f70a3e25ac1a189828a3f01f4268851f091e0e0c426884f1d5e3d3c2a485c311f115260a3854702ba3cd47dc82db04fa3df4095830f0a161bdc2618101091e1344074873f056615242c88193019604f42d98ed702161c8c1aa86bb05322fa46a381c1135d170e1a188c28a9309f4159818922b220ac367829c870742bc1c1451f939a0d0c52744f7a24a0d0422bc33d13a10fb600d802106be02e42174381949e0d044f1437789a242ba1bac541079a11548898f5e86e310ec44942df81522092067c4a7095239ba03ec0cf079601f2076c2f109ed033e03e8059019e1d3c1c080dd1fd61cd40958375064e2ce2040c12b0a6a039c3708c491d4101f602a805915b614d406784cf0a8e0dc422b872f0e9e037479c89ff0a3615344268851104621ec076913b0dfe03dc16f91070ed21f14224837709ce3e6c75a8cad00fa02040128ecb1d66025c04e8e8d096209cc30d83ed08ce10d431d85cb0cf90dde2a3846b0f8a112428d872f0a6a147c3ad82a30c2a0ddc3998a0313fa0d942a48e73040a38ba28fc6bb1406147c4fe40ed80aa0dc407643ed8152146c224861b07da0f1428a8cc919be328c1028201190d))) (q (q (ReplayFast.packedGroup 6 0x2c6457ec69d16b12be613c8c650b66073c35190ed17fe06d457c8afc94eb0e441ce839f190a40246434895873a2c523ebc1cd21d5161e6408555842e31da13cc47104f216342c38c85191a0dfc6098223190109e613c87e10fae225401b8033187e04f460942798556067423882790fe61f5453a8fa10306322c2aa8895007600b46428ff517fd29d60ce84710002014c44a88a317fe16346458ff5190905f602b824b02f909e664082ab09660afc25a817905760674286850b08ea11dc188828718fa0bec13b8279000a29d25c3c03d08e611dc04b8ffa96ff2d6462f821318952d66112820b19192a26621810718091f7e6208107180111362538a88861b0d9c186844c8c9b16ac8368ff30c9901d63ef807496171fac3d44aef88361ef683687e50f7a02da543c2051b0d28be5178a871aa6084c6b54a87845208547054a2f9ae6384c1088e4e945328a410c8221040e373a514ca291a92080c6b04a298412086c69e4a1f8d2209ba4a6c471229d252600d80210171251e1cd8b0a8853150425884290a2924fe04f80b8926714cc2094929802e007405c4829905211aa00fc015003e008404b8eca923f1e5c3ca87190eb5246e6bb8d6c920f04c481348218d822082482c15307d92406860805491d3235c474825b1185232e01c88ca91ff245451448b1847a22c2264c521099123be26b8a1e8d93162436448e18b0a23ba464c51b170d1b1e01086c688c7056423148818b1222021f6c36107d922f67a5805489eb14ac27a45278a4e015245acedf0ad23bfa455c73b1f5d12de29884b6898f0b74263418d950e063244fc00b1761079e16e81e6899313247c0482d826a2bba363c01f20510fb61f68054899b13348b3466b820e01e22c8c5330a5e3b82291c66b13c10fbe2c486c686e30dc41f78e9d037a06ec68643ef86e234246fc81bf1c010dc61b883ef034a069c68f43ef86e234540d68e4286e3068c0d581a91a31066e1b8819b0b22068c0d58dd686e30dc45ac81af036e37f21b8cdbd1b7606f46e0419b833606845bf4301887628ba02ac3ef06020dc40ad80548a2f1b044bc43ef91ae145c472890107de1cec483830080ab01544724517860201f41b843018a4620b428b8301126520b645c81510602145c49f882d12520c9448f482d9172008400d882c8a2f22e40a8851690771bbc075883a891b3cf414c848c90870a3c14884928a2f22e448083710e0a151483485470a2e1e4a416c0bb1efd145e39d8ba90a5e23f47d1857506e21c142b386e50e762ea428b84cf0a9a2edc427885b0a8e23841ae835f029e20b421d889f095e13047a187990c761a3c34588ab0772210c4a389231d8a252244fc1310042006c05d814c905b254c49288ff20862532341c27d05b60f1a1b8c3710d0622e21b8c371105a235a1b8c15b06e120b619788f906e21dc4476437186e22392341c3711235170e0de81b719fd0dc648288ed0a46238446f88cf0a3610ec34188e9105a1dcc47c85c30a8a055445a8f47109641a4479872706e2230a2e1c68311d220b43b988f90b8622e2416c8d7105a22e419588c2905b148c467876f11f2235c1948f3311911a0e47088df0876148c467854706ba15c42b3866708ce2f4c479862f0c2e3a2441688f90ee61cec46b8683113e22f42978ba8917b43640ae468386ba0d7c81f836510a2236c43d84e5077217042f7868304c622f2416c51b10592f4e3b388f9179a1dfc46b4bcd865a230a482c90511d9241e19788f8920b241c45c890111860d0c48249079202241c46b877311f23ccc464833f1185241e79988c90652241647e88f89203148c46748fd8e76150c1b0847302564082291c523120d210e1ae88ff11fa241448084390d820d9474545238a4601f442188e492cf257c360896692c7255c36089629087056c5e94523917205445e9430182a622e217fc30105fe210a231c35d00260d7c00d84e10a46118c5e64907920e23b25f6c0e70a5a0d74370849297d311a47ff4bdf97a225e25eec0ff10f92f4e46b831f11852f460738bdc979b021c1dd4bcb89b2439a291c35d06be13842318522970f13145c34907920e2f2c3b988f897970ce44614bc982a222e235ad09b0d69241e48388d6978b02142f790a481e703cc845491b82a62392483c32112360c7c483491b863a2edc18f891a97870d741b0853308192ede010801b01fe2eda5e0c2cb20450fbe29f852902560fba5dbc0bb10f92ea62a2813107dd2ac62678ab0973b142c28284c2972f012c0bb4b8d81d60b248488f5121291e867a487a0971705842d587a4970314c42d34b7f833a390a5bbc51507e63f5a398c6d10e612dce07586ef1f0e3c747db4b718d861af47c946f1897a1bc47e94b6f8a6241625b3cced05392d6670081b31bf1224e0398f8e88b3116480845d182563284445438d9ea2224a0f9c581073219bc1b381f30ba10ac61c680bc832b130c1588194969b012477b8fd696971a9c3cc488180723bca3f5c0c30fd5045e430888080bf017c08b808686f30eb41bc80889677073c7ab4b39808233ea597c5d7084e01e2595c0e722a92c2e1f08a0e95ff15bc31b4afb88f625e2364c47b0072030c36440598e860162572c85d09210b8e07582e286f343cc1bc4abb81f2130a55acc97192a0aa463347318e623f62558c6c11f3d2abe27482f50241) (ReplayFast.packedGroup 6 0xa8c3ab905a82ff08dc0bf4a938eae1b92004c05700112a461108cd0951b2a346714a8f988e33ac23d8cda951b33ac3858cc08ab708dc2ad4a8b85522782532c74719cd296e284847109fa391c76783ab0825206e0b5847508e6181c2cd85788c83069c320417d855605f43e3c2d510061f8a39fc2330e7d1b2e30085970eae18c2364c5a50afe06f43858ee68c8b071c876455b83460aa40bfc5ab02fd0dae2a9879286d316e47fe8ede836b1c2c15489e2822f045c09e8af8822f320408b831b022e156c61f8af919020da463b81b5189614342858471043e0c64646837f190a0dac14482970626324c23d8b9086d7320408b855b036a312c18c8c3f0a1a142c25a84a718fe191464590e517fe0484083836b0d9229f2322caf908e20da463b8c810ab606d46258b01043e32341bf8c850332045c3a181670962129c2e085810c8a2e1c0e38c2f18ca16a432087e710921b2c1c883b90baa100c33386348d972c040cc836918ee06d4625816715f22e1c61781c718ca19043f0881308e2320410f8c8d06fe321408b87430d960e6464384030d3618d2365caf908e20da463b8c810ab606d4625821f191a0dfc6428117063230fc286850b171e2204364c3130522324a322c5c118fe30fc0da8c4b096a129c5ff812114ea041c3228a8a822f32041b48c7715fa30fc57c81b5189611c41bf8c85022e0a2414b8c7d0d92324a08bcaf9036a312c850855b19020da463b84b3096a31fc1a68117052231f436581c718ca0ae4154875716e91b2e61f81170ab632041b48c7718fe0d3425a84a717fe04840838757151d045e640836918ee31fc1a68af908e20dfc64281b5189642842ad8c3f096a129c64987c708f61624546812103322be41b48c77036a312c0b38b8721ca071c6178c8b18ca1c2c32081170d95156e61f81b51896156c1488c9315ee2be4640836918ee11c41bf8afc8f8f324c63f8af90a1611c425984fd094e041c5ff87c7190a0dfc7fa875b19161c8c3858a4c8f8f2994649436b95f206d46258c810e8e3234238837f190a11ec01c90a103321d0c06a87c70f46206c402836b05b20f6438586350d2a322a2adcc3f161631fc1a28af906d231dc0da8c4b02ce11d42388c7d162a066452d855b0e860f1c38282d90ffe200443087c1019a00ac5ff8b87038e077c6178c650c82322a52dc199161631fc57c8c8106d231dc0da8c4b02ce041c5ff8b87038e077c6178c6519160aa432087e10fea0bec3af455b962a066461f8c7d01862c2c63f834514b6319415482d30ffe200443087f30f8209ec066855b0002060a52dcb1518fa30fc5858af9036a312c23884b5094e071c0e48bff024229d4645802b0c8a3b3c0668a93190a1f1c3bf81510b02206c5488a5b147a0d9a58acb0b036a312c14f859f21f62be2585c2eb16030da463b8c8115f206d462590a115fb087c6464af986d231dc640821d182529d623884b1094e0efc1e083ff1c8d19ae054855486d306d4625850d09fa0da414c866b112b1ce40a2466b94ea2ffc0da8c4b06d20a6461f802b0332070c0ea81d918ca31fc64580530b522254642839d0cd61ea4430818305520a4463e489580a606d46258299187e00ac2388ecf07220a443358b0b18f90da653a81b5189611c425884a719260da444a8199038607540ec8c6518fe322c2bf870b15f2391c76783c107fa0ffc6408c8d0452304a57ccc8b0b522ffc02981b5189632141ce85d710c621840c182a9051e31f244ac1b51896012c6498bff096212cc253885d052a05dc6428c7f0b2a322c39183bf0e16070444a4369987e06d4625836918fe075442e8af7990a299623d865b88e225e21b4ca7517fe30fc01581b5189611c425a84a7057e041c090865b0332070c0ec8c651916014c2d4857f0e160da46428ecf07222cba32dca7517fe041c0da8c4b08e22174642847b14ca06a40e08c650cb6322a53aca7518fe06d462581d70a1612cc27e84a715f20a646498b3921ca15842cd8c8b0e4632043ad8c8d0e161d1c57b8b2695f330fc53a8c7f036a312c0eb84710966129c59c90e510ba15842cf8c8b190a324c391847b0e162c7457bc1ab21da319253ac1b51896075c14b8c93052a30fc59c885d0b360a246428c8d190231f43a386c88c8316a411a4587846e457213cc5ad04f106d60da858704de161c34e86408c8b11c453a41b58b0e06d41a88c7e8aab143427e8144836b32040da855484f311d4239858f205906d61aa8c81068e09e463281b5191e43545ff85b902d20afc23a8473096212cc25386410c0215e42c785970b32322c6498723190a0efc385839d177d19065ac8c8084d71a8c13541b58c7606d41aa8bb0836b2bdc57c8afd17fe06d458a8b1b160219143208b2516321a8c6454b158c76142c259876495fb2bdc57c863b04f2319428584b321da16cc64581b70eca320458d8b010c822bf45924af984f231940e78c8b033207342d28b190cce19bc3348c87191a12c4253855308ce11a41fe83be95ef18ec640827918ca0d541a38bb115f22c546458b49036e169431e8af7039a2ea25d8c509096227c42164ba9836e2c662c18c8108e22c6258acaf9191616940db8583190209e463284710c8e18fc58a81cd16332ffc01688a30fba21242e985d50e160e441cf839d1926321c642901707fa2d6258ac1b71902)) (q (ReplayFast.packedGroup 6 0x139476745018a02221a69ec503200917ce03585f29a3f0aa465a4a89951232e268ece1d1cca083c6ee4d198a660514363850d105d34566f4820f1c55343603390849a17342c73a839f1a41342e1cc839b1a4933ee67d8e8099bf3404693820f1a21064666f8e7a831f06440c78561001605da684cda51a62089c6ca4c07831e064400a8c06823b04747024cfb9bca083c7134ced9b2a083c6cd408f811e4212034d037013e02e4034842d02a202f2673ce7b1bc6089c6c140b982a202e2670ccc91925337e712820f1bc504766df820f1be9045608e8115098532fe2d08cbe9577151455d40f981f205321ebc14107ae324a2fac5ad0b2a17d2640cc8103e1189e0208626997f013c247837c995b12cc6494ca98cd6307a650c5fd0c9932760d38d0a96c73364661847b188508be1178d250376398a117c1bf037a34720cacb63046208bc6d3406180c200f40ca41b3836634040df8de4836706cc0d88d249927050409c8514991f05ac305873290cb041c06648138a6620ba000c86310ca2184409818100020d9a0e9c1d31231323602e808a8d1b0edc34647ab8052024c3d587c490a7154485d87b08d1b1a344294c8b80ce02ea1dad0991f690ea63438fee832b017c04583a9076a0652635c03d18d50c061808a228cd319a486344278f8a109c2ea4c87813e20ba5a3c59b1671214e2d681df10a529765a3844914b92d1e511844b141d0dee2cc837a95b32d1c56c4c8584fa143a63fc03d0289111e2238a20816b26344df80b5140128f651e8a2097e731fc4b84be18fa23b925cacbe117e6186c5f14b938aca15bc318460f8c1e1d025c8cb9117261b045ca4c839d421d6c39989c6990300f47f64be18c3218745f04ba5974a2fea57fc56515fd08fe11f8e0a98ff269c03989fc98fb0ce44df4c77867e26fa58cce3f04323772380c7011631319612a834e814315140504c638dde0b0c3894c3f83921aa224ec5310c562dbc805849d20061d6a097c12f02992d6e61f8b5a98c309544d04c5d8e16393262acf411da11ca6161872897172e2c3f348ff865a0c8c4de480990120d3a1f7c03907dd10ce5978432803f003400f47b1835a1ec22c2c3e50b091cf639e88fe9527165c54946cb8d0a1b2a470c02f11c11b1e00a86c696e7194c327865700aa15e24d7c4d716e51bd62d289ae8cab04ac32a46f18dea1bc2501c4bb140520ee26b883a8fd706a43f54c4b83120aca326c41b049e193261fc31d17630c944de482786be0d845d8465f8b4e197a080c101030e0ae21f3c82707cd30be19689869843210474d4c19863e274260ac6f51e9a182c7d842cb859641ea609c6f705c21c8a601c04f07792ffe1658259069d10be21780548cff185c33f4bfb9dba18c25fbc32d139911961e9846497d71044209836f1fb5114e2298f5e95a7195c7c145e38ac2178c5694be593ee2eb618f89cc97471bfc39d8b2492e703fc4b98f7e9737110c7784b998dfe32a237dc6ff0df61d92200cd9f1e8a382a1f9c3f3080214520f9c5a503e52d7679690ae96b7274c5aac31f1375196632c80bc88832e645d68b9917362e642208ba28cff112433f46fb8e5e1e6231fc6fb056d18f65ad863d17ca18fc5aa4b5b96ba2faa31ec6470c7a2d6a5f8cb5f08cd2f4e1a98d7c8a1f143c288830e92bf1404287840e92bb257c4ae802492eb188c4ba4bbf9e3e43c25dbc5950b3e1c8a5d8c43500a925ce13e873b12e522ee26084af05e617ac39147f7a1fe13aa0f5c16702d207ac3fb88ba821313440844ba997522ec410b82191b152ec68568e52975337ac6ed821d1a952e3e17590a090d7014c2d4886a96eb12ac25685be96c738ac11e8d9a96b334dc67881071ad12d4e7248d6d04223832597c35f06c210b402a49c7938e2cbc5a98205043e373a5a9cdd90426370a597c9c720ea08948884b2783ba43f2574cae9164e35a410f8d7e964f08a410e8e4495d338fc6be82211cc92a5654a8ac715a20cd45744acf8e6a1252368c42d1f8e40dc21746ad8e6a0a1436886ad0d712ae655c8ddd1c3a080c71f4ab99572382410b8dc49573082c1028dd2945328a48a28ab906722ba2543d06f150e362c1038e2c950f08741028d64946b28d464e8c19042231ea51aca351906087460a4a35840e08146104a2f945e28d45678207150d2b3e51a8e29043a358251ac21f044208246ac4a29a28a2b42106ca29041914b62968492841b0834567822714692b3e69f820f1aa52b1625c82b695633df421a4aa58ac23e9a2f8c5950be10c46095831095372ac44bc45bb8b7643b24d5c9b3089226aa48aca9b15490bb617682eb011923fe14286b88f031124783420d94523764709820d1ae51bae2908727059e1bac3608f9509a504d60fe903703f604d428a43499cc60d247214331922a23fc3c08331067a2b3a3c0c781158920b60fd882d03f90286050814c95bb14d475045858b0a00d41b340bb813e02ea55bcadd065a0cbc55b4add96a60cac56e4b258d221d9258ec59b16720ff458e47ab8f561ecc0554b1d9d9e21740ec83c09637158465f4a9d8052433a54bc0490b2116c60298551073e00ac78844cb952e16c426284cb15392c660c482ba8e933ab43a44b15866e2d8a585c00f01152c060d68e4c95fb2bf4336867919c12bf6674867319bd2be617a8722952711d42388a9295ef) (ReplayFast.packedGroup 6 0x133c2a5884d1e5614944674455885e008400980b10ae2159c079863106aa375221ac70b1cb510be1f6856701e6015400983610ae2008422a845903fa10bc05886370869115621788db08d625e47dd88de886b1a44517442f80aa1154217815112910fb647980f381e62404239843507da243c4868323122d0fb621a88f901e624041f6833b12550fb648083ec81e7240423984350026008c010801b221e370407944e386aa271a079c0130ae200842b380b109c603cc31944e38026159c5178bc516d205da239c901028e10d447c88cf06462f2446b44358eda10d43b488e504de3e8c45c87690eda23a400d802312020084009910f0e5e235c02a854108e60d8429a8515120202e41ae8c93026e01f45178959126e1d5c18a901888d702e447644358eda151c7d1814b120202e451b88b907db0c84467414b80aa15d41af856708a614e475e40f380aa0d841af83ec817302e40798bcd11ad03ce47c876f0ae2159c07986310ece14d45b687550e5503ce05c80f3083e10dc474843504de052c02a854100260d8423980230042006c517910f1ae64374806443581e6052c05c841f09c6004c2b38bc502ee0d742b8802108d617bc7608eed1ba9107e2178b2f04de3f1c517414b8a6613fa079c48f017203cc480814b11ae0c54467414b80aa23a42a0835d06c211cc09e8c930ea609bc80c897881e721dc02a85270a6615041ae836108e6107c09e8c9301e602e40ae848f11d20d741b0847306be10d41378763104e052c754871b12f223cc46b831b203110d605c879487db0fb44a484350d0e1a4c51740b981721dcc45e80b90efe1dcc34f88770a6609b402a835d06be3a7c34484f08d3f0d7400983610ae2159c45e8177178a18dc31885330d3e103a45ec15116d102e60098571004202e445e80b11ba922f63b98cba81731dfc02a857106be00842b3801b0c6e18c481e80b9117932ee0a88dc096d3099c5b640f3829e01542a08cbb0aea008c0798901050e373a079c15901e60d7402a83610ae2159c5b4853309fe103c22a863096d303cc2b885670c6e2f145b483ec978b15c401081fd0d692da62b3801302ee2f145b4846a9bab07f45174dcf85ea037436b829e81e7004c01080f3029e370405848bd80aa22f422a842e81e703cc02a8541197621dc0ab88fd0661370602a8b6d08aa0fb25dfc4cf177e44726cbc13301ba14cc36390070ca11b6e36d8bb7054503960728f151f890b7e29a8feb05be3a826c9c1751b811cf6179873c8dab1b543c9442b81ca225c2154819843e08247138e2d0e16387221cc819087134ce1098d929a5734cc69582291b2d34ce11282231a6531561028d3508f6356a5aec21d042236a423d8e0c94bb027c81b8ebb0a29033e18380ce89230a4424847f78fee271a32cc72716b9111e52e8a13088e28fa22bc07d226d0cfe19f84568107179c0f8889f01050cd64c4899f066a262a29cc5391292196254dc0cb01ce2a6a565c07d15952f865f081fe8ea301fc3a8433f9b9e261c19f8c5488af279c22b899e96d30d7c1b0805512923c9a59fc2a3018a0a72168c2d1058a278a568cac715a22b1c59f833d16d1373e1a08c549b8f14644bc4a3d947a265a6e1c07d14852f8e03e898a973f2a1403e8a5896672ebc56882b5173d25ee03e897a8f931f244bc4ac797c62b1c19b8b3297c70ccc8ab4ae795ce2f8c15a8bf498ab26ec1a1898896db252445e4ae585462b9414f4491851e31542484ae5851e2b92566c40d1622103a560cac120d62b32585c2211c95005e00b8b0a968b2cd45a2906b16d914c62989160895312f47a140e181c212a26e0c6db054536fe3b78a08903320644fe4dbd9d9e013414e4dbb82da3d2231ec47b0c79209622585c91049369e4658e5a8c7f0a0431f44a982e60a8a0e8c4a91b4d05c61e8817080c30744030437980860de2334c57d0cd1318612e8c608c4f071c313437b88120dea60ac4b318292fae27f8bea90d706b443546558a6a195254ec1ad15392c7658e8e468b6306b42d8473d8e7a177439143758a660dd2097d035025e07e2453c34f114e25e26dbcdb11caa11ec72d46818a3218643408e8e99333ca42924b5d8a3a2d721c1c51d07051c1e30c8c988cbf14cc32f43838706421a082c1050e0e20f26d3c4a7105e12547614da1858a2752432c02b10c92fbe37b80f705d20ae245fc03b117d2e962598722946f28dc5044ae388e22e92550cae317de0cec5d54a5f9542297a6cdcf2b0a412a86550833b150936562b4856b0e81118623085270d0a2cba290c5212035362e22489fe935326a47c189ac9a47342c6914bbb8ac22eea6c0c87d02b92f1e2cd863686030c0451f443988722f1a5ddc5690c6d10e621c844508762eea691ce791a460e747394d7f840e360a6bbc5331fed10be1af8361085d35ce29a904e9adb026c7b0421998a6326c10c8c1e9acb025c7ef4bcf8a6a10025decd391b0211ec6c54439977a10e45e74d6180c610d26a5c4b5024110060a2812502b901b603690f8832b0654200422f845e393471f81c11a2d06ce0d98dd51a2e06e472645f383920edc020870e80db16cc874806d0be518e62dc8638832715842b190f70325352615489ba9a8736941048d9a9a7f08dc76d85868d1b38948538d8280ef014c03b428b80821a341db846901163234145488789ba))))) (q (q (q (ReplayFast.packedGroup 6 0xe642d2822a90e3166c0b3813902823b748588bfb0ada3bea41cc581073a21aa23ecf2508f920de29a86d71d4120ce2478796900301f44cc44dd89ba1b74572829f054617bc24847ff82b628fa38dc291051e1c6a2e8c275019617420f9c03903e515de2bb87f38cba1c8a101c1170fe608141018c528fe7326c1058c4e8fd7320c04d89c68e930ef422f8b771f7a1e6236ccbf506322eba2fccaad16520cec58445cd808a04ec77d8fd68b0b2154838445584fa0a72169ca6716060b2459040cd868a0d4c2e682990b3e1b5c148817721be43ec01387830eae0d5457487f30e920b4c1108e5f1b6a033469342d395d21d2442e83451c7636bc7248d17054e041c22a8811102e1fac4018dfb05a617c411744559c9e1b642c288e108aa0e442fc8e4a8e9308741148e3d1a3636c43a488648fe70d542e687570b3e43ec14887f31af635e410f8d668fe70d4c2e687570b3e43ec1aa8ae90f0605dc01390df0dae0a641a287f31ad634e467980cd820e06ec15382d310021f0406647f395d20d144198b5919e234dc17d82a70ebe1fcc3ff82d3038206a422a8d4f0be316cc2f84833868a087c67a8d3b0376041c17d82a70ebe3b4c16948279042359c1028d54904308741088e068f7f2e7c541473d8e7a1cae395821d040a33ba39ec7bf043a084439e47bf96b208146ab81071a691d2615382fb225e1efa39ece09020e36a2395ccf10422343a2e6c35510ba17342cd8177009614b400690a11fd62c7c38ac71b12f117361aa872b21f6158c87e87850f061db43bf835310ba1d0c56e8c6f027a05445e88a29122a173403e843504be26622e6c73d04be173438a473d97662fe419d8aea8e2b406455045cd8e2a173439e82131b62369c72a473d9b5238344658e168e6f39943858e808e2b1cdc38a8e588e6f081410f8e348e572b741aa8c2b145d1bf637e872b043a087c6c68d9108f634ea38dca870e3640645de82071b5611ec711472b9b6e08a448d471b96ba315448d4435886a1c6c109881d18ba38fa38dce171c121c2c708471584263842381c8a901611bf680c8bbd044236d473b847b1d0d1bc60a18b408dab183423540138026365a041c013010514c600985308d9f004c39e469f8026323a349c013157503e600980f88d13004c60a4687802625d232ec0131e9918c60098f8c8c5f004c378461b802620da305c0131405126e009849a8a93004c2a444b7802612da2f3c0131eb1177600988708af3004c43a41e78026079a2bbc0130bb915d60098fe0898f004c26345718026179a2b6c0131f21159e00986ce8a97004c37e453980261cda0c6c0130319149e0098eca8a4b004c75945178026182a27fc0130e0511ce0098eb888d7004c2bc402580260092231c205221910d672c84351c8911865db8b9688b7116c6f8820b1c69116e11282131b990c066738301044a08a46a244539c8a114c72c44559cb239341148d7088a706ac6ff442f8de61e620cdcbfd0335107e274872287db12cc25c8efa86c3327c7988c4086bf2adc56c435d838643ea180cdef0446363a0a5c9e10c3618645be40f398b2316c28a40b986021c5405c8443144102e638a8a1c80ab1cec8b5402382d6059c83840218e6a45aa00dc01302d6414a009c0b90026006c4618055065a439c25685750aee159c18f88f9119e2dcc7a140138026235a00dc05517961494009c01300aa2f2c472401388d601541ae90d902a2004c03e88fa80270154873814b02a20d7c427885b08d6133c1ae80130046008400d8bd10d763a54079836112123ee4486436180fa11aa1afc14b223a11aa0a5c46b0026008c010801b02a213fa079c319070502e65f6805587da159c079805500260d842b8835f004210bc31b80b908b61b445978691016228ba05cc14b068a03cc21790dd0ace15c431b83ed10ee107c21b80b90636445205cc3ed0a8e03cc05c80130046008400d896512a60ad40a98912829703cc0a588f2885f0fb407985710ace149c23086308297052c21783ed0ae2159c07986310a4e145c05c88ed07da151c36082b502a62442217c3ed00aa116c482414b87da10bc0a5846107da1e3449d414b829611541f680550ae20d7c2b6865d08a5052e0a5842f07da1de449d414b87da054c0a5442f87b210bc22ac56701e615c4317857501721b940098021129e07f47438e39042202c46c8442f87da02e402a877508b62cbc31d842f0f1a250449e894512723f3c4198820885f118c1f6c0f3017201541b083ed11ca11cc22a8943128224f449d86c1119224e421788390f25149605c879888ab115446145178172145c4a8445581e623cc217846b08e6239422a89790d82133c02a90af177e21344928f2b065a1fe44aa82c7125d1156217846b00aa0d842928459065a14e428b88e508aa133c59784370a96213c42d884d1e56340c8788687119224c444c89268d0f24b444c89228a73239407980130046008400d895d12ce23244a5452587da03cc05c86d500a90ed61da867e89ff01f4489447380aa10bc1f680f301720d7c81e879288ab03cc28c851d12b510be05c83ed01e61e621f6c8e501e610bc05c878f0ae2159c079842f0c620fb405c8455178623f421b84730c3225844ab8935207e1cb418c8d9b109911ce28e80f3017211cc4b08957126a258c81f872d0e9111ce05c88ed0a3a) (q (ReplayFast.packedGroup 6 0xd5405f90710e2a253c0cc8b2b1c8e0b544b0822b806a1a6c34a8685147a298c10e85c31c4e08ac7154a63806a383c708822b1c2928f601a8211040e170c728822b1c9920864108e3b040e386216ac715027e04dc1aa80bf20e20a544a1828f123a253c0cc8a870b3628d41a286950d0a1e0c38386b10c6e0a9c16a8c171db91c5605f835520e22cac7238714941f1c2c34a8706932b36ac1038dae92c32d4c103821d1c451c6e38d9070928308741088e08923b209c6bc42d58e161b244ca82d48da71b4c6a6479596a608146ad46b18d62358a383cd5f12823612369cd4f040a3542358cd75040a362210bcc17042e303231ecba91a8e1c2c1a985cd8b9a2c64111821d1ba517366b48d7d042e3502115c3e10455170e7128d7f1c95153627a8ccb19923b7228fc2eb01990f566488cb1040a335a0a4c39f10d5048e01e81570e0502fe1a98355017e18d41ea8dbb0eda14d458d8b3102b604e409e891d06fe2c44531859b008e11ac7f780b11f8a1814507896117e213d46d98e7f1cfa18f473940bf96221e3434d87890d0a1e0c3bb83d5015218540ab8151027204f40a08a631592011c5e38fc50c0a1c3421880bf08ae28f205fc5e5099628a452f851f0a9a212c42680bf1e56170c074814902462e845d58f0d174d170e56a8af120ee2b7a1eac75707a913d625c8edd194a081464444b9822e081465143d58b2e18dc30186050c0e0f54485847102a207ac1488c93061612ec25c82b7856e2bd2205cb0f19250f563c4863485ff0bfc503826f14161c1c31a8a0507aa263406f833713d10f56176826f05fe281c50587070c6a14cc3cc8795140a045c63d812517f613d44bc8c99150227a217fc2ff118627a217fc2ed04de0f540928e0b029e14d4502811718f6102c3978515078a0bfc4bc856b81ce3dec370891d08010bfe63a8c790a323a3c17f884a88170ce450643d5931a281403e8a090ece0f52176c25504ae281a0f5c35509c641c4531875705da07ac5dd840b081240c417681eb14ca138c34d835520e2298c3ab8bbb07f21a5485587770ad63cdc1a9916d1572320404690bd038307042e1456ba0e22eec2b58569040631343a08d0685db138c532878914c6165c3ab8355040641c462686e5128a1abc20585cd06a6416a0f5c35509c6299434a8a630eae080c62682ed0b2e07ac31b852f1db907ae07381ea85db0d5454141eb8b2e188c3588f150da60a6c34382ed03d52a0e09c907094cb138c531835520e2080c62685970272295652a8edd17f618cc3aa8efa94c70d54838835318a129563ac840b0c6928de55f83191565288652a8a62941f025c0568b5e92b3119c4ac4a0395e60c6456b49ab8e6206324bac7651e8612524b3c4471f8202e24b2c07104520f8c6858a0e92c700e411548e98cde23a24b0c43701723a94223495d935626c220bc4171825256e0669050922f33040d58c708fff151c3ff44ab896a12c423b891680df12ac257806e92ab3674676822512a9256605c81918322256410982251b952566719820b1bdd255e67e82131a0925566998d9c92a73a0469381c11cc925466c782111c65253e2cd8b96929738dc742820b1be5116e22d8cfa9293286430e8a0e928b2bfc8a949439aae35a41028d7c928308146b84905a06e125478581f8803b34ac684400f803a003c058438d89a20e341bb484180ba241229dc7d317d5146e28d853a90732e2c0c245499b761522419c169108108ae337822a8aeb158c2ba45779b7615da3f9cfd510651ade6dd87f288c30a5423040cf8612033a017c02f1071183e35b860e91db05a447645ad82d616b249ec2f31b25038617880e09277011c6b246b182da1ac4235465fa196197a145c1df05151a2625c8688927336ec5b345e5946217944cd4937827a28ba49ac153133524be0a9877502b624bc3ceca0d0f3a2632497c92f02a624c61978c2e925f054c3ba8385870a267a496cf8b12f124ae6b18d531a5a22c46ae4927822e24964928205042632aa492cc9b04123342491cc850fa1246e838869d0d69029e05680a6922f01bc0124841908223b2489cd1d122637141128e209227082c1098de08c1f0c24307443d922610f4505491386360c644f449118436313c487cc5f043e314a10dc21b042e0894655421b99a2086c64d420f96fe045c668820f18a5243634f8b4c921331c4639874718d91b5628585090daa299466640179d4a005c21949059f9231fc04440e381c60364012490184fa0bda47ec901120a23f467f49058436087c68049019a36341410b8d2691fb089468b48fb81b2038c00d48f99b1e087c6b748758b3621d2479c09f20ba40d20fbc5ff012a07da476c09700ce0092474c02f045523960298f110b0d22864bc886f148a2814404c32913bd1b566728ce30a2919ee2538d4a8b5b16b436a416f8e6a05ba33ac67b0e9619d433c88088cf72274450885b101a125c33d834e85970c6c165488984fa222220fc6f7083d0c361cc80350b020f8418648e18d0a3f943c948df93d231f450642bd8dfe0af246dca050892281a46bc98f08962662467cedd0b3218da217c42f1e85232e09285450fa2145425a812e819303240124659899e1962461c735062122f60ff813101f122e62cd8eee8aef129c23a85768aeb15a41e7857490ef1aa42f5879290eb1654354422b8b02) (ReplayFast.packedGroup 6 0xa6428584fd0eb600e4004828f052a00d425984b5185a307c60d8c1d184630a40b18747022e3b3415c8c110552052c5be85e907be2e24612870b0d4a309a01cc009000a00e44a780d5817e307c052cc29043e305a01cc4b3094e001414a829900721c8c25883b9077e00240418117051e00d40ba81c7014a02fc0c0881a817f02fc5488c9a817f08741148caa807300240418117000a0a3c14c8295009600d42858475096212cc27e84a721ca16542d683bb02ee035478185ed0eb6020c08b80390aa61e6201cc50d0a12056c4798bf0801304f4002c0350a1a142c25884b3096a129c002859f05220a5c0048039077e3ad405f85550252337487d81170626249c64b8c95039217bc01887df06060ae4542872914f9058e1098211185102fe0028039094e12c41df80090a1a13f464d81d9112900e60028291001200e45a38c9519360a5c2cf803502ce143425884b3096a129c86f90e5038e0ee463382b9156a0ea465785bf103611cc08b830304862cb201cc009000a167c59c8c9b1956249c1148129182d0026002829104a602fc0da81170aaa24940b38b8702c6428410290e5038e310c6618ccd196a30d4636803906ae030c04a80090c8106d628684fd025205120c0c3a90b7d02fe33580350962129c1df83bb017e04a465480d5043e30a206ac697216502fe0028297096a3ad425384b107760efc3358253006a059c0da8c1f1512249c01882790d2e24ec0ca913d14d1001605f80050aaa04a408b8cb3040a336205fc555008e00d428584b109fa129c66e83bf07722d1c0eb875b0e06056405f8123169500162aa8129006a0e440e083611882327c44080391022205c43087c31882045c02389271f8a4284618819901aa034c00280c3192a0a2464b87df21ca071c6538c670b5209040c041c183822d8c32d41c18aaa04a40dac205022d04a601a9126817f12cc2538af880c7307c3a38c2c806b143427e8035028a00d4031845d08be059c286850b08ea11dc25984fd008e100c05f90e50b2a2c9c87e81c903b217bc33d8927013616b40128ed90eca1e3c3ad8291123e0c3c0a881270252087c6608c0b196e311c08382fb0f7d04a633d8c97156a1f7c5388a57067629ea093c67b19a2326c5448cd50cda25f205fc0630806011c22f816708ee12c425383bf024e249c04d80bf0049049e0eb835504e500d628484fd006a04f420a40bf8712440201ac28f052a0a64031816708ea12c4253859b0806253c01a83bf0ae224e430380918106045a01ac4b305320a544a78f0300c6100c06e828f0096117422f83d90722059c23b828b0c4e01fc5a380250122020c08b90510e86029405f8c9f1966325c64a8ca70b1200d4355870b06ce221436240bf843a330c66c85890f69029625984b5057230b460e8c1b182206d461340838106307c1028c16810708441038c9a80c712c425383bb21ca0ee2018c355006204a403187832165018e1a981290062181c0e086330efe02fc2c785970c7a351c58d8b3121ea018c09b85cd02ae1db40ad815102d61d5405281ff1136031409381f1113e020c7e441279a8e17340a8902f024d066e10b8218814b163c29a800d013e02947618515096207a409388a9205e066a0f4c58f03d23fb43668bf10dd107063c1812986a600c405f863502a21e243bb812910a9066e0e085f88253181c31b859b0b9a165c5d4858f1a8e1c2c31a8bbb08aa178c093c12703360702093cb29155a0d0458240639f4a14d47f581450a1a28ea018c0bf06aa41c416a8297017e0d5483882d505320a4413a8827024e00c469a8d5302b605440ab859b068a250c03190df0e561cf443281bb14ce294c3d1807d100a0b62031c1290d0a0d5405f907105aa0a641488275104e049c018812902e6066433389431aa6055c2cd80230d62018c29385350a5e164457f86e50f2a1c142f587070b4a16042e986f510c61cf443086270ab61b4a031c129006202fc1aa907105aa0a647d2829104ea209c093815b02a2055c2cd87570f121a6c31b831105f61efc39e805d00c60f4c495412982520b52018c2d502521e0c13a835505aa02fc83882990522087414b8941104e049c6d480c300621e244a282fb054e11e438a4275824e0d5405f907105aa0a6414883451ab2382c70c899506a61b2c3ab80310186387471586350476199c3c48695128a389c23c81bd01a61fc4132412786aa02fc83882d505323e94148815b02a2055c2cd879b024e24741028d3917a6030c36587570d6218d418887890d2a0a9c18287bf0e0e09dc08385a50f3e33cc3f190df038e1cfc36941278f360d5405f907105aa0a446b3812702531d5c31a4127817e0d5416a879b1ad6056c0a881570f061e24838829712860c0c13a82991f4a166c51a80230c6e251430286010a5e10744a686b10f7e04a4093873d0082437c0e385270da601fc15482430bba2cb23cdc0bf06aa41c416a82990422081c6d78353006238fc3ab86350f120a444a2882108f2030c15383050e2b1e6c13b42d586aa02fc838859b146a1c5416a86350c6614d45318a650422081c64d8a3c94cb0b5431a8355017e1c54838859b0c6614d451a8a65182e28f2532c0bf06aa41c438a859b05aa298c31a86330a6a28d41028c1f1479298e16a863506aa02fc38a90710b3618cc29a8a35022e28f609b8edc85ab))) (q (q (ReplayFast.packedGroup 6 0x1e60ad88e280c7070c13840098cb60d54004869d04dd00e61aa826e806b0d544f8400980120a3c28684fd028a11c40028ecf00120a445b1850b09fa1d6c01a80390a1212cc2538cdd0e46084c08b8f130eca449c206835506d500d60048471000a3b3c1478291151d00260048cb709fa02942868cd100f2045c0a28ecd18e202fc01c8cc10552059423880051d9e336c1ab829904221624355803505f23bac3fd879f0fc61e9403185fb1dfe30e205fc4750b5616a46748ce30b2a16b2031cc7100ae001425984a7030a060c1278199122e33a423085f519c500d635582a9213a40d46748c390b56093c02b88390bf607ea004c0a500123b3403c8116801300240b084b3096a00e415c850909fa11c40028ecf014a1054286850b017e049c094829905521d6c01a8229198630141f28b7916fa0e740da86d4806b11c40028ecf1846018c5be836516f500260b084b3096a00e415c850909fa11c40028ecf014a105428584a703ae0a643ad90e502521184004821104521d1c01a4161814a1552094cc1d045232e2093ccb50452306a05fcc6d04523042052c0a50a1a142c18740a5827a02fc08b8cdd007211c40028ecf024e19ec0948cdb1982311c65b8ce318160e7408380a5060629fa094c2130149049e758829e817f011c0b38ecd013631bc81a8563167212aa052ccdd007211c40028ecf096612d465c8b63198632d4666859f0e723ac41ae8977180a2a2415c8c6d073a0aa4539403983aa0d441344005807200140ea80be800b001401c812710ba076c0ee81c514ea05840524127852a00e6002803910b902fe42e8004807300142388e470962129c0c0803903b2075c1e0845f04dd01e60b18cd1042a307a01cc0bf000a013c2388e4702ce142423b84fd02f6020c01c81ef075a01fc209809b004900e6002808302f6060403c874308e21684286847509663fd401c85ef0bda16b40948a5b17ae049c18c831b0f2222ac5c8417b817e058600280790e8612c4259808302c241440bd881a830302fc03c874308e20014723816708ea12c42598355010607040b08180838300140e08355010607a425a80ed00f2013c2388e470b42059c23a8477094e02941ff809b004a1d4403f80390bda16b45eb81270e8e32ac6238c0b15fa041c4be41c186aa0702108cc2d045233aa0e0c4b3000a02fc03c8743009e11c472381670a1211d423b84b109fa020c09481ef075a01fc012809b08260606828868702f71a142df4129800a07a425984b5017e0a3c15c829900f217b40b08bd7121204a430c87471a3e2782094c181195502fe03c8471000a391c25884a7038607240e38a7507820ff405280bf0532018c614407980f204a401cc00508e23fd414b85a108ea0a6442e8161052217b40ec80830b5a049c0bd8039195505ee10f8180825301e4002804f08e2391c0b38299042101e600280790252077442e4129800a013c03c84711c8e059c42e8295038101e60948079042d029605f80a5195101e60948471000a143427e828f160e01e20b0c4b108e2129c0028b1d10ba020c2ef881a80f304a403c827d000a296c87f800514b63374493407982520a3c25a800508e209047fa8eb5075611dc23a82871c8e16841c881670a1612cc42e81991e0607242f685710bbe07642fd853103d201e4041881b0b5a3d0c0938afd02c20d345ea41618ffe1e3a041c471022e249c1bf808280f311c46208cb318ce30043ef816100a600ac03c8a9f14f2240c54c87a90d861af42af817b14dd07a60f48c96848304a410bc28f000a013c2388e4702ce08460e0885c83d332e4238821f04220dfc66041c18a1a11dc27e84a7028a1b1c1ff8751004904a60948253000a013c2388e4702ce11dc25984a710ba070449380bf0302087c65c8cb5183e0ffc04d8cc9004a19e408087510bda07244f082a918d90706002829f019612cc42e812904a6013c2388e4706c611dc25884b5094e0dfc1fe8083022e206c2ef83c10ea2071c00d82b90b7e3a9c0f482110d0a07041548cb5043a306a108ccb9043a30720f4cc11043a31b20e0c9e104c225e44ed89d502b62e6c4ef4181800a2174129804f08e2391c2d0816708ea11dc25984a7198232dc49380bf18520ffc04d802502021d442f681c90b5a31c457e8a8a825300142858471096212cc25a84fd094e060442e8f0303822c740da81c30eb6330465b8a8d057204a463841c1800a060442e8199072211c46598c97192a32ac355837f0106045c40d85a30bbe329c385857f0bae220c36241818a1613f430a875b08e2001472385a1096212cc253885d1e0600e40da8b39078211741aa8b4a806b30b460d8c27006a3042094c2a9171100e6002885d0c2a013c2388e470b42059c23a84770966129c49380bf182e0ffc04d8ca3004a04043a885ed039216b455a8523195d00d6154870b1711002625984a70e46330c66c8cb9199a307c63683e50e1606ac58b4005800a0a3c14c82950962129c01c81b5077e2d1c01c84a70962001414a8299051e06d41df81d709661c8c01a8129001208a410a8cc319b232e4666811707ca1c2c7668b17035631b2004c005052a0a641478039036a0024668818102c63b3408b41b58b2a24e20c0c005052a33041478cb718e20aa425984b505720a6425884a7077e1c8c5468ce303ae245c5824129800a) (ReplayFast.packedGroup 6 0xa3c06383a90289031e01882870c4a1d541c480cd0eda1dfc3ac8785051e166c1a981510622051406386c702e626ac1f3ca9507cb2af459a807d158106560ca80a52256261a1ebc7771dd222e43018fe4850f0e241eb885d009e00c4202828f0512166c0b686c702b6222c0a881450a4e031c1ef828717261ddc19f417b928605ec50785e487bf0a040c687cd0c461bdc37f878e87af0e24147803106aa0f5c29986c711162c7c38d897887af14ac421438987120efe0a881ea87130f5c1c48607006214cc1aa8b11077d0f5e1848494877f43d40b181348753144c283850d0a060c1c51d439589d614d43f5438986aa271c275838181362444586831286d7288452c436783fe198c83c435da06e1b4405d435b9dc6233a174c2e9083d0d660f08268829b059c37981310e9a241c540814d0522183425786ce80eb1a8c137405380a601d21abc1c90be10af607f82bc869b1a8c38f90888437094c10d89c7161a13ac1a0c09b0627050441743018602291a181c09b0fa21ccc649430182b605444008a3e8437086c48742e3895a123215cc39f0f55083604f809704190ab617a8aaf21ca0a8a145c6030e8109c67f2833082cb059c0b589c6821b071c5fe40a982161d0c50289d502ca27fc0868a0905164474426884f1046216c7a7827112f214bc15c812708023a547c38fb705c602a43a38be709b627f2138c9d520860ae409341658a661d0c15a8271029e05944f4876f14120a2c2b9840084e3281415a898d00fa36fa0b2c319021504363b782b482172754085814f0b8e2632085ca05060228242478979098a42bc4278f4f109a3abc236851d0a6e275409380eb04e2032c276810d08fe042c35d82bf02ca0d8c03889a7111a27f41ca82ad107909c650283011412123c4bc84c5215e213479582b504e21d2c30c876f140d09c6504848f12f20ad437986bb04e21dbc1798f0305463b3c4df826f05da4062138ca09091e25e435f86bb060627a44ea812701d61314857884f1e9e213415a89a702ca224c08683ef0ede281c13886810e8a0c4c299888b147240641bf8e4e86273cac41189ff1b1613ca181c48f12f20ad4396876f0d02281a180ca050a3a1d0c29b89d50516133c18089e9223a0e0c425884d109e1aec360882310b63d3c4bc852f101e124c7648401024e0d8c4fe80a91f0e3edc4d7839f09de331c1f483ff13fd0c0609582b50e7628144ea8543223a213c42d82b9024e057474a90430d7625e440a84710a5e114425684af01423d0a17fc5331ee10ad63ce8a0d056a3f4446f42d9940e09e416c8a0d05fe27543778127059203ac3978535140a0c0c4bc8519104a27f4180840101523a3c3e7884d109e01c4411885b1e9e3e1c74a88ef0b821aec23d875b0c2a2ed421b840307d627fa180ca050e5e0c0c4bc8127059203ac26b80cb20ad0bfe13c82d9141a1cbc50288d306023dd439889e9060625e417f80cb10de1aec298856903f60c4a17fcf7513d21b1c4df81f905fd0c4e4df82ff83ea0bfa181c5350ad50c065028705140e0b645068d8b04f21cbc29a8f7513d2057409286fb01fe028443e90c501fa3fc216cc7050b890b5650482b9829e05644c6807d14090ad663b89d48517282c54d8a0484f31c143cc427792c21e5213ac041180501ce0398a1a84e714d43ad4241929606d410982251ba1061646181850621089e0a08edd1df60f5a111ccdf12ae08941058d1280e726e4039812684331a9c34e8300842f3e9476a418385ea060a10aca0906362932108c22707c622bc6f441e995962e220e0cbbd0382348434e86a312ca39da0e0c9471a522bec67c41b59a2a252a0cdcd511b1232846c341858e761e4a0c1c0dd05450606042915e82f734bc69882051a5905966d0812682c7066c10c821d0446313a0b0c6bb02531b044964127825225c409380bf130504a6093898312d605441a18968824f0584093816112d604a44b7831f12d505864b4816112e21dcc4bf877912f505864688968825325cc192896c824f05444b840e980ba009205fc0bf1261036e27482e90dee1b6c07b8aaf04fa22245f781c721bd02fe0a7832d12d50296052912d1315029619d913480f301e406d88f7014a02fc1ab80e911d6123c4bc8e8f06820cec42688c7119a3abc5548f6881d3029403e807881b7029403c80db00fa23aa06dc079014a0d5c1ad80db119a1d9c478851d01be1dbc46e88e70a36185c22483e681b7029406d832111a9036e0ab80bf817e23dc06d88f101d21db446a40e9814a051c1c0807881b7036c46380bf11ee01e405288b309a2051c2a3853708de0d64857884b107623ac3b9815c81b7036c46a80a501d20c8446640e9817e3dd447b40db817e23dc03c80a511661344237835b0eda23c428e90af1096120407440bf91820d0c052c8b7014a23dc05f88c101b60c7c46640db91820c944b988c6814b22dc0a880a511a902fe0a888d4814b0cb4460407991c6029403c88d5017e0cbc47b40bf817e23ac3b888e2817f238c05f892f11cd02fe06d86ef118e02fc47b807911aa238c0a988b7064203a67ba88cc81b7238c052807911aa049c478812911660b3c1ab84c912f2135c47188ad08de0d6429e80e9056a154c252907f11ba1e9c2e480db11b104a60ac88e2824f238c05f876b11ed02fe471807911aa0cbc052c153116d)) (q (ReplayFast.packedGroup 6 0x43f46f3417980e23a040cc81790b5200bc2a881ef1cee1f9c768884907220a5c2ea857f1d0d07d60d281bf1c0a246474041b3808204340e3856102ed06160fa82571c1621547274115896a12cc3a68fca81cb165c14c813d004641c430387571f6601e4072811505261e2455285171da9045614c813d0b0903ce34d8171081d039614c813d20e2181c3ab8fb30d36165c31b816321ea1224243895f026901e609e829920e2181c3ab8fb30d2a1a6c2cb8637125e058c87a80230d7614cc0fd9037025e0f7c2f3882d009a12243c9838715461c5c08a87930196057479988a080e725e4437844e8013002431280310c0e188429a8139187a3b74039826f040501ce25886011276001423240098c4a181430086070c42180c2b4853500f214fc039813d01ca04e4438800500123b1c2a640e581ca14d430186010c0a01e4039877d0a7e189401886070c423f541bf8ec709c204e41138af70962080c1ac83ba81cb14d409c86050c0e180c079884518ae3b7203cc6050c0201e480886250062181c301853515b63efc1bf8139044e1134258800504060ee41dd81e50d3101e631280310c0a18843018adb088e338403c86250c4200c456d84470a6a04e43038edd001213d203cc0790c4a188430186050ac600c43038adb088e14d409c8a5501e6082c08b40798c4a1884301860500622b6c2238ce080e710c42168139085101166a18d9e800316a400085d4803306cc0398045125e0e04299801921fe2b74138401985021a9c0c886a308b60e0429981b3015a1a444978073008a0e4c4aa80cf030a00641e68459024a053c1ca8841073e088a00cc04500e606cc497828104d21a4435186a7070202bc299820f015a0e4c4aa80cf0a8a049400c887f210a34340c8845b04460e7c072825303da0afc1f9824100f20dba072c2b513fa1d44072874886df26f44f586470ea21d244fd80e596ea2d341b7853880f30114039892f0502094c35186a707020e4c4aa81b310fe064422d8223073e09a468681ed057e0fcc6dc80790d2209042d281990cce0c540728a1313922904245864303ea25e45b88e2c81cb0c541c98955050206cc43f86a300e609a468681ed057e1a9c0c8845b04460e7c1298f8512f204f4072839487e728b45008185142227bc2458315114d0e4e14086a703221a8c22d869104820e040398269125e0114059841b072628c44e28a010492093c0c289ef062a38b46fa870b039638721c0c2810d4e1a440d98011001e0e0427c8fc5048206444aa8433083609444e24381836601cc14086a70d46012401e83bd070243fc22d819104460e7c1cac9c113d60c7c4fe438180e606cc497804515ba1e4c1aec1410ae50a060d98141008a01cc0d9892f072a1fdc138c5730f25070604d882e836724bc0c1c6b500e601140c1909d03f240d424a80a3036609cc3c941b3930209c20c1c1830d6a13ac81b8073181e01140d98309060e2b743c98b25096604fc28a41b39ede3a8478b87928307011403986b509d6303c09781450a6a1e4c7d29037129a34647d28b25097a1304151835904d2078c81b86a704321b4422b897908720bc40ae887d1dfe0d742b1800b1dc2070418d8a19144e1114521407380e60d542754143902613e2039c4e300e60e02067c2b1079a02f2039c35118a101160228073019e271c1408f130d5101ce067807318a1033e3c380ce825f140c286812b1209033e275878904d21a8c3b7877b0d6a0bcc0c1829d054622ec3078c0f0d6a04dc0ae813f025e39bc0678ba4808b10dc022821909d50116353804480e70bbc1798268808b271c5868911013601cc39082a3008a04ec0a18b7717c20c2414e4073827a271c586841f05420e5414082a30ede183c6b688fd1222304c17782f305ea0fcc8158bf300e60ca40d9831b13c906ce0d989a285030a042f5845d05de09a222ec5eb21fa0e044e3441f938e026c20f42818bd60a0487e8c5085031e2414086a309d50a062f085eb02ee012c26e845d10ba0a0222ec5eb04d103a601e809701d1115e256901287e7026c09c8c9307e63bd222ace611c82081470f44538d1a254411482131ab910d647a8828883f2c3448888128827097c229440d8a1e1f421f7cc37043e30ea1f5c6a108d10fa610f82131b510d6e4e38a2f21f643f42cf81ea85170814689427f9b5a08146d8427d9c9e3a043388e8483d710d40f5881908c61cda0f5c81d043e081471c4101843e082471381bd1c39020e08081eb051e0d5404185a1009e1e0c3bb8591026e04f41858a2f146a0a2c1ad410186aa24dc0f580d9009e16842c8828f10ba0bac1aa80831d9e391c0b387830f1a1e243bb868506fe402c51a80bd026e0c2c26f835b14520094359810107c907461c4829102da0fac1f48e47009e217476785330d8e131c13e827f0bda117c44b807f03a20f021f5c28f07110fa61c48291018e0d5413e90ff05010f7e2998acc8753391c140c6fd12f102960ad80c707121dfc3b6853505223a845148457014a293a063c0c70272031c1c4803105220a3c85083a9098e0e2401880c7171e42841d4827f0502011c2cd801502b6063431283de87530e2406383a907d215a438685f715ea21c21f4c0c70712166c1d48ee907d229542fb8b1111850fa601880ad0a0a07f41888af487531ddc143c151067d031e14387590712) (ReplayFast.packedGroup 6 0x24c0008d27006a393c02880170fde1fb443387ad0f6e1b243e280b71d020e4420c83ea800300b40b38035003628bc01f80e9008200047f1814f1251000601a863b005a010c0ef827d1d0200ec702803f1c9e006c7148231145e005c1c883ad0001010e01d8e05007e017401a8e4f003638a41188a2f005a010400b863b191a31ac1c883ad1d0209f4000ce770b0200041ec83dc807700b40b38035003628bc01f80e90082334466981c70c4e1c3c273803a807f00d400d8a2f005a0104727801719a2334c01f8e05038e189c38785f300c2040c1c883ad1d02399473b8581219221a440181b306b60a9416b403f9b4a393c7148231002e00b42d582350fc21f9c4d090e50fd221240ed8e8103ee39943648b371d0d00ee07885ba803700b401a8e4f0c764394740827d0b4a00ec0ed81c71cca381400d8e870d92218c430873e803700b402090e51d02076c73281c71c0a00fc6d2805d00360a64148812d127d00fe11b85a5002e00b432087e10fce21843fa8849100e1fb43648e87053236d41488e5f0552030c3af827b0aba192c1918264807700d401680411c9e005c0bb85630076369411e89a08077017400d8921026607ea01bc1d70341005e01b81991c9e00fc00b81b11a4d005e016803f008e393c01d8da50332059c31d80430c4e023470281a71d020edc73d80171161010e0218e65023e0664016803f008e017c7278cd119a6013474081a70b763812026c199005a43f401f40439c9e06640de81bb03463a040268d26807f393c0cc803f1a4e010c73281bd03463a04026d0eb1c09010e016829703320a5442e86fd17bd00fe7278a2f033200b431d81bb037e06947328e811c0a16542d986df02ee097434f800b21b60b6c7f282b48077066401d8d27007e07d4727403f8076349c0cc803f1e0a38140d48e6506a209aa01fc03b1a4e00b47408953035a381476682891c520c2c70d8247137900ee016803b03320104490814f1d7d00ee016803703320104490805d0116139c6688cd31c9e28bc00d80f10b7638140d390e51d0100de0cc81a08067324c1848302805b015c016820d09d6271c6688cd3062500b601a802d1a4e00cc01b835506b100de02b802d1a4e13ac4e3803d041a334466981428067015c6f38e65006606bc0db819d1c9e3a047828e048067015c0168d271cca01746f38cd119a600cc6da80370076027c01f804d0b16057c743857b0b1a39dc1d88ff500863f9c04584850906006c07881e50b5e13ac09c890c809b00b4693805703a638146f387d510c23c0201fc03b1bce00cc6da803700ae00b4693805d1cf618ec74089dd0b06169445187db0fba0a8c3e188490baa0e441cc8e77008616741be8fe7003611e408180c101a100ee6f380331b6a00dc3168057005a349c73d863b0d6a00f407480c100d23a044ee85830b4a228c3ed87dd05461f0c42485d507220e647f18e77020616741be847901a100ce732802d1a4e00ec740804d0faa01a40168d27007e015c02e863b03a6006c70280c1018a397c15480751c9e05fc3f080330fea156203ac05d007e006c0f280d7010d013601d8e81005a349c01f805700ba218403481d30036381401f8e6500ae01341498e5f01ae156c49081e51c9d01a64e3835503ca09a2026c05d1b762cfc034403b80ae00b46938e7b1bce18ec2e085830b4a19bc01987dd1092174c2ea8737009a3a1a019c03f1bce057c019803b1b0e39dc04b80b10a6604ec06e83f71082404443f4069803603a435a404d87220e640268e76805b086c72780570c7633446698095005a027c81a9037056204c452e80751cca078c034826880eb01d40938107027e36d203ac15500e900b66f380571e0a38140cf802d1c521ad4029806d1cca078c0d040538486014c58940959bce00b473d863b1d0227742c185a503720e7c840406d820e04f46da405780ae086c72740578c7601b4693835500ae36941348095033207340f28e7b13ba381432685fb0bfe089a04ac06d1a4e015c6d28de7181209a47408199039a160c70281cb169e0de404a41cb8332369470280571bce0ffc04ac8bf1ced01b603883551a4e369402b8cd119a601b413483410332379c0168da500a2015c71481cb07b2025420c841b1cf61a9c1ff84691cee0e442c683a4812b092404a81991bce00b402881ce839736947148249012a06646f3802d00a2072c0e7c281016e38143dd81cf0fb2228c74041cb8832106c4ac86a71cf501b61348159024e094409e91151b6a041c73281e303963a042d88e0480af379c27586b500da015a0d0c35504d101b601a84ea80af05ac6d28d87012618ec73d841b00da349c02b8e8113ba0c3473b8043034239940db82711c0a073400b89ac8343010c6688cd303c2017c00b89ad034238142dd83af0e1d015e0368d271b4a361c73d841b0066024c3eb8e0500ae09c4127819d016e39943dc87b3057e39dc1f080aa857f0ec41a6406d9b4a39ec20d8d87012618ec15f8e8106de164c03683910d462cec702819f04e10dbe6c38e7b1cee10444a383e11d4a2872036ce7b19a2334c2c9836f0332067c70286a300d90dbe6d2841b0c76334466982711c0a073c4d4806c857f160c2d2866f03720e7c213428180ae093c3de427180ae093c57742579d0200bc73b83ff02f22172113d04d1c5106c60df81b11d02)))) (q (q (ReplayFast.packedGroup 6 0xb63bb876f0cae00b401990b9006a00dc01e81bf193900f601e81a50d16380a01ec68b1a4900de6fd8d170d162c02019c02d0cae194c00787750ed21a2c34787630066393401b8dfb035a06ac68b8e3f0082017c08d8d80806f194c32b80331c9a367c32290d3045e005401b8289048a382c76a8662806700cc0df81a7006e0964505810b007a2f7405a403d9b32191467b40379392059c4e689cf0b9e01644e0898704ea21f40a7812501f212bc25f88a9078100ce6d18239139a26fc4e489cf059a01641a48987029e2f7417b402d8cae193c00787750ed21d8c01990b9017a00b48808a81006e268201dc23f1bf500de4d3831f134900b605e8a2f0a9e269c4d0812b061e053c4808b99005900d602e887f017628ba019c9a7136a26c44d089b700b226145ee802d864a268a007c00f005a1ddc134402d805a13aa00dc543195a1d92007c01b001e00b64e3809b0a860064488903721fe07f475d876f0ac615bc0978d73129a1b92007c01b003200d4133800f003606643ba875d0cce000c34887690ede2d2c35181b50322116c2fe85a50022088c1cf866910c62164325864908362554686824d0239004600185fd0332073443f89550c9a0472007c01b0eea195c0168ad307b600cc13380190022003c42387690ede2d2c3518433007a000c6918948806b150c04d904d206e3aec09785630ade25343b787690dc900ce01686570036271c04d80331e8612f481b8f268067195c0ff83d3097a0d9a016c01b012e195c20c81990eba199c001802d206a06d44e385fd0d4e1a8c0c8845b0b4a192443988670cd20e441cf8223007a39c402e814f011100b604b86570e7600b488c80b102560dd2016c5431502241c08a90370065006e27586b5206e1a44353801b086210b4254903480371dd43b7876903061ad481b8543003602f481a8eff02621cec4a6890a80371dd43b7876903061ad481b81990a86006c00ec1fb092a07e448580a31299006e00e84eb0eea08643b787690d4e1a440c186b5206e150c33380030e762e8c097894d12162a940fe8015032e066c499821080070004497800100061dac00d802d006a273c1958153133900b600d802d000227341958934806b006c0008159024e0b3c88a815302c219d47518998803700040018159024e1dac0ad802d141226fc505801b0d761d2c44e885b1d2a27540a9898d066e3dd44f4401b800204a474340038002006c001402d8002056c3b882b50037006c49883848037054c000400382b60ad2000c00306aa055c727812700361e243bf87730002097c51f8a4b1492134401740018006006c3b987890e0a0d4c732834500023a140168fc70d9a36940be8e04805b006c382800306a639940ab812706aa393c1a289c7145e04f46da81071a4e43943138e811c0a16a415587c70e7d006e00d800302a2009e4e689c900fa261a00dc00306aa393c0008e85047208b46d28fc71c51005e09380bf029e267a001c0170006393c6688cd30036053c0938027137e2724268802d13a200bc8a683230caa26f2017c7270dd900b60008e851c9e09844e5868f1cf6053c09389c909a205943b186530ed2195c8a689c506961c2421f843b1cca26f44e089c3120e0a3437c85330a75009e0018e4f002e006c0a7812704aa0bb415a8a050ed213445058709015225cc4f4401b931a09544c34017828e05740018e4f002e006c01382b50ede0b52013c25518c20d2c4dd82e71cc9006e17689cb04c226fa00bc14702ba0a941998327021627a416a88371415001e34780fc8007000450f8e848003000c016800103860682000ce4f0476000473d8e4f0ce6000c00b802d0c76001a001c0011cf6005c016863b1c0a000c7278673046e006c0138d270b0e34fc3f287e7106221241a58e6503ba3a043548179073e20ac2d890c907b20ef41b6857f00e5009e70280031c9e08dc0008e7b0ce600b431d90e50d52272a00dc02d10ba39dc0008e7b0006393c33980170c7626cc354887521ca05dc693802707362392001c1a10036349c0008e7b002e00b40ec8e811d260e7c0178da50c9a09c42ab800310d500be0008e7b0036349c01681d91d020e7c0178d87049a2a72017c02d0036349c0008e7b03b23a4c740802f1cee16840ea8e65002e33446698a97190e01b4714812700a603740158db4803700dc0164007934230fc4e54001806a393c0008e65002e006c003834b134d001e000801b006a393c016863b000e00ec0e48e05046e26fa01dc2b504fa281c3ba876f0ed228145048a0b099e1cdc1c180a9113227a2003c0351c9e00041a58e648003000469380351c9e005c016863b007607740e28e8104fa381401782370b0e39dc3f087e50f661f043d7825702f2361c1ec8295005201dc0558db50722001c767847901a500ee00b80351c9e08ec4d0401b8076006c1a98e6502a2055c1a280011a4e00d47278017024e34fc0838e051b6a13dc49b403b8036056c1a98e6502ae00046938035005a059c31d8cd119a6199c13e8595024e041c6da804b053204dc09f813d02ee28bc06c80e7051e072404f88fb086a0acc206889700ca0eac1d9888d0bbe13fa00dc0351c9e056c11d83531cca055c1a280011a4e005c016863b1b4a049c0838db500960a6409e8e871b0e006c132827d0b2a05dc14781c91cbe0acc6a48e048037) (q (ReplayFast.packedGroup 6 0x1e3c02c8605091e04dc29280430089014600e80c7003601341758151007600c429987730eee0f5c45c8ee920a22e4c02c86030c0a209c09b876505f60a7c1e384bd00a63c541fe842d15a2110403082a708a9006e02682eb02a200ec00e80310a66014406387730eee0f5c45c8ee920a22e4c301860500361d9402c84bd026e0a7c1e380531e2a0ff42e1842d08822b1c1b988d680a301341758151007605cc0cc801d0b36059c0188533018e0144363829f163e1b2c02e87050f121c5c38c8ee900da149c3e6833e80db14cc1ec8409080604e42a6806d17f6310c66a8cc303e63332036cc4500da0f5202ec6cb0d8e2c7c3c7869b00b901b666789631989017636380cf0329014601d801d006214cc09e813700b21e2402840599dd241443018605146a024428a4051827a039c065805702a2055c00e80310a661e3c26586850d3625e428c8e8f109a3abc23f8363081e03cc1e680bd0329013600e803b0b3600c429990a1129e217486f815702a21b1c6bb8b1f06a6031c34d87a100a61e3c38c8045045e2452022c73d024d010e021805d1ac100ee1df8355003a00c458f86c701ca0d4c063829c803b0d5400e90ff003a04f401d8077000636ac1048dae8077054401d804500b20134001805100da18640a8830113321dcc19d8a4a80db05440018051133a01f419d8a4d0ee62942035ce1d041238fa028c9f50c3227e2026c35300a2011402c804d020e055c093404d82ae021c0938157138e189c872804d0ee601ac5a2913f082d01364e3862721ca014402682c903d60a441598061063201b2026c99b13ee0c6458a403b86a600740228059009a1ddc3c4815702a204f4039803b00a201d403b8107010e4394313806b07ca0acc14881eb16862ee41a18ad4810f021c1458d1a810f084c10f8d0e80ef0fa413f407594be1efc03e831914c100ee039801d027a1e243bb804d06a6016403a8daf1c7e05440ab8077020e345c31381510076009a03bca5f00fa0daa03ac00300b2011400e8353009a1ddc3c4815100e601d4493813d028204e40b2820907ca44ec03b8e2b0476009a03bc0470d16182408080ef122a3a340ba85790c7e063203ad1050a8201dc05e807480ef43bc03589bc80eb0fbc6194073a1fe0072036c1e9149a01f41648a60803b0d4c00e406b863201ac51b833b16c901ae19c8337140500761aa8a2f09d60074615406196d601f4561405f94da0cd200ec35509d605cc0a88a2f01aa0594022805900be1ddc3c483e500c213ec297813f003a074414f406183f200542938905051e12ec562405f945e07e400a9035213a1f4402f806117e101a605c800080c310dc2758173145e1f440b28533082a149c1b180cb01ce3bc44bc405f800224cc4b340018002017c5858d8280bf08a447c40018002395c10e8d8e808b011424a804506aa017c27580650a0e04ba02fd0ff0089013609e835307120a6a022c78306a60d540b285350eda1dfc4e38927145e0334023813900be09cc1488045009a44ec1598f7d0c36061c476886d004a198404e861280bf0d544e380cd02ea0d4c0b2804d0ad9016602f8059147e015c3b9876d17ea1b6430c800280bf017c1aa87f680bf017c382849521fe07e4051806500b201843c7406584e614d485f406182a2427424a8fe515a1017e02f817305d6059c382805900c205445688a2922761db437f8ed9004a02b45ca8b3315ce0c64000406186aa28ba02fc05904da30ac1a9835a80a3014410982051c8900763e8801c80b31ddc02bc1511451014e774860311721dcc3b282e314650146704821f1c4101363bf804d0b720142026c783138e1dfc026835700a3054402280a5056501363bf804d097e12f42de82bb008901363bf8fe9008b1db40a883e680870514293851100fe2fa201ec3bf007900fe1e88ff8807b00dc3aa8011161e09bc01e4037802209bc4e340118c56004401b8190802318ac4e386a308b600443488240802318ec31589c704d200440cc80190dc21dec33383d90e861d4c24e803f0afa17f430f885f0cd100fe2e089c70d6a09a40cc83d9000600fc11188e9008a0fdc02140458d6a083c205403f938e09a435a835910fe07344898955083600fc5ab8b5116920b3c0c08a6a807f09241278df6802318ac35a80190dc202bc4e386670722400434886a316de090422d839f0732088c008803f008738c41058dec807f08941098dc8807b41c41018d06806f18ac35389c680670e3c261806b0b7d00b62b685390f2500a60198fc70cce150c007864f0ca6195c01681990eee1a2c347876300663c4c0148003006e08846c14037801e3c4c001803f007a35446988d85006e19040ed87e719e621243d8403f801e3c4c00181c5044200de69880371af900f611080028053000c64d8e4d1c9635ac1f180291b3e00f46fd86450572345a01ec24b138614cc09a4029800615f46b58e4b191600d46fd8d1700520522019c68f0d161dbc3bb87690cae003c3ba8003145e011c0198e4d1c9600f44198035007637ec4298d16807b382c6cf8245139a26fc4e489cf170600f2019c7630ede1ddc3b48775006601141888239139a26fc4e489cf007b2d6c02c8bdd130d00de11c834b137d00ce32b8003006a00cc1048d108067195c517868b001e011c419868f000608247138df51c4a08cc09e85b11b55) (ReplayFast.packedGroup 6 0x172c3c9828905221522019c03710ba176c49783ff0812020c2d0803502ce1aa40ea81c316723be476784910a0a142c02480ad102a1b8407380850ec216fc01984bf0081021600084071b2a1e4c344848f0a9216fc1c390028087141428581c0806b020c282850b080e07040008037110e21742d08167010610241ff892f010a010c35480350b7200b2021c0010bb600b201ac001010a00dc443885d0b42059c041840907ee0ffc024892f0d5200b43b1838b0f261cd43a9803505ba2d6c15a4035800221740b381ef075e00d476780a7101e010c0ae4085806e221c42e85a102ce020c4978cdd03861a440008b75005900de00080830a0a142c204840700321674357841f010a070424180372006139437240858002102404185050a16101c49781c1006e021424780010f26003c39d843c810b02b4000840904d2006480185ed080e0124041850b0a0a07042ce86af006e1b9417983ff0ea224bc04683a7010a024409e862c81230004012815d0d2618bc610408d8ea23aac1e081ed004a038c07d83c28107000420483f707fe0124203844d010612c423b847101122444107816b013600641348025200601fc847408988e20014767408380020fdc2038adb0a2901de000833080eb112488490990a3501b600087430cfe18ec217406997320a2415e405d8d0a017202bc06d00d2015a029c6350636014a034c069125e285202bc069142a01d40448057142e020c044407580ea01a45ec808900ee020c5ed40698126023404880970ece0224034809d0582049a04ec127012e022404887711426098404e831b1431027604484d1069e202c79d90af1431025e04b80010122150c333815300da045432a879880db0224034806d064a2cf204bc093131d01a603489d6812b2a0439d81250a860454737409380d2275c193808880d301a4048c075143502360a7898e81171c9c18d868080eb01d4044c00113f9020e04180011e661dbc1af408781ba036a041c76f14360ca44eb407780ae286c03ac32d1381015e3b48a190e0a1da403b8a1300ae01d432b8f43095a1b9c4eb911d109e216c1618bbf09a61aec40a897880ef01f4509407580020b1c3cc405780ae263a02cc6c100e9015e000805900ae1d0c382879280eb133c28e8659068e2d8202cc05700b2275c034c06d00d101ce000879880db000417c839480d33dd44f5406180023f943cc88e100bb1a44014405994262efc35d86c1063a27ac4bc873b024a1514238852f08a21d3a02bc153131d014e30e800280a300040ae82b51412135416c80a90ed2282a00dc01b009b0a8438e829a808b000439d87350f25010e09280f880831494064403b88a61a9c5174031895e1304367401d8226051200dc0e505390006000838906a60d5414d829d027a0394275400186aa010c000859502ee0134177878b0e320112000c051009a010c02980010f1221744ad878b0076006c2068f6f08290006020805300a2010c02682ef0f1200041b8863900ae22d40188051009a0bbc3c5803b12462ac400e405780860144020804d05de1e240008c0706e10006018804100a6010c026885d0f1621e44ae80008083014c0288043009a0bbc42e80cd02ce010486f85610b36167c574878b0ee61e2401d801b081a3dbc14f82e5082a0464086812b124222a407c90bd00ae0b14093405793c2052c209405380a2010c8804051809a1e2c00d87731e6e0a1a026c15b009a010c066801b00a200ec78b878e80a30d4c02190fb0b3e159487e80472142006c026885d019a05440ab813d17a21a0c028805306aa26d402b81eb05a613e403e805914a5015e5c288351369014e5558a3f00fa2c8a028c04321f6159442e859f17a2033400d813d0d060504095815702a20d4c87e8047214201341aa878f0a861cec5c184f900a6015c51f80df00a1015e12f8e6b192e2dda029c01b0086033487d856510ba167c5e8813d0d06055c02b405193c225f45758aed20862b82026c35302b60144021801b008a05dc026835500a501360268f3680b30b4c06f82c9154d015e168812680a7056c3bb804300a201140bb85950b36014c0ab8151031e016443a90bd06e231a4046845f00ad0166021818f02b6006c3bb8051008a05dc2ca859b0ac61584029812b02a221740b386650a82126c02b83712179015e0ab8043024622a406a882f145d014e00d8141027e00ec10b405182b6006c021859f05220a6487d8216809b064c4474045808e012c01d829e8087010c0ad801a8087079c143835d0086056c01d8f170035010e0ad81510036079c19f403b85220a3c00d8355018e28bc183841d028a14cc1d4401d88ce01a200dc3550076059c00e80310036189428f80cd02a2031c3aa876d00be312c25b401b80360134175803b003a00c406380430402100c09e829f0d9601142588117000a2a4c25c878909e20bf42204045827a04e40638031008a166c282860314aa1ddc077404582720fe464983ed09760ada021c01d003601341758151033200c429980430d0a1a6c3c48045028a039402883f507a20f340b88277150e08ac067817a80a3010c00e80310a6601140a280e70d36103c42a8151010501160218789003a0144063804d05d6054401d817302ce149402b83e5030e0aca021c051003a006c02682eb02ae00ec0b98167006214cc45c8ee920a2))) (q (q (ReplayFast.packedGroup 6 0x268c045861913ce000c37980890e9a1b2c386803110f900ce026876f0053279c19689ba803f002c4e98b550099003e00588c5009a00d400c800f02a6277c88e884d109e215c795885b101a053c09382cf01460d3c00f89790a5e01fc0468b5b004b04942a2873b150225343088025095a1b8c2a540258e761f4c7a1401f84a6013436080590ff2134c3a5849713ce274c37386150cee3d0c01489e0801f002c052804c8017053c093815301fe151401a80850a3a1344005809b00be2f7437f90af109a44ec4b98049001e0064039852f01ce01fc00f842b00ae1f2c01982dd1db2009451580af008501ce01a872d1e5625e418c8520801f002c04d89730092021401a848f0ede25e464c802c801702940428035029e049c00782e11e66002c09e806117ba40d43b784d5051e00e4838400b9e66002c030c8ff0151002e24789791e660ddc42b880d09a21dbc0308bff063e04941708b99001603fc31f86f700ea1dbc5ee8f3313ea269412d8701127a14e42358fe50c763a641da86c713d901864de8c991395003e89d80a5010a00d40a7812709a2054c00c82cf01462f740538fd1015201843928fa50dda1854039800f00d2011c47640a9983227ea053c323065a3f444de40a5863600d2051c0cb01ce1f22042c153010a27cc4b98f33011902160a9804500ef0c7c4e4407585c2441a01ac07514a200d419689ce80eb00d44e78075064a279203ac035139e0c7c7ba89f880cf1aec028880f12f21b046e1899c80bb0cf4008402f82a625e40ac8127003200dc017899f06361baa017c037005e3dd44c4803b864a261a017c03713160c7c4c3401b89b20f2c3a18529125e14fc30c831b00062b8c092898b130e00e40c240198032028c4fb4019810a293c7ba89e30032013c0a98327133500660278067148201d4526851d0076006c523804f00ee13441bb884d10ae3cac40682cb136a028c4fb805d149e00bc78c86150d76079c00c40a3975a013a03bc0750076006c523804f024e02fc527814f1336017419089f680bb017444c4075809e2f9400d8a47009e1da4527832f065202944cd401b809e006c033c06713c5006e02782610cce006c52080a713ee0c54190899b024a028c03b8bdd0a6a1cbc31d8fc7007201d464d8e0b144a2e04182803d146238ec148844308423f0c3ad40a78cce3dd400d40a59ee6278a051c66700e502165fb804e80cf0c944e64015810a010a005c1690016005403380f8813f0c6c632400180020b52031c00100c5027600082ec8137000415a409980020b6204bc0010151024e000810a8123000413c408f80021fca044c001085d021600088da8107000451c407f8002100203cc001179d01de00086fa80cb000456d405f8002234a028c00102b9013e0008a08809b00044ea4049800227a2022c0011409010e00089fe806f00044c640358002282a019c001134d00b60008a06804700043c8401b80021e5a008c001137d003600685030a1a141c2898023005a10243118011026a41c2008c02d0c4616641fe801110ba006c2f588870cba017c34286dd0ace3b3c1c38ef9038e16fa00dc001005a18ac00d892f0f2500b6000802300360034289892f005a34f4275845f0b42013c1be8f7b091e1e4a011c00d0272000434e803300190046011869d0002059c0b5801102da006c00685130a22141c286892f0d6a1e4c378804c8037006c34e800100360034016803393e234f2016c1390019006e3b4800d0046006c42e803309d6271c1ff802d0c9e1dbc354910b06da242c00c40338046006c42e800d0812188c01690708047059420480228037003428985110a0e1434281801b0c46193c30989050256003200dc00d0a26141c2868503003618a42d08135138d006e006802d0036012404c803316e600d401b8285061500de0928076806b0b742bc863e806700342a585130ec900b628985070a1a140c09a401b8a9600342898a2f0d0a1d92006c001125e00cc00680370b32188c31584050d3a1a1434a80230036010401a802d0f261cec3b090c30002010c0e38b750b7e0e1c7678fa500f22052021c00103de0624198814f1f4a0a3c5ad8050806b221c85f805e803724bc006803700661a7401a891b0d3a2154022830905e6006a020c00101122b6c771403b8002085201bc001006e010422f892f00660fec0448adb07e2145476784370d1e00ec247800100862b3c3c940438ec225d2020c0010066140401b8adb0112013c2d08167001a24bc2998145126600fc03280d901ce0a3c14a829901c636f41e7889700fe17b422b8aa30d721e4c5b9846b031616fa01bc0330d6a40dc4998001006627c4275400d800200cc42e800d07fa09a4275400d90ba00cc00680350d3a246c81b8932806b43d427581631dc500360008269006614042cc885d125e008c83880350222215400a800d0a2e0c24022804d00361c848398ef9083a0df201ac6950a0100ce04185050a1610241fb83ff0092101c497803702ce168442e8035008600cc2b685170a7202140ea8cdd16720234048829905221b7480187511e5e0f0422b808f097e029c02040918e46115c65f408d80021e4a042c0010a0a142c43b860914ee1e4c02fc5eb05e61ada019c92f010600dc2d0885d006a0fdc02480330b6e16d43298001173a059c282850b015a1a4c2bc805f1ae6) (ReplayFast.packedGroup 6 0x1dec36b8021094e12cc0b186cf027a0032007c0030002006400588370c0e123c4bc877b0dae008433e8007094e058c367813d06fe00360418360800f019439a853502690006000800b00061dac0a9902f067d0006000814f024e002c006805700261da404c8007059e135c001800b1ee6020400889790946127c3778e8f0f9e2784427800f0896216c40f905f074211ec452401380ae000c005809b1ee6419c0088a450016000c7b98057101200460058003010225e423682cf09ae14dc75b85191d1e212c426884f1046216c7a784250e2626bc35d800f13c204248b280cb00222762006c127002a005c09380150136002c0018add001a3dcc016809b0722002c00187350a6a371c00d80130ba22e3200dc00b00063dcc014809a802f1aec04d82cf09ae000c005800d1ee625e4833871111223cec747880914890056001800b0a6a0252009c0eb0dde14dc16784d712f2371c2368e8f0f9e2e34425884f00561ff441d885b064a0abc02d8c630aa206b478840078006002c7b9802c8003001c382899700a200041958026800f0144009807d099e1c14000800b00061cd40108f3901ba25e4747884f10b600540768f9b000e26248b480e0802b1c14000800b1e7225e4747884f10b601f42678985059a005435d83a3206626643b4899e802b01f44c2800b1e7225e428c85350006194406e802115ba3da4850837f13120a8c3568e6d0236266434d85d90c61004e03e870500a20004001800b00ae3ce40098979130a3a3c16685cf109e216c1418497203a2622009c00b00061cd4010812b0a6a019479c80dd0ca20bc44bc8e8f1096213424c88230022264400980f500f625dc0908c930b4e05bc2ba83c51326186c211818b016601ba008c44511920d9435d82de8007005c011801f0006049c0a78001063e009a003c0f50a6a1494305801c800b002c025804700f1000e08180230032007c00580110ed202645ad801500060094092800b0022007c3b480170e5e14d407f8bdd1fca02848628007000a111c7f84015801600443b48039002a41c44e3801b0016007c3ab8003004a04940818023003200443b480990e5e14d409e8c4912f20dfc5b18b5b01fe02847f2401b8016040c0118019003e00443b4801b013100b64e4832513bd005601281250016004439785430a6a1f4428a802f10aa2442001c00b002a000c01e401580160044012872f0a6a232a001c00b0022007c3b4802d147e040c01180190132005c18a8025024a0b3c39780030eae00540208bd1027a0a544bc8d7d1c3a081c7c240158016007c3ab8025024a040c008872f0a8601e42048efb0a5a2d8c4bc4003801609cc0018f7b052e25e400a806a805b040c0118019003e002c00887690132098400b8315004a049439785430a6a00b40178c9b007e14545f0803d052e0a543ad83f900f100be00580110ed200e2016c1030046006400f800b00221da404c8017062a0b3c13080391c7d00960818051003f00443b5800a80370c5400bc00b0022005c3b38018802f0044005876b13e61da44fa801b1d1e133400b8978803700944e9801100161da44fa8049003e049c167872f003626f4195825b131604945ee8fe5218a00f403485b906d2018c64b865e8037214443d804900360044005876b13e61da44fa89ed089200944e9801f024e0124167872f0a6a049407f8bdd1fca001c31d80a122b632f416e89a4804b2ec4024401f804600640ac801f13e5008e00587670021007e0a78be2801b002c29a8f3901ce023c7df86e117a201e4006837b15920e0200bcfbf00ad00561298f848023018404d400f88da134429b839d072e0e7c23e81051de1002e0088015001e002c2508988802b003c193800f001600ea008c00f002200543b8800b002e30bc4cf4017802200543b8883f001d0056008800b00a2037400b8015001e00d4008848f12f23a3c4268f2b010e002c35d90e300370f244c540178022002c0288087001e418c4cb401581ee0ab41744011801e002c008812702b200544cb8f630022049c0ac8015001e3dd403b89f2802b00640058011024e0564033800f006a01f428e84cf215e005c4268f2b062e3dd44c540118016040c028892f002224bc0078035001600544fa8321133100561e5801b005d00467ba8022801f004404d800f1eea0122008c00b006e0174026400f801600dc19b8010801700d400582a5001e054c04b8093004a005400f4025813614cc18c80950091007e0078153008a002c1528035012e0244027848f12f240fc428887b0126010c00f809b02a6025c016804500da0274008401f86320122007c00b02a6003c19289c8801f003c0058035029e049c00f805500621dbc00c904312f2009420e4031801e007c02a80350016053c093838d0196151c01889790a5e009403f4031801e007c54085470112183401a814f024e002c1c680cb2086006437980330062014c5114031871a032c540860d20860064379803306ee0b0407584d1109e3d3c087807110a221ec1928031138500ce02a8a81024a0bfc363874d117900c631d8781076a1704129826313420bcc0a681f0803f053c0058035024e0b041bb8857101a0c7404f89bc801f002c194832513a1002e0a980350016013418d801f0016013401a89df001e123c4bc8e8f10ae20340a78127118a049401989e11782)) (q (ReplayFast.packedGroup 2 0x194417a82a3001242842cd8577000d0016005800100321dec01c800b0006001446140078256166c1478a551fd500160a7800b0002006400186d7106e1df40108607001a166c002865d000e05dc25386ce801b000c0008019001620dc303877b00ca1cd429a800f0c66166409a80010032123c4bc800b0006) (ReplayFast.packedGroup 0 0x3001614d4000801900ca1df441b86d70ef600140288dcf01ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25843 : (runProg 6 (evenMask 217) (s25843,get4 s25843 0) p25843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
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
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h31 h64 h72 h78 h80 h87 h90 h94 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3582,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1094 u87 87),(R (R Z4861 u8 8) u72 72),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1984,Z5982,Z1984,Z1984⟩,⟨(R u113 Z2708 113),Z7526,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z182,Z3842,Z182,Z182⟩,⟨(R u90 Z1284 90),Z5006,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2178,(R Z6414 u94 94),Z2178,Z2178⟩,⟨(R Z2865 u64 64),(R Z7787 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),Z4100,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u31 Z1470 31),(R Z5339 u87 87),(R u31 Z1470 31),(R u31 Z1470 31)⟩,⟨(R u109 Z2316 109),(R Z6784 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3045 107)⟩,⟨⟨Z959,(R (R Z4749 u8 8) u72 72),Z959,Z959⟩,⟨Z1784,Z5696,Z1784,Z1784⟩,⟨(R u49 Z2525 49),(R Z7002 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u22 Z1111 22),(R (R Z4878 u8 8) u72 72),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2017,(R Z6068 u94 94),Z2017,Z2017⟩,⟨Z2762,Z7593,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5055,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2223 43),Z6468,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u128 Z2883 128)⟩,⟨⟨Z615,(R Z4416 u87 87),Z615,Z615⟩,⟨(R u31 Z1575 31),Z5409,(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R u45 Z2335 45),(R Z6849 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 Z3097 128)⟩,⟨⟨Z993,(R (R (R Z4785 u8 8) u72 72) u87 87),Z993,Z993⟩,⟨Z1858,Z5729,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z7115,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1160,(R (R Z4895 u8 8) u72 72),Z1160,Z1160⟩,⟨Z2055,Z6186,Z2055,Z2055⟩,⟨Z2797,Z7646,Z2797,Z2797⟩⟩,⟨⟨Z406,(R (R (R Z3995 u8 8) u72 72) u87 87),Z406,Z406⟩,⟨Z1419,(R Z5234 u87 87),Z1419,Z1419⟩,⟨(R u107 Z2240 107),Z6554,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2958⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4580,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u31 Z1591 31),(R Z5538 u87 87),(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6936,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3153⟩,⟨⟨Z1009,(R (R (R Z4817 u8 8) u72 72) u87 87),Z1009,Z1009⟩,⟨Z1888,Z5759,Z1888,Z1888⟩,⟨Z2628,Z7406,Z2628,Z2628⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1216 22),Z4935,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2089,Z6336,Z2089,Z2089⟩,⟨(R Z2837 u87 87),(R Z7735 u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4024 u8 8) u72 72),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1443 90),Z5299,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2273 107),Z6662,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4712,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5583 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),Z6967,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 Z3238 128)⟩,⟨⟨Z1032,(R (R Z4845 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1956,Z5828,Z1956,Z1956⟩,⟨Z2665,Z7449,Z2665,Z2665⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1099 22),(R (R Z4865 u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1988,Z6012,Z1988,Z1988⟩,⟨(R u113 Z2718 113),Z7568,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3854,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1335 90),Z5011,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2201,Z6428,Z2201,Z2201⟩,⟨Z2870,Z7819,Z2870,Z2870⟩⟩,⟨⟨(R Z586 u16 16),Z4206,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1510,Z5370,Z1510,Z1510⟩,⟨(R u109 Z2322 109),Z6796,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3056⟩,⟨⟨Z971,(R (R Z4772 u8 8) u72 72),Z971,Z971⟩,⟨(R u107 Z1819 107),Z5705,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2530 49),(R Z7006 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3677,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1115 22),(R (R Z4882 u8 8) u72 72),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2035,Z6086,Z2035,Z2035⟩,⟨Z2772,(R Z7601 u94 94),Z2772,Z2772⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨Z1362,Z5197,Z1362,Z1362⟩,⟨(R u107 Z2227 107),Z6476,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2889⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4496,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u31 Z1579 31),Z5416,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6854 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z997,(R (R Z4790 u8 8) u72 72),Z997,Z997⟩,⟨Z1870,Z5737,Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z7215,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3756,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1164,(R (R Z4899 u8 8) u72 72),Z1164,Z1164⟩,⟨Z2063,Z6296,Z2063,Z2063⟩,⟨Z2808,(R Z7653 u94 94),Z2808,Z2808⟩⟩,⟨⟨Z455,(R (R Z4004 u8 8) u72 72),Z455,Z455⟩,⟨Z1423,Z5254,Z1423,Z1423⟩,⟨(R u43 Z2245 43),(R Z6578 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z2971 u26 26)⟩,⟨⟨(R Z746 u16 16),Z4616,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u31 Z1627 31),(R Z5544 u87 87),(R u31 Z1627 31),(R u31 Z1627 31)⟩,⟨(R Z2456 u64 64),Z6942,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1019,(R (R (R Z4821 u8 8) u72 72) u87 87),Z1019,Z1019⟩,⟨(R u45 Z1898 45),Z5764,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2645,Z7416,Z2645,Z2645⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3797,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z4969 u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R Z2100 u72 72),Z6356,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,Z7754,Z2841,Z2841⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4036 u8 8) u72 72),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1449,Z5306,Z1449,Z1449⟩,⟨(R u107 Z2278 107),Z6690,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3002 43)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4734 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨(R u113 Z2511 113),Z6972,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u128 Z3292 128)⟩,⟨⟨Z1037,(R (R Z4849 u8 8) u72 72),Z1037,Z1037⟩,⟨Z1965,Z5854,Z1965,Z1965⟩,⟨Z2671,(R Z7458 u94 94),Z2671,Z2671⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1103 22),(R (R Z4869 u8 8) u72 72),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1992,Z6046,Z1992,Z1992⟩,⟨(R u113 Z2726 113),Z7573,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨(R u90 Z1342 90),Z5026,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2205,Z6440,Z2205,Z2205⟩,(R u128 Z2875 128)⟩,⟨⟨(R Z591 u16 16),Z4232,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5384,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2326 109),(R Z6809 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z984 u87 87),(R (R Z4776 u8 8) u72 72),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1837,Z5711,Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z7032,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1152,(R (R Z4886 u8 8) u72 72),Z1152,Z1152⟩,⟨Z2046,Z6122,Z2046,Z2046⟩,⟨(R Z2782 u86 86),Z7614,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z3974 u8 8) u72 72),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1395,(R Z5223 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2232 107),Z6484,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u109 Z660 109),Z4532,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u31 Z1583 31),(R Z5526 u87 87),(R u31 Z1583 31),(R u31 Z1583 31)⟩,⟨(R u109 Z2363 109),(R Z6892 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z1001,(R (R Z4794 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1879,Z5746,Z1879,Z1879⟩,⟨(R u113 Z2604 113),Z7234,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u31 Z1168 31),(R (R Z4903 u8 8) u72 72),(R u31 Z1168 31),(R u31 Z1168 31)⟩,⟨Z2076,Z6304,Z2076,Z2076⟩,⟨Z2816,(R Z7657 u94 94),Z2816,Z2816⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4009 u8 8) u72 72),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1433,Z5263,Z1433,Z1433⟩,⟨(R u43 Z2249 43),(R Z6586 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4640,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u80 Z1668 80),(R Z5552 u87 87),(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6950 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3184 u64 64)⟩,⟨⟨Z1023,(R (R (R Z4825 u8 8) u72 72) u87 87),Z1023,Z1023⟩,⟨(R u109 Z1925 109),Z5777,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2649,Z7420,Z2649,Z2649⟩,Z3460⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨(R (R Z1252 u72 72) u87 87),Z4991,(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6386,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,Z7764,Z2847,Z2847⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4043 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u90 Z1453 90),Z5310,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2307 45),Z6719,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z907 u26 26),(R (R Z4741 u8 8) u72 72),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1772,Z5664,Z1772,Z1772⟩,⟨(R u113 Z2516 113),Z6977,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u128 Z3296 128)⟩,⟨⟨Z1041,(R (R Z4853 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1970,Z5862,Z1970,Z1970⟩,⟨Z2676,Z7479,Z2676,Z2676⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1107 22),(R (R Z4874 u8 8) u72 72),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1996,Z6056,Z1996,Z1996⟩,⟨(R u22 Z2749 22),(R Z7579 u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1353 90),Z5045,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2214 43),Z6456,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2879⟩,⟨⟨(R u80 Z602 80),Z4276,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u22 Z1528 22),Z5399,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2330 45),Z6824,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 Z3089 128)⟩,⟨⟨Z989,(R (R Z4780 u8 8) u72 72),Z989,Z989⟩,⟨Z1849,Z5718,Z1849,Z1849⟩,⟨(R u113 Z2554 113),(R Z7086 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R u128 Z3316 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u31 Z1156 31),(R (R Z4891 u8 8) u72 72),(R u31 Z1156 31),(R u31 Z1156 31)⟩,⟨Z2050,Z6154,Z2050,Z2050⟩,⟨(R Z2786 u86 86),Z7628,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z3984 u8 8) u72 72),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1410,(R Z5230 u87 87),Z1410,Z1410⟩,⟨(R u107 Z2236 107),(R Z6534 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2942⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4556,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u31 Z1587 31),(R Z5531 u87 87),(R u31 Z1587 31),(R u31 Z1587 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6908 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z1005,(R (R Z4798 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1884,Z5751,Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z7398,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1206,Z4926,Z1206,Z1206⟩,⟨Z2081,Z6326,Z2081,Z2081⟩,⟨Z2827,Z7678,Z2827,Z2827⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4015 u8 8) u72 72),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R Z1439 u26 26),Z5268,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u107 Z2269 107),(R Z6594 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2986⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z4684,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5571 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2492 49),(R Z6962 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u128 Z3198 128)⟩,⟨⟨Z1028,(R (R Z4841 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1943,Z5813,Z1943,Z1943⟩,⟨Z2660,Z7430,Z2660,Z2660⟩,Z3491⟩⟩,⟨⟨⟨Z165,Z3826,Z165,Z165⟩,⟨(R Z1276 u26 26),Z5000,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2155,Z6403,Z2155,Z2155⟩,⟨Z2856,(R Z7782 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4048 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1466,(R Z5333 u87 87),Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R Z6755 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z936,(R (R Z4745 u8 8) u72 72),Z936,Z936⟩,⟨Z1779,Z5672,Z1779,Z1779⟩,⟨(R u113 Z2521 113),(R Z6983 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R u128 Z3300 128)⟩,⟨⟨(R (R Z1089 u86 86) u87 87),(R (R Z4857 u8 8) u72 72),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1979,Z5870,Z1979,Z1979⟩,⟨Z2680,Z7502,Z2680,Z2680⟩,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3585,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1096 22),(R (R Z4862 u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1985,Z5984,Z1985,Z1985⟩,⟨(R u113 Z2712 113),(R Z7534 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z183,Z3843,Z183,Z183⟩,⟨(R u90 Z1286 90),Z5007,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2195,(R Z6416 u94 94),Z2195,Z2195⟩,⟨(R Z2866 u64 64),(R Z7788 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z565,Z4115,Z565,Z565⟩,⟨Z1471,Z5358,Z1471,Z1471⟩,⟨(R u109 Z2317 109),Z6788,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3047⟩,⟨⟨Z960,(R (R Z4750 u8 8) u72 72),Z960,Z960⟩,⟨(R u43 Z1789 43),Z5697,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2526 49),(R Z7003 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u22 Z1112 22),(R (R Z4879 u8 8) u72 72),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2018,Z6074,Z2018,Z2018⟩,⟨Z2763,(R Z7598 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u90 Z1359 90) u94 94),Z5056,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2224 43),Z6470,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u128 Z2884 128)⟩,⟨⟨(R u45 Z634 45),Z4480,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u31 Z1576 31),Z5412,(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u45 Z2337 45),(R Z6850 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3102⟩,⟨⟨Z994,(R (R Z4787 u8 8) u72 72),Z994,Z994⟩,⟨Z1859,Z5733,Z1859,Z1859⟩,⟨Z2575,(R Z7140 u94 94),Z2575,Z2575⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1161,(R (R Z4896 u8 8) u72 72),Z1161,Z1161⟩,⟨Z2057,(R Z6198 u94 94),Z2057,Z2057⟩,⟨Z2803,Z7647,Z2803,Z2803⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z3996 u8 8) u72 72) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,Z5247,Z1420,Z1420⟩,⟨(R u107 Z2241 107),(R Z6574 u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2960⟩,⟨⟨(R u78 Z715 78),Z4584,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u31 Z1592 31),(R Z5539 u87 87),(R u31 Z1592 31),(R u31 Z1592 31)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6937 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3158⟩,⟨⟨Z1016,(R (R (R Z4818 u8 8) u72 72) u87 87),Z1016,Z1016⟩,⟨Z1889,Z5760,Z1889,Z1889⟩,⟨Z2633,Z7411,Z2633,Z2633⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1219,Z4936,Z1219,Z1219⟩,⟨Z2092,Z6344,Z2092,Z2092⟩,⟨(R Z2838 u87 87),(R Z7736 u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4031 u8 8) u72 72),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1444,Z5300,Z1444,Z1444⟩,⟨(R u107 Z2274 107),Z6674,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4716,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,(R Z5584 u87 87),Z1731,Z1731⟩,⟨(R u113 Z2507 113),Z6968,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u128 Z3239 128)⟩,⟨⟨Z1033,(R (R Z4846 u8 8) u72 72),Z1033,Z1033⟩,⟨Z1959,Z5830,Z1959,Z1959⟩,⟨Z2667,(R Z7455 u94 94),Z2667,Z2667⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3618,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1100 22),(R (R Z4866 u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1989,Z6014,Z1989,Z1989⟩,⟨(R u113 Z2719 113),(R Z7569 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3859,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u90 Z1336 90),Z5012,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2202,Z6430,Z2202,Z2202⟩,⟨(R u128 Z2871 128),Z7821,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4208,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5372,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2323 109),(R Z6797 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3067⟩,⟨⟨Z972,(R (R Z4773 u8 8) u72 72),Z972,Z972⟩,⟨(R u107 Z1827 107),Z5706,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2531 49),(R Z7007 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u22 Z1118 22),(R (R Z4883 u8 8) u72 72),(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨Z2038,Z6088,Z2038,Z2038⟩,⟨Z2774,(R Z7602 u94 94),Z2774,Z2774⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3885,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u31 Z1365 31),Z5204,(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u107 Z2228 107),Z6478,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4516,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u31 Z1580 31),Z5417,(R u31 Z1580 31),(R u31 Z1580 31)⟩,⟨(R u109 Z2360 109),Z6886,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z998,(R (R Z4791 u8 8) u72 72),Z998,Z998⟩,⟨Z1875,Z5740,Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R Z7218 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u31 Z1165 31),(R (R Z4900 u8 8) u72 72),(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2066,Z6298,Z2066,Z2066⟩,⟨Z2809,(R Z7654 u94 94),Z2809,Z2809⟩⟩,⟨⟨Z459,(R (R Z4006 u8 8) u72 72),Z459,Z459⟩,⟨Z1430,Z5256,Z1430,Z1430⟩,⟨(R u43 Z2246 43),(R Z6580 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u80 Z755 80),Z4620,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u31 Z1630 31),(R Z5545 u87 87),(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R Z2457 u16 16),Z6944,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3180 u64 64)⟩,⟨⟨Z1020,(R (R (R Z4822 u8 8) u72 72) u87 87),Z1020,Z1020⟩,⟨(R u45 Z1899 45),Z5766,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2646,Z7417,Z2646,Z2646⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1249 u86 86) u87 87),(R Z4972 u87 87),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R Z2101 u72 72),Z6364,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,Z7755,Z2843,Z2843⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4039 u8 8) u72 72),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u90 Z1450 90),Z5307,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u45 Z2299 45),Z6694,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4737 u8 8) u72 72) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5660,Z1756,Z1756⟩,⟨(R u113 Z2512 113),(R Z6973 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u128 Z3293 128)⟩,⟨⟨Z1038,(R (R Z4850 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1966,Z5859,Z1966,Z1966⟩,⟨Z2672,(R Z7459 u94 94),Z2672,Z2672⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1104 22),(R (R Z4871 u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1993,Z6050,Z1993,Z1993⟩,⟨Z2731,Z7574,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1343 90),Z5027,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2206,Z6442,Z2206,Z2206⟩,Z2876⟩,⟨⟨(R u80 Z592 80),Z4246,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1517 u94 94),Z5385,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2327 109),Z6814,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z985 u87 87),(R (R Z4777 u8 8) u72 72),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1840,Z5714,Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z7069,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u31 Z1153 31),(R (R Z4888 u8 8) u72 72),(R u31 Z1153 31),(R u31 Z1153 31)⟩,⟨Z2047,Z6124,Z2047,Z2047⟩,⟨(R Z2783 u86 86),Z7619,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z300,(R (R Z3975 u8 8) u72 72),Z300,Z300⟩,⟨(R Z1407 u95 95),(R Z5224 u87 87),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2233 107),Z6486,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2930 113)⟩,⟨⟨(R u109 Z663 109),Z4536,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u31 Z1584 31),(R Z5527 u87 87),(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6897,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1002,(R (R Z4795 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1880,Z5747,Z1880,Z1880⟩,⟨(R u113 Z2605 113),(R Z7259 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1201,Z4921,Z1201,Z1201⟩,⟨Z2077,(R Z6314 u94 94),Z2077,Z2077⟩,⟨Z2818,(R Z7658 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4010 u8 8) u72 72),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1434 u26 26),Z5264,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2250 43),(R Z6588 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u90 Z2982 90)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4644,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u128 (R u80 Z1670 80) 128),(R Z5558 u87 87),(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6959,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,(R u128 Z3185 128)⟩,⟨⟨Z1025,(R (R Z4838 u8 8) u72 72),Z1025,Z1025⟩,⟨(R u109 Z1930 109),Z5778,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2650,Z7424,Z2650,Z2650⟩,Z3462⟩⟩,⟨⟨⟨Z161,Z3821,Z161,Z161⟩,⟨(R (R Z1253 u72 72) u86 86),Z4993,(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6394,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z7776 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4044 u8 8) u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u90 Z1454 90),Z5312,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2309 45),(R Z6722 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u90 Z923 90),(R (R Z4742 u8 8) u72 72),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1774,Z5666,Z1774,Z1774⟩,⟨(R u113 Z2517 113),Z6978,(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R u128 Z3297 128)⟩,⟨⟨Z1042,(R (R Z4854 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1973,Z5864,Z1973,Z1973⟩,⟨Z2677,Z7483,Z2677,Z2677⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 Z1108 22),(R (R Z4875 u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2006,Z6058,Z2006,Z2006⟩,⟨(R u22 Z2750 22),Z7584,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5046,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2216 43),(R Z6458 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u128 Z2880 128)⟩,⟨⟨(R u80 Z608 80),(R Z4376 u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u22 Z1534 22),Z5402,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2331 45),Z6825,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3090 128)⟩,⟨⟨Z990,(R (R Z4781 u8 8) u72 72),Z990,Z990⟩,⟨Z1850,Z5720,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z7098 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u31 Z1157 31),(R (R Z4892 u8 8) u72 72),(R u31 Z1157 31),(R u31 Z1157 31)⟩,⟨Z2051,Z6156,Z2051,Z2051⟩,⟨Z2787,(R Z7634 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z3986 u8 8) u72 72),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1411 u95 95),(R Z5231 u87 87),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2237 107),(R Z6536 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2946⟩,⟨⟨(R u78 Z702 78),Z4560,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u31 Z1588 31),(R Z5532 u87 87),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6913,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z1006,(R (R (R Z4814 u8 8) u72 72) u87 87),Z1006,Z1006⟩,⟨Z1885,Z5754,Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z7399,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1210,Z4928,Z1210,Z1210⟩,⟨Z2083,Z6328,Z2083,Z2083⟩,⟨Z2830,Z7683,Z2830,Z2830⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4016 u8 8) u72 72),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1440 90),Z5276,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2270 107),Z6638,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4688,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5573 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2496 49),Z6964,(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3209 u94 94)⟩,⟨⟨Z1029,(R (R Z4842 u8 8) u72 72),Z1029,Z1029⟩,⟨Z1946,Z5815,Z1946,Z1946⟩,⟨Z2661,Z7432,Z2661,Z2661⟩,Z3493⟩⟩,⟨⟨⟨Z175,Z3829,Z175,Z175⟩,⟨(R Z1278 u26 26),Z5001,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2175,Z6404,Z2175,Z2175⟩,⟨Z2859,(R Z7783 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z554 107),Z4056,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u31 Z1467 31),(R Z5334 u87 87),(R u31 Z1467 31),(R u31 Z1467 31)⟩,⟨(R u109 Z2313 109),Z6779,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z954,(R (R Z4746 u8 8) u72 72),Z954,Z954⟩,⟨Z1780,Z5678,Z1780,Z1780⟩,⟨Z2522,Z6988,Z2522,Z2522⟩,(R u128 Z3301 128)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),(R (R Z4858 u8 8) u72 72),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1980,Z5871,Z1980,Z1980⟩,⟨Z2681,(R Z7503 u94 94),Z2681,Z2681⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u22 Z1097 22),(R (R Z4863 u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1986,(R Z5994 u94 94),Z1986,Z1986⟩,⟨(R u113 Z2713 113),(R Z7535 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z187,Z3847,Z187,Z187⟩,⟨(R u90 Z1287 90),Z5009,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2198,Z6422,Z2198,Z2198⟩,⟨(R u128 Z2868 128),(R Z7791 u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z567,Z4116,Z567,Z567⟩,⟨(R u31 Z1477 31),Z5360,(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R u109 Z2320 109),Z6789,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3052⟩,⟨⟨Z962,(R (R Z4768 u8 8) u72 72),Z962,Z962⟩,⟨(R u107 Z1815 107),Z5701,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R Z7004 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3674,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u22 Z1113 22),(R (R Z4880 u8 8) u72 72),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2020,Z6078,Z2020,Z2020⟩,⟨Z2768,(R Z7599 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1360,(R Z5194 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2225 43),Z6472,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2885⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4484,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u31 Z1577 31),Z5414,(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u109 Z2356 109),(R Z6851 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3105⟩,⟨⟨Z995,(R (R Z4788 u8 8) u72 72),Z995,Z995⟩,⟨Z1863,Z5734,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z7141 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3735,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u31 Z1162 31),(R (R Z4897 u8 8) u72 72),(R u31 Z1162 31),(R u31 Z1162 31)⟩,⟨Z2060,(R Z6200 u94 94),Z2060,Z2060⟩,⟨Z2806,Z7648,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4002 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,Z5248,Z1421,Z1421⟩,⟨(R u43 Z2243 43),(R Z6576 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z2968 u26 26)⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4588,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1625,(R Z5541 u87 87),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6940,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3163⟩,⟨⟨Z1017,(R (R (R Z4819 u8 8) u72 72) u87 87),Z1017,Z1017⟩,⟨Z1890,Z5762,Z1890,Z1890⟩,⟨Z2639,Z7413,Z2639,Z2639⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1226 u8 8),Z4946,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2098 u72 72),Z6350,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2839 u87 87),(R Z7737 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4032 u8 8) u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1446,Z5303,Z1446,Z1446⟩,⟨(R u107 Z2276 107),Z6676,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2993⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4724,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,(R Z5586 u87 87),Z1742,Z1742⟩,⟨(R u113 Z2508 113),Z6969,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3263 u95 95)⟩,⟨⟨Z1034,(R (R Z4847 u8 8) u72 72),Z1034,Z1034⟩,⟨Z1962,Z5839,Z1962,Z1962⟩,⟨Z2669,(R Z7456 u94 94),Z2669,Z2669⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1101 22),(R (R Z4867 u8 8) u72 72),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1990,Z6042,Z1990,Z1990⟩,⟨(R u113 Z2720 113),Z7571,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3860,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u90 Z1337 90),Z5015,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2203,Z6434,Z2203,Z2203⟩,Z2872⟩,⟨⟨(R Z588 u16 16),Z4212,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5382,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2324 109),Z6801,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z982,(R (R Z4774 u8 8) u72 72),Z982,Z982⟩,⟨(R u107 Z1828 107),Z5707,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2532 49),Z7018,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u31 Z1150 31),(R (R Z4884 u8 8) u72 72),(R u31 Z1150 31),(R u31 Z1150 31)⟩,⟨Z2043,Z6094,Z2043,Z2043⟩,⟨Z2777,(R Z7603 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z3895 u8 8) u72 72),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u31 Z1367 31),Z5205,(R u31 Z1367 31),(R u31 Z1367 31)⟩,⟨(R u107 Z2229 107),Z6480,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u109 Z657 109),Z4520,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u31 Z1581 31),(R Z5521 u87 87),(R u31 Z1581 31),(R u31 Z1581 31)⟩,⟨(R u109 Z2361 109),Z6888,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 Z3115 45)⟩,⟨⟨Z999,(R (R Z4792 u8 8) u72 72),Z999,Z999⟩,⟨Z1876,Z5743,Z1876,Z1876⟩,⟨(R u113 Z2602 113),Z7223,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u31 Z1166 31),(R (R Z4901 u8 8) u72 72),(R u31 Z1166 31),(R u31 Z1166 31)⟩,⟨(R Z2072 u8 8),Z6300,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2810,(R Z7655 u94 94),Z2810,Z2810⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z4007 u8 8) u72 72),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1431,Z5257,Z1431,Z1431⟩,⟨(R u43 Z2247 43),(R Z6582 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2973⟩,⟨⟨(R Z776 u95 95),Z4628,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1636,(R Z5549 u87 87),Z1636,Z1636⟩,⟨(R (R Z2458 u16 16) u64 64),Z6946,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1021,(R (R (R Z4823 u8 8) u72 72) u87 87),Z1021,Z1021⟩,⟨(R u109 Z1918 109),Z5767,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,Z7418,Z2647,Z2647⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3800,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z4973 u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6366 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,Z7759,Z2844,Z2844⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4040 u8 8) u72 72),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u90 Z1451 90),Z5308,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u45 Z2300 45),Z6696,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4739 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1768,Z5662,Z1768,Z1768⟩,⟨(R u113 Z2513 113),Z6975,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u128 Z3294 128)⟩,⟨⟨Z1039,(R (R Z4851 u8 8) u72 72),Z1039,Z1039⟩,⟨Z1967,Z5860,Z1967,Z1967⟩,⟨Z2673,Z7470,Z2673,Z2673⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1105 22),(R (R Z4872 u8 8) u72 72),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1994,Z6052,Z1994,Z1994⟩,⟨Z2734,Z7575,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z3868,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1347 90),Z5042,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2212 43),Z6450,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u128 Z2877 128)⟩,⟨⟨(R u80 Z596 80),Z4248,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u22 Z1521 22),Z5387,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2328 109),Z6819,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3078 u64 64)⟩,⟨⟨Z986,(R (R Z4778 u8 8) u72 72),Z986,Z986⟩,⟨Z1841,Z5715,Z1841,Z1841⟩,⟨(R u113 Z2552 113),(R Z7073 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1154,(R (R Z4889 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2048,(R Z6134 u94 94),Z2048,Z2048⟩,⟨(R Z2784 u86 86),Z7623,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z320,(R (R Z3976 u8 8) u72 72),Z320,Z320⟩,⟨(R Z1408 u95 95),(R Z5225 u87 87),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2234 107),(R Z6498 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u109 Z664 109),Z4540,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u31 Z1585 31),(R Z5529 u87 87),(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6904,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z1003,(R (R Z4796 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1881,Z5748,Z1881,Z1881⟩,⟨(R u113 Z2612 113),(R Z7261 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1203 22),(R Z4923 u87 87),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2078,(R Z6316 u94 94),Z2078,Z2078⟩,⟨Z2819,Z7669,Z2819,Z2819⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z4011 u8 8) u72 72),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1435 u26 26),Z5265,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2251 43),(R Z6590 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2983⟩,⟨⟨(R u80 Z809 80),Z4648,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5566 u87 87),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u49 Z2490 49),Z6960,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u128 Z3186 128)⟩,⟨⟨Z1026,(R (R Z4839 u8 8) u72 72),Z1026,Z1026⟩,⟨(R u109 Z1931 109),Z5784,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2651,(R Z7425 u94 94),Z2651,Z2651⟩,Z3488⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3823,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1254,Z4996,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6401,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R Z7777 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4046 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u90 Z1455 90),(R Z5329 u87 87),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2310 45),Z6727,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u90 Z924 90),(R (R Z4743 u8 8) u72 72),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1775,Z5670,Z1775,Z1775⟩,⟨(R u113 Z2518 113),Z6979,(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u128 Z3298 128)⟩,⟨⟨(R u22 Z1044 22),(R (R Z4855 u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1975,Z5866,Z1975,Z1975⟩,⟨Z2678,(R Z7492 u94 94),Z2678,Z2678⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3653,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u22 Z1109 22),(R (R Z4876 u8 8) u72 72),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z2012,Z6062,Z2012,Z2012⟩,⟨(R u22 Z2754 22),(R Z7588 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5048,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2217 43),(R Z6460 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u128 Z2881 128)⟩,⟨⟨(R u80 Z609 80),(R Z4400 u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u31 Z1573 31),Z5405,(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u45 Z2332 45),(R Z6839 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3091 128)⟩,⟨⟨Z991,(R (R Z4782 u8 8) u72 72),Z991,Z991⟩,⟨Z1853,Z5721,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z7103,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,(R (R Z4893 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2052,Z6176,Z2052,Z2052⟩,⟨Z2795,Z7639,Z2795,Z2795⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z3988 u8 8) u72 72),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1412 u95 95),(R Z5232 u87 87),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2238 107),Z6546,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2949⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4568,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u31 Z1589 31),(R Z5533 u87 87),(R u31 Z1589 31),(R u31 Z1589 31)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6933,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z1007,(R (R (R Z4815 u8 8) u72 72) u87 87),Z1007,Z1007⟩,⟨Z1886,Z5756,Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z7401,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1212 22),Z4933,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2086,Z6332,Z2086,Z2086⟩,⟨(R Z2835 u87 87),(R Z7699 u94 94),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R (R Z4019 u8 8) u72 72),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1441 90),Z5284,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u107 Z2271 107),Z6648,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u80 (R Z828 u72 72) 80),Z4690,(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5576 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2499 49),Z6965,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3211⟩,⟨⟨Z1030,(R (R Z4843 u8 8) u72 72),Z1030,Z1030⟩,⟨Z1949,Z5816,Z1949,Z1949⟩,⟨Z2663,(R Z7444 u94 94),Z2663,Z2663⟩,Z3496⟩⟩,⟨⟨⟨Z176,Z3830,Z176,Z176⟩,⟨(R u90 Z1281 90),Z5002,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2176,Z6406,Z2176,Z2176⟩,⟨(R Z2861 u64 64),(R Z7784 u94 94),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4088,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u31 Z1468 31),(R Z5336 u87 87),(R u31 Z1468 31),(R u31 Z1468 31)⟩,⟨(R u109 Z2314 109),Z6780,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3042 107)⟩,⟨⟨Z957,(R (R Z4747 u8 8) u72 72),Z957,Z957⟩,⟨Z1781,Z5685,Z1781,Z1781⟩,⟨(R u49 Z2523 49),(R Z6992 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R u128 Z3302 128)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R Z4859 u8 8) u72 72),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1981,Z5972,Z1981,Z1981⟩,⟨(R u49 Z2682 49),Z7507,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u22 Z1098 22),(R (R Z4864 u8 8) u72 72),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1987,Z6004,Z1987,Z1987⟩,⟨(R u113 Z2714 113),Z7567,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3848,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1306,Z5010,Z1306,Z1306⟩,⟨Z2200,Z6426,Z2200,Z2200⟩,⟨Z2869,(R Z7792 u94 94),Z2869,Z2869⟩⟩,⟨⟨Z579,(R Z4200 u87 87),Z579,Z579⟩,⟨Z1509,Z5368,Z1509,Z1509⟩,⟨(R u109 Z2321 109),Z6794,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3054⟩,⟨⟨Z970,(R (R (R Z4770 u8 8) u72 72) u87 87),Z970,Z970⟩,⟨(R u107 Z1818 107),Z5703,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2529 49),(R Z7005 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R u128 Z3307 128)⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R u22 Z1114 22),(R (R Z4881 u8 8) u72 72),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2032,Z6082,Z2032,Z2032⟩,⟨Z2771,(R Z7600 u94 94),Z2771,Z2771⟩⟩,⟨⟨Z244,Z3882,Z244,Z244⟩,⟨(R u31 Z1361 31),Z5196,(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨(R u107 Z2226 107),Z6474,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u128 Z2886 128)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4492,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u31 Z1578 31),Z5415,(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u109 Z2357 109),(R Z6852 u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 Z3108 45)⟩,⟨⟨Z996,(R (R Z4789 u8 8) u72 72),Z996,Z996⟩,⟨Z1867,Z5735,Z1867,Z1867⟩,⟨(R u49 Z2578 49),(R Z7142 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3737,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u31 Z1163 31),(R (R Z4898 u8 8) u72 72),(R u31 Z1163 31),(R u31 Z1163 31)⟩,⟨Z2061,Z6218,Z2061,Z2061⟩,⟨Z2807,Z7650,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4003 u8 8) u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1422,Z5253,Z1422,Z1422⟩,⟨(R u43 Z2244 43),(R Z6577 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2970 u26 26)⟩,⟨⟨Z724,Z4600,Z724,Z724⟩,⟨(R u31 Z1626 31),(R Z5542 u87 87),(R u31 Z1626 31),(R u31 Z1626 31)⟩,⟨Z2435,Z6941,Z2435,Z2435⟩,Z3176⟩,⟨⟨Z1018,(R (R (R Z4820 u8 8) u72 72) u87 87),Z1018,Z1018⟩,⟨(R u45 Z1892 45),Z5763,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2642,(R Z7414 u94 94),Z2642,Z2642⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1245,Z4947,Z1245,Z1245⟩,⟨(R Z2099 u72 72),Z6354,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,Z7748,Z2840,Z2840⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4035 u8 8) u72 72),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨(R u107 Z2277 107),Z6682,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z2999⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4732,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,Z5653,Z1754,Z1754⟩,⟨(R u113 Z2509 113),Z6971,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 Z3291 128)⟩,⟨⟨Z1036,(R (R Z4848 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1964,Z5842,Z1964,Z1964⟩,⟨Z2670,(R Z7457 u94 94),Z2670,Z2670⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1102 22),(R (R Z4868 u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1991,Z6044,Z1991,Z1991⟩,⟨(R u113 Z2725 113),Z7572,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3861,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u90 Z1341 90),Z5019,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2204,Z6438,Z2204,Z2204⟩,(R u128 Z2874 128)⟩,⟨⟨(R Z590 u16 16),Z4216,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5383,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2325 109),Z6806,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z983 u87 87),(R (R Z4775 u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1830 107),Z5708,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2549 113),Z7023,(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1151,(R (R Z4885 u8 8) u72 72),Z1151,Z1151⟩,⟨Z2044,Z6118,Z2044,Z2044⟩,⟨Z2781,Z7612,Z2781,Z2781⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z3973 u8 8) u72 72),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1384,Z5207,Z1384,Z1384⟩,⟨(R u107 Z2230 107),Z6482,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u109 Z659 109),Z4524,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u31 Z1582 31),(R Z5522 u87 87),(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6889,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z1000,(R (R Z4793 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1878,Z5744,Z1878,Z1878⟩,⟨(R u113 Z2603 113),(R Z7229 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,(R (R Z4902 u8 8) u72 72),Z1167,Z1167⟩,⟨(R Z2075 u8 8),Z6302,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2815,(R Z7656 u94 94),Z2815,Z2815⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R Z4008 u8 8) u72 72),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨Z1432,Z5258,Z1432,Z1432⟩,⟨(R u43 Z2248 43),(R Z6584 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u90 Z2976 90)⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4636,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5550 u87 87),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6947,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3182 u64 64)⟩,⟨⟨Z1022,(R (R (R Z4824 u8 8) u72 72) u87 87),Z1022,Z1022⟩,⟨(R u109 Z1924 109),Z5769,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,Z7419,Z2648,Z2648⟩,Z3439⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z4977 u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6384,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2846,Z7761,Z2846,Z2846⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4042 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u90 Z1452 90),Z5309,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 Z2306 45),Z6718,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3009 43)⟩,⟨⟨Z883,(R (R Z4740 u8 8) u72 72),Z883,Z883⟩,⟨Z1769,Z5663,Z1769,Z1769⟩,⟨(R u113 Z2515 113),Z6976,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u128 Z3295 128)⟩,⟨⟨Z1040,(R (R Z4852 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1969,Z5861,Z1969,Z1969⟩,⟨Z2674,Z7475,Z2674,Z2674⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1106 22),(R (R Z4873 u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1995,Z6054,Z1995,Z1995⟩,⟨Z2748,Z7576,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1348 90),Z5044,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2213 43),Z6454,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2878⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨Z1523,Z5394,Z1523,Z1523⟩,⟨Z2329,(R Z6820 u94 94),Z2329,Z2329⟩,(R u128 Z3079 128)⟩,⟨⟨(R Z988 u87 87),(R (R Z4779 u8 8) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1847,Z5716,Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z7078,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u128 Z3315 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R (R Z4890 u8 8) u72 72),Z1155,Z1155⟩,⟨Z2049,(R Z6136 u94 94),Z2049,Z2049⟩,⟨(R Z2785 u86 86),Z7627,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z3983 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1409 u95 95),(R Z5226 u87 87),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2235 107),Z6518,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4544,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u31 Z1586 31),(R Z5530 u87 87),(R u31 Z1586 31),(R u31 Z1586 31)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6905,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z1004,(R (R Z4797 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1882,Z5749,Z1882,Z1882⟩,⟨(R u113 Z2613 113),Z7278,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1205 22),Z4925,(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2080,Z6324,Z2080,Z2080⟩,⟨Z2821,Z7674,Z2821,Z2821⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4012 u8 8) u72 72),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1437 u26 26),Z5267,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2252 43),(R Z6592 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u90 Z2985 90)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4680,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5569 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),Z6961,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u128 Z3195 128)⟩,⟨⟨Z1027,(R (R Z4840 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1939,Z5788,Z1939,Z1939⟩,⟨Z2652,Z7429,Z2652,Z2652⟩,Z3489⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3825,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1275 u26 26),Z4997,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6402,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R Z7778 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4047 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1464,(R Z5330 u87 87),Z1464,Z1464⟩,⟨(R u45 Z2311 45),(R Z6739 u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z932 u86 86),(R (R Z4744 u8 8) u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1778,Z5671,Z1778,Z1778⟩,⟨(R u113 Z2520 113),Z6980,(R u113 Z2520 113),(R u113 Z2520 113)⟩,(R u128 Z3299 128)⟩,⟨⟨Z1068,(R (R Z4856 u8 8) u72 72),Z1068,Z1068⟩,⟨Z1976,Z5868,Z1976,Z1976⟩,⟨Z2679,Z7497,Z2679,Z2679⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3654,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u22 Z1110 22),(R (R Z4877 u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z2015,(R Z6066 u94 94),Z2015,Z2015⟩,⟨Z2755,Z7591,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5054,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2222 43),Z6466,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2882⟩,⟨⟨Z611,(R Z4404 u87 87),Z611,Z611⟩,⟨(R u31 Z1574 31),Z5407,(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u45 Z2334 45),Z6843,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 Z3096 128)⟩,⟨⟨Z992,(R (R Z4783 u8 8) u72 72),Z992,Z992⟩,⟨Z1856,Z5727,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z7109 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u31 Z1159 31),(R (R Z4894 u8 8) u72 72),(R u31 Z1159 31),(R u31 Z1159 31)⟩,⟨Z2054,Z6182,Z2054,Z2054⟩,⟨Z2796,(R Z7643 u94 94),Z2796,Z2796⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (R Z3994 u8 8) u72 72) u87 87),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1413,(R Z5233 u87 87),Z1413,Z1413⟩,⟨(R u107 Z2239 107),Z6552,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2952⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4572,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R u31 Z1590 31),(R Z5537 u87 87),(R u31 Z1590 31),(R u31 Z1590 31)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6934,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z1008,(R (R (R Z4816 u8 8) u72 72) u87 87),Z1008,Z1008⟩,⟨Z1887,Z5758,Z1887,Z1887⟩,⟨Z2626,(R Z7402 u94 94),Z2626,Z2626⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3773,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1214 22),Z4934,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2087,Z6334,Z2087,Z2087⟩,⟨(R Z2836 u87 87),(R Z7701 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4020 u8 8) u72 72),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1442 90),Z5289,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2272 107),Z6658,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5582 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z6966,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1031,(R (R Z4844 u8 8) u72 72),Z1031,Z1031⟩,⟨Z1955,Z5826,Z1955,Z1955⟩,⟨Z2664,Z7448,Z2664,Z2664⟩,Z3498⟩⟩,⟨⟨⟨Z177,Z3831,Z177,Z177⟩,⟨(R u90 Z1283 90),Z5003,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2177,Z6410,Z2177,Z2177⟩,⟨(R Z2864 u64 64),(R Z7785 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4092,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u31 Z1469 31),(R Z5338 u87 87),(R u31 Z1469 31),(R u31 Z1469 31)⟩,⟨(R u109 Z2315 109),Z6781,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3044 107)⟩,⟨⟨Z958,(R (R Z4748 u8 8) u72 72),Z958,Z958⟩,⟨Z1782,Z5693,Z1782,Z1782⟩,⟨(R u49 Z2524 49),Z6997,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u128 Z3303 128)⟩,⟨⟨(R Z1093 u86 86),(R (R Z4860 u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1982,Z5978,Z1982,Z1982⟩,⟨(R u49 Z2694 49),Z7508,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3581⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25843 ok25843)
