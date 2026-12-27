import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s39357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099197104318) (lf 6936777505910978658346) (lf 57349)) (node (lf 22542605918217) (lf 112163273179212) (lf 22542605918217) (lf 22542605918217)) (node (lf 1056829) (lf 900818889574252596) (lf 1056829) (lf 1056829)) (node (lf 942181) (lf 7231970428395444469768) (lf 942181) (lf 942181))) (node (node (lf 79791760533807327459983364) (lf 3195173) (lf 8707908141265799938108) (lf 79791760533807327459983364)) (node (lf 34637770743823) (lf 9371657641756916432920) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769480) (lf 950352989259120652) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66527500509225) (lf 8707628891700623392780) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5435957263) (lf 3211601) (lf 5435957263) (lf 5435957263)) (node (lf 103915996995749) (lf 113261777895476) (lf 103915996995749) (lf 103915996995749)) (node (lf 62127843434569) (lf 1099000915765919782) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144045712696983726) (lf 1044949469739221006) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10671579275) (lf 3473791) (lf 10671579275) (lf 10671579275)) (node (lf 102816351084699) (lf 86867861372958) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023623) (lf 1099008065611399276) (lf 2023623) (lf 2023623)) (node (lf 13872528070710259515496) (lf 6936777502612443775012) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1597575) (lf 70926889525345) (lf 8560172049193664806954) (lf 1597575)) (node (lf 129204361732267) (lf 86871082516496) (lf 129204361732267) (lf 129204361732267)) (node (lf 125908377247941) (lf 918844281589432392) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 8781587002582412951560) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3260715) (lf 9445795919713545322558) (lf 1138699)) (node (lf 131404458746023) (lf 116558836432926) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 122606552645646) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 7674701295563557027852) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013756563) (lf 3539297) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 109963645616186) (lf 1499191) (lf 1499191)) (node (lf 114912858317001) (lf 1153037514493132842) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577380161132323242088) (lf 9002749779680795328532) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 794655) (lf 13087653934) (lf 794655) (lf 794655)) (node (lf 8389107765) (lf 837756399626174494) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 9445363544462503018504) (lf 14564270233) (lf 14564270233)) (node (lf 16846250171) (lf 8707718976887310499876) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 7010609522600271380530) (lf 4630683653)) (node (lf 59926403964941) (lf 711647908646338576) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503777927) (lf 138546787582048) (lf 15503777927) (lf 15503777927)) (node (lf 7852564549) (lf 936825693675831308) (lf 7852564549) (lf 7852564549))) (node (node (lf 9887797105876965343236) (lf 3424567) (lf 9445804936808404729936) (lf 9887797105876965343236)) (node (lf 92487031301390908245950482) (lf 917544) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960629957) (lf 1062965520469164052) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630956) (lf 9003074034455920082956) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 810731505810817156) (lf 3244399) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642841255) (lf 139651399532616) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 1004417078730031164) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867093) (lf 8707709960891962720276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 55528894308389) (lf 786499) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 1144016568389681192) (lf 8523341883) (lf 8523341883)) (node (lf 1827027) (lf 6272631650169745866760) (lf 1827027) (lf 1827027)) (node (lf 139105067245757) (lf 9003074047650059616292) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2617368583) (lf 3244301) (lf 9445804920315730313266) (lf 2617368583)) (node (lf 130303739125901) (lf 98966247473176) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 1004407179635572744) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274535) (lf 7231862344203410636812) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 3547567) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538661834789) (lf 139649520484396) (lf 33538661834789) (lf 33538661834789)) (node (lf 100948774286038799349235726) (lf 1044951123033391140) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856929839) (lf 1044928579017981966) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 12282224791) (lf 3408249) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 14228062292) (lf 34638576115755) (lf 34638576115755)) (node (lf 680007) (lf 1153044112905076798) (lf 680007) (lf 680007)) (node (lf 1135041812513980596) (lf 6936723459416915230756) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368103) (lf 918841538044854318) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 9297978763947629002798) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369941) (lf 8707610875103090622472) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 9002857875967457067046) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 90119) (lf 70927023841401) (lf 7231970447087142141994) (lf 90119)) (node (lf 1333122667058085924) (lf 116561319559252) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1630403) (lf 9371783759039157452854) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 8781496930589865377800) (lf 942187) (lf 942187))) (node (node (lf 84122371432583) (lf 3326245) (lf 8781713131959281877052) (lf 84122371432583)) (node (lf 61026049777679) (lf 83570937561112) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 1004406080392364044) (lf 13893214411) (lf 13893214411)) (node (lf 15638249700) (lf 6936777489418304241676) (lf 15638249700) (lf 15638249700))) (node (node (lf 5435957257) (lf 3359063) (lf 5435957257) (lf 5435957257)) (node (lf 134702322573461) (lf 138550545711156) (lf 134702322573461) (lf 134702322573461)) (node (lf 62127843434513) (lf 950362886877184042) (lf 62127843434513) (lf 62127843434513)) (node (lf 9372022478413690945710) (lf 1062977062656868366) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 837756402512576650) (lf 9664225296) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227824150620029082) (lf 6715398556030482104350) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288981) (lf 1153052360651571310) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 9002812838871671652388) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 8658034801) (lf 8707800044979138199594) (lf 1335443)) (node (lf 129205167055019) (lf 98965710602256) (lf 129205167055019) (lf 129205167055019)) (node (lf 7822338331541218279556) (lf 954873078608461896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 8781695088973470040072) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3359023) (lf 9445669822222513602628) (lf 10403029131)) (node (lf 1425580) (lf 138549069316126) (lf 1425580) (lf 1425580)) (node (lf 114912724082885) (lf 129757338238990) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 7674728317161321299980) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182836929063844724740) (lf 3309923) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503578662) (lf 12483035194) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 114912791199944) (lf 1004407182454145074) (lf 114912791199944) (lf 114912791199944)) (node (lf 1990771) (lf 6936741465019331723284) (lf 1990771) (lf 1990771))) (node (node (lf 303139) (lf 13087719478) (lf 303139) (lf 303139)) (node (lf 139100906021045) (lf 927828392173748254) (lf 139100906021045) (lf 139100906021045)) (node (lf 761883) (lf 855758700151947272) (lf 761883) (lf 761883)) (node (lf 70926889558077) (lf 8707745998485074772004) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11074084997) (lf 3293443) (lf 8781496953679609561138) (lf 11074084997)) (node (lf 59927477723149) (lf 7600869285471334072336) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535120437257) (lf 139646433427568) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 1152998479010840588) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270329483268) (lf 3178813) (lf 9445804950002544263272) (lf 9887797121270329483268)) (node (lf 133602945179827) (lf 95669054717996) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707854109071898132676) (lf 1004393987374891044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 1153002877057400846) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087049461892) (lf 3375473) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12215287960) (lf 13691125836) (lf 12215287960) (lf 12215287960)) (node (lf 134704738771141) (lf 1062972120223285308) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 8707745989688981749780) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88253503491431971867082756) (lf 983075) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228243487) (lf 113256140750888) (lf 4228243487) (lf 4228243487)) (node (lf 1728715) (lf 7231862342004387381256) (lf 1728715) (lf 1728715)) (node (lf 141304224719037) (lf 6936741474914936373286) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 11208302727) (lf 3211535) (lf 8707718990081450033212) (lf 11208302727)) (node (lf 12684992653) (lf 112160387203096) (lf 12684992653) (lf 12684992653)) (node (lf 114912455598217) (lf 1004417075240370184) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 8781388846397831544844) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 3260741) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987412517) (lf 109962840309806) (lf 64324987412517) (lf 64324987412517)) (node (lf 131405532717255) (lf 1071979317867429924) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856700463) (lf 1062947375842476046) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84122774184073) (lf 3506553) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550600218) (lf 983136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038938879508502) (lf 1098994320709419076) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1135041811574325428) (lf 8707610890496253411364) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 88859811120685952419553314) (lf 954870335600754742) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015642808479) (lf 9371783754641110941742) (lf 105015642808479) (lf 105015642808479)) (node (lf 16980353229) (lf 7231889363602151653384) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634747998) (lf 8560226090190170095654) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1106053) (lf 70927023808609) (lf 8781496949281563050026) (lf 1106053)) (node (lf 32438747504683) (lf 13087211616) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681079912863791333380) (lf 900822187572265018) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 7674701293364533772296) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3260711) (lf 9445831947411052724284) (lf 110510650499205)) (node (lf 11745452199) (lf 94568603549726) (lf 11745452199) (lf 11745452199)) (node (lf 13893197963) (lf 1044951121422778380) (lf 13893197963) (lf 13893197963)) (node (lf 15638233288) (lf 7010609501709550452748) (lf 15638233288) (lf 15638233288))) (node (node (lf 14026940553) (lf 3391835) (lf 14026940553) (lf 14026940553)) (node (lf 12148056213) (lf 112162400469046) (lf 12148056213) (lf 12148056213)) (node (lf 62128917192781) (lf 950367284923760682) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202601) (lf 1153052355081388046) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 122056462254230) (lf 107212585173016) (lf 122056462254230) (lf 122056462254230)) (node (lf 1548349) (lf 9371729702649489375262) (lf 1548349) (lf 1548349)) (node (lf 6510288969) (lf 6051162634893771505672) (lf 6510288969) (lf 6510288969)) (node (lf 17114833147) (lf 7674692301558441803812) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 872488965) (lf 17249059068) (lf 8781695107665167712298) (lf 872488965)) (node (lf 8633913990596238000266) (lf 112159850332176) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1630279) (lf 113257214640206) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 9445795890026731372552) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3227955) (lf 9445795923012080205892) (lf 13624500363)) (node (lf 1409168) (lf 12080021544) (lf 1409168) (lf 1409168)) (node (lf 112713566560397) (lf 1004393986301149204) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 8707800028486463782924) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645284720644) (lf 3309929) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12282388647) (lf 139650460008506) (lf 12282388647) (lf 12282388647)) (node (lf 114912656949392) (lf 1098994319501459506) (lf 114912656949392) (lf 114912656949392)) (node (lf 16443662515) (lf 6936777493816350752788) (lf 16443662515) (lf 16443662515))) (node (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 1135011022429913260) (lf 1144001175227203614) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 614427) (lf 6051198663690790535176) (lf 614427) (lf 614427)) (node (lf 114852675792889672658419772) (lf 8781587017975575740452) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 9445588747533616136242) (lf 13221601413)) (node (lf 11611234469) (lf 7600977371862391160848) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485877828) (lf 1004384089891045384) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676933) (lf 8559955859918876213260) (lf 15906676933) (lf 15906676933))) (node (node (lf 95117487743109) (lf 3244351) (lf 9445831974898843418734) (lf 95117487743109)) (node (lf 133603213631667) (lf 109962706092076) (lf 133603213631667) (lf 133603213631667)) (node (lf 8707854107422429315212) (lf 1004400584444756004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307497500845) (lf 1044925280483049486) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691175943) (lf 3482023) (lf 3691175943) (lf 3691175943)) (node (lf 1474712) (lf 116562057658446) (lf 1474712) (lf 1474712)) (node (lf 9003002018649834406084) (lf 1153037515701092412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 112434676557187076642734132) (lf 8707908119275567382548) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 88255274414894044026257412) (lf 16912769148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705591) (lf 139646433230888) (lf 69823216705591) (lf 69823216705591)) (node (lf 1663131) (lf 8781388844198808289288) (lf 1663131) (lf 1663131)) (node (lf 139104664527069) (lf 8560090982201348735014) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 891803995751907463) (lf 3178773) (lf 8707746011679214305340) (lf 891803995751907463)) (node (lf 130304812884133) (lf 10201464856) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668971721) (lf 1071979315988381704) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 7674593209172499939340) (lf 16040911015) (lf 16040911015))) (node (node (lf 81605370723245044590043146) (lf 3457353) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 64325524299797) (lf 11677728814) (lf 64325524299797) (lf 64325524299797)) (node (lf 1071978771065200838) (lf 1153044111160246308) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 110621361574202983892762670) (lf 936852081955274766) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 119307280490633) (lf 3391869) (lf 119307280490633) (lf 119307280490633)) (node (lf 103916399648923) (lf 16912449648) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023641) (lf 1071979320820219984) (lf 2023641) (lf 2023641)) (node (lf 8523800631) (lf 6936741473815424745508) (lf 8523800631) (lf 8523800631))) (node (node (lf 100617059360903) (lf 109964249792584) (lf 100617059360903) (lf 100617059360903)) (node (lf 860289795624386718) (lf 927837187193028654) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 778271) (lf 9445498652451324379144) (lf 778271) (lf 778271)) (node (lf 141304358985975) (lf 8707908129171172032550) (lf 141304358985975) (lf 141304358985975))))) (node (node (node (node (lf 1597573) (lf 8658083937) (lf 8560145027595900534826) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 138551552344184) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125907840344261) (lf 102262098362426) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 8707745983091911983112) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3457321) (lf 8707800055974254477374) (lf 900799099506311300)) (node (lf 16040452263) (lf 102265185058846) (lf 16040452263) (lf 16040452263)) (node (lf 59928551710789) (lf 1098994316951322636) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960491) (lf 8707709956493916209164) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 12214730806) (lf 134702859460773) (lf 134702859460773)) (node (lf 53331750363153) (lf 1062965521945559082) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 7231862348601457147924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552459926) (lf 11544059948) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064504365) (lf 6863008537417445982238) (lf 33539064504365) (lf 33539064504365)) (node (lf 5973286937) (lf 7231754255613330292744) (lf 5973286937) (lf 5973286937)) (node (lf 17114816755) (lf 9002857874867945439268) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409392645) (lf 2105596) (lf 9003074050948594499626) (lf 1409392645)) (node (lf 24741897609229) (lf 9664593936) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503794375) (lf 1144030862041284692) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 747674506507698188) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217674763) (lf 3391797) (lf 9003056057440805912656) (lf 42334217674763)) (node (lf 32439284424723) (lf 13690830888) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912724033677) (lf 1004406080929234964) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727060930637) (lf 8781695091172493295628) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190661) (lf 3309933) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819292311) (lf 13422559304) (lf 12819292311) (lf 12819292311)) (node (lf 1990867) (lf 1004407183125233724) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 9445534687845413175316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351717) (lf 14228414548) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 94566053412904) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 7674512142180183867400) (lf 1810643) (lf 1810643)) (node (lf 141304224768245) (lf 8781695104366632828964) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 7231862348606289805445) (lf 3293449) (lf 8707908135768241799218) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 86871619387416) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455614661) (lf 950352988990685192) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 6272631652368769122316) (lf 15369543845) (lf 15369543845))) (node (node (lf 774698310208405636) (lf 3440961) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8929043885775664726162) (lf 11543511084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028331806735) (lf 1004407181514620964) (lf 61028331806735) (lf 61028331806735)) (node (lf 1067481769849749676) (lf 936839987327189006) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282175639) (lf 3309941) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 138552290541646) (lf 33539064487979) (lf 33539064487979)) (node (lf 9003002017000365523092) (lf 1044957721847988286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461493) (lf 9445795896623801139220) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1026919682631049378) (lf 109964249595944) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 69823216672799) (lf 900814490990870572) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 6567788562548890320904) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131228) (lf 7674692302657953431590) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 22541666230281) (lf 3326229) (lf 8707800054874742849596) (lf 22541666230281)) (node (lf 1433647) (lf 6862900447727854010392) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769540) (lf 950340894631034892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 6936741460621285212172) (lf 1908841) (lf 1908841))) (node (node (lf 1140973581) (lf 3440975) (lf 1140973581) (lf 1140973581)) (node (lf 12685058227) (lf 139649654702126) (lf 12685058227) (lf 12685058227)) (node (lf 53331750412365) (lf 1004407181648838694) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 1153024867290284046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 139654889193596) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728663) (lf 1062977070374420584) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 8707628904894762926116) (lf 17114783927) (lf 17114783927))) (node (node (lf 819750800901554310) (lf 927853686511222860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1144019320927797406) (lf 1144009971320356910) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 8657838161) (lf 8707664918298619166728) (lf 8657838161) (lf 8657838161)) (node (lf 141304358887615) (lf 9003074048749571244070) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 90117) (lf 9445881518900173848766) (lf 8707664936990316838954) (lf 90117)) (node (lf 57727112241189) (lf 112163273244748) (lf 57727112241189) (lf 57727112241189)) (node (lf 175930450886716) (lf 7822338320538517733428) (lf 175930450886716) (lf 175930450886716)) (node (lf 827459) (lf 7674692286165279014920) (lf 827459) (lf 827459))) (node (node (lf 79791760605864921497911300) (lf 3227941) (lf 8781695117560772362300) (lf 79791760605864921497911300)) (node (lf 61027123585067) (lf 7600896311467144855576) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443753096) (lf 1004396184787566604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 8781415867995595816972) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1140957193) (lf 3244369) (lf 1140957193) (lf 1140957193)) (node (lf 134702859460787) (lf 12080382004) (lf 134702859460787) (lf 134702859460787)) (node (lf 44535523123217) (lf 1153037514224697382) (lf 44535523123217) (lf 44535523123217)) (node (lf 1076488969238724782) (lf 1062963868517138446) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12550660251) (lf 3506559) (lf 12550660251) (lf 12550660251)) (node (lf 138001260109995) (lf 86868935114782) (lf 138001260109995) (lf 138001260109995)) (node (lf 1630359) (lf 1099008066416705644) (lf 1630359) (lf 1630359)) (node (lf 13872528070710259515480) (lf 7674647265562168016932) (lf 13872528070710259515480) (lf 13872528070710259515480)))) (node (node (node (lf 1204363) (lf 8658067569) (lf 8707746001783609655338) (lf 1204363)) (node (lf 102815948431499) (lf 9664004112) (lf 102815948431499) (lf 102815948431499)) (node (lf 117111747289221) (lf 918844282663174216) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 9002947931467330224136) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3309867) (lf 8560226106682844512324) (lf 1006739467)) (node (lf 1071961176664260774) (lf 10603986974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827885064449117683724) (lf 116009885581326) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726059) (lf 8560145011103226118156) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 112162668904506) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858316945) (lf 1153044111562899498) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577380161132323242064) (lf 9445471637450629873684) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 204817) (lf 12080930868) (lf 204817) (lf 204817)) (node (lf 8389107757) (lf 9371783745845017919518) (lf 8389107757) (lf 8389107757)) (node (lf 119311240331416) (lf 738665108095483912) (lf 119311240331416) (lf 119311240331416)) (node (lf 9372081034555501134010) (lf 9445588739837034741796) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 4630814725) (lf 3227907) (lf 7674692309255023198258) (lf 4630814725)) (node (lf 33538124849165) (lf 6641539514444890226704) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486430125394151096454) (lf 139646433427552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 1044912086343335948) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 3473719) (lf 9445831958406169002064) (lf 81000834017446539126980612)) (node (lf 92487031319405306755432466) (lf 983080) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121509793800333) (lf 1062972117538930708) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016382146554406048989228) (lf 9445795892225754628108) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 954846693886673028) (lf 3285391) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968418983) (lf 113263388508236) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 1044951124644003900) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727597867061) (lf 9002857866071852417044) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 55528088969221) (lf 1597536) (lf 55528088969221) (lf 55528088969221)) (node (lf 4228309039) (lf 954873077803057192) (lf 4228309039) (lf 4228309039)) (node (lf 1827019) (lf 6567779555349635563528) (lf 1827019) (lf 1827019)) (node (lf 139105067180221) (lf 9445795905419894161444) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617434119) (lf 3293453) (lf 9445831941913494585394) (lf 2617434119)) (node (lf 12684992677) (lf 100065759117336) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 936823494854443016) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449927719) (lf 7674584201973245181964) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828891648401540) (lf 3178821) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538661834773) (lf 98967723868206) (lf 33538661834773) (lf 33538661834773)) (node (lf 100949364644900102929432590) (lf 1044957720103157796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856897071) (lf 1062942977795899406) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12282159239) (lf 3424633) (lf 12282159239) (lf 12282159239)) (node (lf 94902964506261946789871642) (lf 138552693194836) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 974919) (lf 950373883738456132) (lf 974919) (lf 974919)) (node (lf 1135041812513849524) (lf 7010510435711887654948) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 30239724216359) (lf 954870335063883822) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911243935) (lf 9371765740242601426990) (lf 105015911243935) (lf 105015911243935)) (node (lf 8389369933) (lf 8781397851398063046664) (lf 8389369933) (lf 8389369933)) (node (lf 9445872510601273245884) (lf 9445579733737291612198) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 155659) (lf 70927023841393) (lf 7674692304856976687146) (lf 155659)) (node (lf 1333122667058085896) (lf 116561319690324) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1663171) (lf 1144014369366736950) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 9002857859474782650376) (lf 876611) (lf 876611))) (node (node (lf 110510650499207) (lf 3162407) (lf 9003074060844199149628) (lf 110510650499207)) (node (lf 61027123585039) (lf 1143997876692320280) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772262603) (lf 950363984375562252) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 8560090967907697573900) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731940489) (lf 3424599) (lf 9731940489) (lf 9731940489)) (node (lf 12685058213) (lf 139650057355316) (lf 12685058213) (lf 12685058213)) (node (lf 53331750395977) (lf 1004406082405629994) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946281) (lf 1153049056546455566) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 13087408144) (lf 1302559) (lf 1302559)) (node (lf 9224227824150619963546) (lf 6862972508620426952734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973385289) (lf 1153052361456877678) (lf 5973385289) (lf 5973385289)) (node (lf 8523849851) (lf 9445534696641506197540) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1597587) (lf 8658034785) (lf 8781587021274110623786) (lf 1597587)) (node (lf 6862972516324592599178) (lf 100065222246416) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8412634141899923931268) (lf 927853679867445324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 9003056017858387312648) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3522863) (lf 8707908145663846449220) (lf 11476770955)) (node (lf 11678351504) (lf 139648580960286) (lf 11678351504) (lf 11678351504)) (node (lf 130306155323595) (lf 140752454680590) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 8560172032700990390284) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981044251920580612) (lf 3342691) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503578646) (lf 12483166266) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 941365585509941392) (lf 950367285460631602) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7852679219) (lf 8560054943508725055508) (lf 7852679219) (lf 7852679219))) (node (node (lf 319523) (lf 12483584058) (lf 319523) (lf 319523)) (node (lf 139100906021037) (lf 954849990474891294) (lf 139100906021037) (lf 139100906021037)) (node (lf 1007699) (lf 936823494652575752) (lf 1007699) (lf 1007699)) (node (lf 70926889492541) (lf 9445615761434799013924) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 9002857882564526833714) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 7527172381168909221904) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 48933166948361) (lf 1144052852273938552) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241477) (lf 6051198665889813790732) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743115) (lf 3244349) (lf 9445831971600308535400) (lf 95117487743115)) (node (lf 102816485367955) (lf 98967589650476) (lf 102816485367955) (lf 102816485367955)) (node (lf 8117504253868195217548) (lf 950352990869733412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 765702099425329166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087250813060) (lf 3408241) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1491124) (lf 13691191372) (lf 1491124) (lf 1491124)) (node (lf 119311307415701) (lf 1071979319478042684) (lf 119311307415701) (lf 119311307415701)) (node (lf 112434676557187077582389300) (lf 8707800032884510294036) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 88255274414894044227608610) (lf 1335416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523341871) (lf 113257214492712) (lf 8523341871) (lf 8523341871)) (node (lf 2056403) (lf 7674584199774221926408) (lf 2056403) (lf 2056403)) (node (lf 141304224653533) (lf 8560054953404329705510) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13355786375) (lf 3244303) (lf 9445588753031174275132) (lf 13355786375)) (node (lf 15906349229) (lf 113259898847256) (lf 15906349229) (lf 15906349229)) (node (lf 128107668906181) (lf 1044957718224109576) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 9002749775282748817420) (lf 15638257831) (lf 15638257831))) (node (node (lf 81604190059559036492267526) (lf 3293509) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64324987412501) (lf 112161863598126) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092566125297862) (lf 1098994318561935396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438094895) (lf 1153019369732063246) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10268893333) (lf 3539321) (lf 10268893333) (lf 10268893333)) (node (lf 105016045559987) (lf 16912449632) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777875) (lf 1153044113307729988) (lf 1777875) (lf 1777875)) (node (lf 2023543) (lf 8781397866791225835556) (lf 2023543) (lf 2023543))) (node (node (lf 88859811084653856798556166) (lf 918844288233209928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833775) (lf 7600977388355065577518) (lf 140200551833775) (lf 140200551833775)) (node (lf 794719) (lf 7674611221371986198536) (lf 794719) (lf 794719)) (node (lf 115457138711704186634616894) (lf 8707800042780114944038) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1138821) (lf 8658083961) (lf 9002857878166480322602) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 138551552344160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115941660810297348) (lf 9371864826031473524794) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 8560145008904202862600) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3309863) (lf 7674728344649111994430) (lf 110511187370117)) (node (lf 12819226795) (lf 95668115193886) (lf 12819226795) (lf 12819226795)) (node (lf 15772246155) (lf 1062965519932293132) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 7231970430594467725324) (lf 1925227) (lf 1925227))) (node (node (lf 114358941221000) (lf 3318163) (lf 114358941221000) (lf 114358941221000)) (node (lf 16443154597) (lf 113261912113206) (lf 16443154597) (lf 16443154597)) (node (lf 53331750395921) (lf 950373881993625642) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913489) (lf 6272631656766815633428) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 999903581552459926) (lf 10940039198) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094124085) (lf 7822230222052832739358) (lf 4094124085) (lf 4094124085)) (node (lf 8120967257) (lf 6272523563778688778248) (lf 8120967257) (lf 8120967257)) (node (lf 16980599027) (lf 8560136017098110894116) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409359877) (lf 17249059068) (lf 9003056036550084984874) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 113259361976336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302198343) (lf 1144027563506270286) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 9445804897225986129928) (lf 7315726437) (lf 7315726437))) (node (node (lf 909820593553113227) (lf 3277107) (lf 9445804930211334963268) (lf 909820593553113227)) (node (lf 1466419) (lf 12214255656) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 950352989795991572) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722712141) (lf 8781587004781436207116) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 99516071190675) (lf 3342697) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388631) (lf 112163608428616) (lf 12282388631) (lf 12282388631)) (node (lf 696403) (lf 1153037515030003762) (lf 696403) (lf 696403)) (node (lf 16846348531) (lf 7674647256766074994708) (lf 16846348531) (lf 16846348531))) (node (node (lf 1368227) (lf 13691543628) (lf 1368227) (lf 1368227)) (node (lf 138551150198964) (lf 86869472575518) (lf 138551150198964) (lf 138551150198964)) (node (lf 1007643) (lf 6124985639985762959368) (lf 1007643) (lf 1007643)) (node (lf 114852675792889672658288700) (lf 9002947946860493013028) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074183301) (lf 3178761) (lf 8707746006181656166450) (lf 11074183301)) (node (lf 12684992683) (lf 918813496337596432) (lf 12684992683) (lf 12684992683)) (node (lf 99135754527523827993837576) (lf 950349690455752712) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676901) (lf 8707529812508821061644) (lf 15906676901) (lf 15906676901))) (node (node (lf 112709673787525) (lf 3350935) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602945163411) (lf 112161729380396) (lf 133602945163411) (lf 133602945163411)) (node (lf 8707854109071898083468) (lf 950362886474530852) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 1062939679260966926) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893331) (lf 3506545) (lf 10268893331) (lf 10268893331)) (node (lf 1531963) (lf 13825212494) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 1153044112770859068) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 9003056024455457079316) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99517413499013) (lf 16913031292) (lf 99517413499013) (lf 99517413499013)) (node (lf 69823216705583) (lf 139646433361960) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056347) (lf 9002749773083725561864) (lf 2056347) (lf 2056347)) (node (lf 139104664527037) (lf 8707664934791293583398) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122313) (lf 3227925) (lf 8781532987974186729532) (lf 1122313)) (node (lf 130303739076749) (lf 10201530392) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 1099000913752653832) (lf 119311039013001) (lf 119311039013001)) (node (lf 16577781927) (lf 8560036924712169029644) (lf 16577781927) (lf 16577781927))) (node (node (lf 81605370723245044590043142) (lf 3490121) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 64324987297813) (lf 11677859886) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978770998051014) (lf 950352991003951142) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140203773485263) (lf 1044938474622779406) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14563877013) (lf 3416479) (lf 14563877013) (lf 14563877013)) (node (lf 138001394393267) (lf 17046683760) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777815) (lf 1153037517043269712) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 7010528450110397169700) (lf 17114783987) (lf 17114783987))) (node (node (lf 127005875364007) (lf 109964249923656) (lf 127005875364007) (lf 127005875364007)) (node (lf 1144019321196298414) (lf 95665028595758) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1827023) (lf 6936777487219280986120) (lf 1827023) (lf 1827023)) (node (lf 141304358985967) (lf 8781695105466144456742) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1138823) (lf 70926889590897) (lf 8707718980185845383210) (lf 1138823)) (node (lf 90068884532267569981440010) (lf 83572547584016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713432342661) (lf 102262635364410) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 9002893888271801679880) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3162411) (lf 8781587032269226901566) (lf 900803497552822404)) (node (lf 16040583343) (lf 109961766567966) (lf 16040583343) (lf 16040583343)) (node (lf 59928820162629) (lf 1153037512479866892) (lf 59928820162629) (lf 59928820162629)) (node (lf 7181262891) (lf 8781496932788888633356) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403094675) (lf 3473761) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 12214796342) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843385361) (lf 1062972119015325738) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084186193) (lf 7674584206371291693076) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 253977) (lf 13087637548) (lf 253977) (lf 253977)) (node (lf 68723570860085) (lf 9371765731446508404766) (lf 68723570860085) (lf 68723570860085)) (node (lf 8120901657) (lf 7674476113383164837896) (lf 8120901657) (lf 8120901657)) (node (lf 17114816747) (lf 9445579732637779984420) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483134469) (lf 3162371) (lf 9445795908718429044778) (lf 2483134469)) (node (lf 59926403964965) (lf 9664659472) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 8053981280) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 765688905285615628) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3424565) (lf 9445777915210640457808) (lf 42334217707533)) (node (lf 63225878470707) (lf 13825065000) (lf 63225878470707) (lf 63225878470707)) (node (lf 130306960662733) (lf 1004407180440879124) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930605) (lf 9003056020057410568204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235077) (lf 3342701) (lf 117108257235077) (lf 117108257235077)) (node (lf 16577454263) (lf 13422690376) (lf 16577454263) (lf 16577454263)) (node (lf 1728659) (lf 950367286131720252) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 7231970434992514236436) (lf 2007157) (lf 2007157))) (node (node (lf 29140078370853) (lf 14228676692) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341815) (lf 900818886352863272) (lf 4228341815) (lf 4228341815)) (node (lf 1810635) (lf 8707529810309797806088) (lf 1810635) (lf 1810635)) (node (lf 141304224768237) (lf 9003056033251550101540) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1105927) (lf 3326217) (lf 9445777898717966041138) (lf 1105927)) (node (lf 95119232770189) (lf 10200875032) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 1004400582565707784) (lf 128106595147973) (lf 128106595147973)) (node (lf 9003074085041038983332) (lf 6567779557548658819084) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918813498284261508) (lf 3473729) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8929061900174174208146) (lf 11543642156) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 43435743043599) (lf 950367284521107492) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135037413930401964) (lf 1044926379994693646) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10671546515) (lf 3342709) (lf 10671546515) (lf 10671546515)) (node (lf 33539064487963) (lf 139651802185806) (lf 33539064487963) (lf 33539064487963)) (node (lf 729159) (lf 1062972120357503038) (lf 729159) (lf 729159)) (node (lf 139104664330421) (lf 9445804903823055896596) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1026915284114751620) (lf 112163272884264) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 96114251522628260181950494) (lf 900814491527741484) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510321741) (lf 6936723444023752441864) (lf 6510321741) (lf 6510321741)) (node (lf 9445872513900345131196) (lf 8560136018197622521894) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 40134926016521) (lf 3359007) (lf 8781587031169715273788) (lf 40134926016521)) (node (lf 34637770743847) (lf 711652310450946072) (lf 34637770743847) (lf 34637770743847)) (node (lf 7969930299079227113608) (lf 950349690724188172) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66528037642313) (lf 7010528436916257636364) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898509) (lf 3457359) (lf 44531361898509) (lf 44531361898509)) (node (lf 12148170917) (lf 102266661453876) (lf 12148170917) (lf 12148170917)) (node (lf 62127843434573) (lf 1044957720237375526) (lf 62127843434573) (lf 62127843434573)) (node (lf 131407143362735) (lf 936853181466918926) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 3959676955) (lf 3383707) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276699) (lf 837756396002148382) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827015) (lf 1153049062116687976) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 8781415881189735350308) (lf 16577781943) (lf 16577781943))) (node (node (lf 1035927981531652258) (lf 954875282128011340) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 516157) (lf 1135002771931463726) (lf 516157) (lf 516157)) (node (lf 106390194929471084095537232) (lf 9002812823478508863496) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 140204578824383) (lf 9445795906519405789222) (lf 140204578824383) (lf 140204578824383)))))) (node (node (node (node (node (lf 155653) (lf 9408965512754617893054) (lf 9445534699940041080874) (lf 155653)) (node (lf 57727112241161) (lf 1144026468625399884) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 98963563479092) (lf 565315) (lf 565315)) (node (lf 876647) (lf 8560136001704948105224) (lf 876647) (lf 876647))) (node (node (lf 79791760605869320014209030) (lf 3260709) (lf 9003056046445689634876) (lf 79791760605869320014209030)) (node (lf 61026049810447) (lf 7822320290746845429784) (lf 61026049810447) (lf 61026049810447)) (node (lf 1663051) (lf 950357387305697292) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 9002776796880513089548) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 44531361882121) (lf 3342673) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517816152213) (lf 12080513076) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192783) (lf 1153044111294464038) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696787118) (lf 1071971067906097166) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 12550627475) (lf 3539327) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 86869471985694) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023575) (lf 1153051261139943532) (lf 2023575) (lf 2023575)) (node (lf 13872528070710259417176) (lf 8560090981101837107236) (lf 13872528070710259417176) (lf 13872528070710259417176)))) (node (node (node (lf 1335435) (lf 8658067553) (lf 9445615764733333897258) (lf 1335435)) (node (lf 129205167038635) (lf 94567664025616) (lf 129205167038635) (lf 129205167038635)) (node (lf 125908377182341) (lf 927851480844189768) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925315) (lf 9445669789237164769288) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3326251) (lf 8707800059272789360708) (lf 2885787659)) (node (lf 11745468561) (lf 10604118046) (lf 11745468561) (lf 11745468561)) (node (lf 100344827939109294114947084) (lf 116011093688334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 8707718963693170966540) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 3195235) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 113262180548666) (lf 65424633258023) (lf 65424633258023)) (node (lf 114912858284177) (lf 950362887414054962) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577380161132323209296) (lf 8560036929110215540756) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 794649) (lf 13087703092) (lf 794649) (lf 794649)) (node (lf 11658900734477227950124) (lf 900806794409476126) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 761931) (lf 747672307484442632) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 7674728330355460833316) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 8560136024794692288562) (lf 9463472261)) (node (lf 59927477723173) (lf 711647912404434960) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 1144052852273938528) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 1062926485121253388) (lf 6778560549) (lf 6778560549))) (node (node (lf 9887797121270329483274) (lf 3359035) (lf 9003074085033454960744) (lf 9887797121270329483274)) (node (lf 102816619602099) (lf 16912449576) (lf 102816619602099) (lf 102816619602099)) (node (lf 130305886822541) (lf 1153037513016737812) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824868412175078228012) (lf 9445804899425009385484) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 954862087250813074) (lf 3309935) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 1044957721713770556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306045013) (lf 9445579723841686962196) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 29140078338053) (lf 1335408) (lf 29140078338053) (lf 29140078338053)) (node (lf 4228309023) (lf 109957605818408) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 6936714436824497684488) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 9445804912619148918820) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3326221) (lf 7231979464182001549372) (lf 4765048839)) (node (lf 11611185293) (lf 102264782405656) (lf 11611185293) (lf 11611185293)) (node (lf 119311039013061) (lf 950373879711924232) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 8560027917512914272268) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 3195205) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524299827) (lf 100067235512366) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858300615) (lf 1062965521542905892) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 1071950177184858126) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 139652204838996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 581655) (lf 1044951125180874820) (lf 581655) (lf 581655)) (node (lf 1103514964915290292) (lf 7674593222366639472676) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30239724199943) (lf 107214464221236) (lf 30239724199943) (lf 30239724199943)) (node (lf 140200551866543) (lf 837765194645454894) (lf 140200551866543) (lf 140200551866543)) (node (lf 14832804045) (lf 9445480638052814864392) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 8560145025396877279270) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548883) (lf 8658083965) (lf 8560136020396645777450) (lf 548883)) (node (lf 1333122667058069512) (lf 1144030866671910996) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1613893) (lf 7600959380553625829434) (lf 1613893) (lf 1613893)) (node (lf 942147) (lf 9445579717244617195528) (lf 942147) (lf 942147))) (node (node (lf 110511187370119) (lf 3211559) (lf 9445795918614033694780) (lf 110511187370119)) (node (lf 11142328850567594852390) (lf 1143997876692451352) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13758980235) (lf 1004407179904008204) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 8707664920497642422284) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 114908697043081) (lf 3490135) (lf 114908697043081) (lf 114908697043081)) (node (lf 12685058197) (lf 102266795671606) (lf 12685058197) (lf 12685058197)) (node (lf 62127843418185) (lf 950363986388828202) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202605) (lf 1099008059235991566) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4228112399) (lf 10939990040) (lf 4228112399) (lf 4228112399)) (node (lf 9224218816401005428890) (lf 7527055295275178770462) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901717) (lf 1153055659186454644) (lf 8120901717) (lf 8120901717)) (node (lf 8389615675) (lf 7010609514903689986084) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 7158066364012550996100) (lf 8657969249) (lf 9445669807928862441514) (lf 7158066364012550996100)) (node (lf 8633913991695816810658) (lf 102264245534736) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8412670170696942895236) (lf 927853680941187148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 9445777875628221857800) (lf 1597603) (lf 1597603))) (node (node (lf 13624254603) (lf 3162419) (lf 9445777908613570691140) (lf 13624254603)) (node (lf 11678351504) (lf 11543085096) (lf 11678351504) (lf 11678351504)) (node (lf 114912724082829) (lf 950349691261059092) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 9445615748240659480588) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840614172431630340) (lf 3211625) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544503480342) (lf 12483231802) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 114912791199888) (lf 1062965522482430002) (lf 114912791199888) (lf 114912791199888)) (node (lf 16577896691) (lf 8707628896098669903892) (lf 16577896691) (lf 16577896691))) (node (node (lf 352291) (lf 13087752250) (lf 352291) (lf 352291)) (node (lf 139100905971885) (lf 9298113863140357341214) (lf 139100905971885) (lf 139100905971885)) (node (lf 679963) (lf 1044909887320080392) (lf 679963) (lf 679963)) (node (lf 68727329366077) (lf 8560226089090658467876) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000375941) (lf 3326211) (lf 9445579740334361378866) (lf 10000375941)) (node (lf 11068532865973856059404) (lf 7600959357463881646096) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259970569) (lf 950336496316022792) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241445) (lf 6936642381429482881036) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787531) (lf 3277117) (lf 9445804952201567518828) (lf 112709673787531)) (node (lf 133602810945683) (lf 100067101294636) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707800064226900869260) (lf 1004396186398179364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127590605) (lf 846766893925957646) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691192343) (lf 3441009) (lf 3691192343) (lf 3691192343)) (node (lf 12215287960) (lf 138552156323916) (lf 12215287960) (lf 12215287960)) (node (lf 121510330671253) (lf 1098994320172548156) (lf 121510330671253) (lf 121510330671253)) (node (lf 112434528969722038816768052) (lf 9002947938064399990804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 88255274378863047984037892) (lf 983107) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341855) (lf 7516979240) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 8560027915313891016712) (lf 1728667) (lf 1728667)) (node (lf 141304224653501) (lf 8707628905994274553894) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 11208417415) (lf 3293455) (lf 7674728343549600366652) (lf 11208417415)) (node (lf 15906218125) (lf 116558433779736) (lf 15906218125) (lf 15906218125)) (node (lf 119310502109321) (lf 1062965519663857672) (lf 119310502109321) (lf 119310502109321)) (node (lf 16577847527) (lf 9445471633052583362572) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370651179753903570950) (lf 3342661) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538661720085) (lf 113261375242286) (lf 33538661720085) (lf 33538661720085)) (node (lf 999913480378728646) (lf 1099000915631702052) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 110621361578709332567834670) (lf 855787287454646286) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10268893321) (lf 3187075) (lf 10268893321) (lf 10268893321)) (node (lf 105016045559979) (lf 17046683744) (lf 105016045559979) (lf 105016045559979)) (node (lf 1827033) (lf 1062965524495695952) (lf 1827033) (lf 1827033)) (node (lf 8523817079) (lf 9445480653445977653284) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120682653817520134) (lf 927851487487967304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551833759) (lf 918829987938271278) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 8560054936911655288840) (lf 778319) (lf 778319)) (node (lf 115457138711704186097745982) (lf 8781587019075087368230) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1204357) (lf 70927023743073) (lf 9445579735936314867754) (lf 1204357)) (node (lf 90068884532267570048622626) (lf 13087211632) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 97926681115943859833552900) (lf 927843784262795322) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 9445588724443871952904) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 3326247) (lf 8560172060188781084734) (lf 110511187435657)) (node (lf 16040452267) (lf 98966650126366) (lf 16040452267) (lf 16040452267)) (node (lf 8634004080183119200394) (lf 1062972117002059788) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 7674692288364302270476) (lf 7449976939) (lf 7449976939))) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 16443154581) (lf 116560447045686) (lf 16443154581) (lf 16443154581)) (node (lf 62127843418129) (lf 1004417077522071594) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084202577) (lf 6567779561946705330196) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 122058542669978) (lf 13087522846) (lf 122058542669978) (lf 122058542669978)) (node (lf 4094124077) (lf 810734802398773278) (lf 4094124077) (lf 4094124077)) (node (lf 6510288921) (lf 6936606350433440595976) (lf 6510288921) (lf 6510288921)) (node (lf 16980599019) (lf 8707709969688055742500) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483101701) (lf 17249059068) (lf 9445777894319919530026) (lf 2483101701)) (node (lf 1417261) (lf 116557896908816) (lf 1417261) (lf 1417261)) (node (lf 6912811079) (lf 1144027563506401358) (lf 6912811079) (lf 6912811079)) (node (lf 7852597349) (lf 9445831918823750402056) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3309875) (lf 9445831951809099235396) (lf 1155085)) (node (lf 32439284441139) (lf 12482723880) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510062301381) (lf 950357387842568212) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930661) (lf 9445669791436188024844) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117108257235091) (lf 3178861) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388723) (lf 113263120072776) (lf 16577388723) (lf 16577388723)) (node (lf 1745107) (lf 1153044112099770418) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 8707664924895688933396) (lf 16577880243) (lf 16577880243))) (node (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 138551150198956) (lf 1144001175227334686) (lf 138551150198956) (lf 138551150198956)) (node (lf 104576584825608356753915930) (lf 6567707497755597504520) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672121417788) (lf 9445669804630327558180) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221666949) (lf 3211529) (lf 9002947954557074407474) (lf 13221666949)) (node (lf 11611234445) (lf 927820695592353808) (lf 11611234445) (lf 11611234445)) (node (lf 99135754527527676485877768) (lf 1004392885984198664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 9445399575458545303564) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3375425) (lf 112711552868493) (lf 112711552868493)) (node (lf 6863008549520194945170) (lf 113261241024556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1695823) (lf 1004406082002976804) (lf 1695823) (lf 1695823)) (node (lf 1135037413930598604) (lf 1153011673150554126) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671562903) (lf 3178869) (lf 10671562903) (lf 10671562903)) (node (lf 34638710399027) (lf 13825343566) (lf 34638710399027) (lf 34638710399027)) (node (lf 9003002018649834406036) (lf 1004410481794383934) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 9445777882225291624468) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 125906229436549) (lf 17046986878) (lf 125906229436549) (lf 125906229436549)) (node (lf 34638307647519) (lf 139646433427496) (lf 34638307647519) (lf 34638307647519)) (node (lf 9224371956932425629850) (lf 9445471630853560107016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664395965) (lf 7010609516003201613862) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 40134925950983) (lf 3277077) (lf 9445615774628938547260) (lf 40134925950983)) (node (lf 130304812884109) (lf 138548666662936) (lf 130304812884109) (lf 130304812884109)) (node (lf 128107132035209) (lf 1153037512211431432) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 9445480640251838119948) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3391821) (lf 1187857) (lf 1187857)) (node (lf 11363716799950764785700) (lf 11677925422) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1712209) (lf 1004400584578973734) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1062952873400696846) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14563877001) (lf 3441021) (lf 14563877001) (lf 14563877001)) (node (lf 103916399583387) (lf 16912449656) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728711) (lf 1153044114113036368) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 7674611236765148987428) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005338427527) (lf 109964249989192) (lf 127005338427527) (lf 127005338427527)) (node (lf 1144019321196298398) (lf 1135002771931267118) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2089183) (lf 7674647250169005228040) (lf 2089183) (lf 2089183)) (node (lf 141304358985919) (lf 9003056034351061729318) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 1204359) (lf 70926889590881) (lf 9445588743135569625130) (lf 1204359)) (node (lf 102816082665643) (lf 5829855753602429288464) (lf 102816082665643) (lf 102816082665643)) (node (lf 125908377215173) (lf 1144016568390123578) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 8560226073697495678984) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609030) (lf 3195179) (lf 9445669818923978719294) (lf 900803498022609030)) (node (lf 131403384971431) (lf 112160789856286) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388872717) (lf 1153044109549633548) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 9002857861673805905932) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 3490145) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 138550679928886) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192721) (lf 1071972721200316458) (lf 62128917192721) (lf 62128917192721)) (node (lf 70926084153425) (lf 8560027921910960783380) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 6509813785) (lf 11678277678) (lf 6509813785) (lf 6509813785)) (node (lf 68723570860077) (lf 7600896314765679738910) (lf 68723570860077) (lf 68723570860077)) (node (lf 14564368585) (lf 8559919828922833928200) (lf 14564368585) (lf 14564368585)) (node (lf 17114816699) (lf 7674701308757696561188) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630618117) (lf 3187075) (lf 9445804915917683802154) (lf 4630618117)) (node (lf 33538124898317) (lf 138548129792016) (lf 33538124898317) (lf 33538124898317)) (node (lf 15503843527) (lf 138546787516512) (lf 15503843527) (lf 15503843527)) (node (lf 7315693637) (lf 846753699786244108) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217674757) (lf 3359031) (lf 9003074071839315427408) (lf 42334217674757)) (node (lf 92484965266054652776169490) (lf 14227767336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121510062301325) (lf 950367283447365652) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722466349) (lf 9445777877827245113356) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136316053) (lf 3162479) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282290327) (lf 13422755912) (lf 12282290327) (lf 12282290327)) (node (lf 1744981) (lf 1004410481660166204) (lf 1744981) (lf 1744981)) (node (lf 66528306159701) (lf 7674692292762348781588) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 24741763391493) (lf 786467) (lf 24741763391493) (lf 24741763391493)) (node (lf 4228341807) (lf 98963563118632) (lf 4228341807) (lf 4228341807)) (node (lf 2056413) (lf 9002677715489687502856) (lf 2056413) (lf 2056413)) (node (lf 141304224768189) (lf 9445777891021384646692) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1006706695) (lf 3178765) (lf 9003074055346641010738) (lf 1006706695)) (node (lf 130303739125925) (lf 94568200896536) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 950362884595482632) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 6936714439023520940044) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3506497) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929061901273685835922) (lf 11543707692) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 61028197523471) (lf 950373881590972452) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413527748780) (lf 846770192460890126) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12282159251) (lf 3252619) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 14227865684) (lf 67624059232307) (lf 67624059232307)) (node (lf 974937) (lf 1071979319612260414) (lf 974937) (lf 974937)) (node (lf 134705544077493) (lf 9445831925420820168724) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1026919682161262724) (lf 13087146024) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 105015911309487) (lf 7822338316140471222316) (lf 105015911309487) (lf 105015911309487)) (node (lf 8389402717) (lf 7010510420318724866056) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 8707709970787567370278) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 40134926082057) (lf 3490079) (lf 9002947960054632546364) (lf 40134926082057)) (node (lf 25841409253391) (lf 711652312061558808) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 1004392886252634124) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642281) (lf 7674611223571009454092) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973577) (lf 3490127) (lf 1140973577) (lf 1140973577)) (node (lf 12148170901) (lf 109963242962996) (lf 12148170901) (lf 12148170901)) (node (lf 44535523155985) (lf 1062965521677123622) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203773255855) (lf 1153025966801928206) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3959644179) (lf 3408255) (lf 3959644179) (lf 3959644179)) (node (lf 105015911211163) (lf 900806791724859422) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023647) (lf 1153049062921994344) (lf 2023647) (lf 2023647)) (node (lf 1144050111280365750) (lf 9002776810074652622884) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1035923583015338118) (lf 954875284275494988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8657559613) (lf 9372080992216517935150) (lf 8657559613) (lf 8657559613)) (node (lf 843877) (lf 9445534681248343408648) (lf 843877) (lf 843877)) (node (lf 9445881521099734106334) (lf 9445804913718660546598) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 548869) (lf 2105473) (lf 7010609518202224869418) (lf 548869)) (node (lf 57727112224777) (lf 113262784675918) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 98964100481076) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 8707709954294892953608) (lf 942183) (lf 942183))) (node (node (lf 79791760605869320014209028) (lf 3309861) (lf 9445777904215524180028) (lf 79791760605869320014209028)) (node (lf 34637770711055) (lf 927825093638864920) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 950362884863918092) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 9445498654650347634700) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957261) (lf 3391829) (lf 5435957261) (lf 5435957261)) (node (lf 134702322573477) (lf 12080578612) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412305) (lf 950357389318963242) (lf 53331750412305) (lf 53331750412305)) (node (lf 1144045712428351662) (lf 1153035862406725646) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12550627467) (lf 10939924496) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 1144001175226744862) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002143725928598) (lf 1153051261945249900) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13872528070710125199448) (lf 8707664933691781955620) (lf 13872528070710125199448) (lf 13872528070710125199448)))) (node (node (node (lf 1597579) (lf 70926621089889) (lf 8560226092389193351210) (lf 1597579)) (node (lf 102816082649227) (lf 95667175669776) (lf 102816082649227) (lf 102816082649227)) (node (lf 8412670172896167502018) (lf 927851481917931592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 8707908112678497615880) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3391789) (lf 8781587035567761784900) (lf 2885804043)) (node (lf 11678351504) (lf 10604183582) (lf 11678351504) (lf 11678351504)) (node (lf 100344827939109294114897932) (lf 122608297689102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 9445588726642895208460) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801122323) (lf 3228003) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437260579116744491030) (lf 116560715481146) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 114912724066449) (lf 1004406082942500914) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577380161132188991568) (lf 8707610881700160389140) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 794641) (lf 12215148598) (lf 794641) (lf 794641)) (node (lf 103916399665325) (lf 900806794946347038) (lf 103916399665325) (lf 103916399665325)) (node (lf 1007709) (lf 846751500762988552) (lf 1007709) (lf 1007709)) (node (lf 70926889558125) (lf 8560172045895129923620) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 8707709977384637136946) (lf 10000343173)) (node (lf 59926403915789) (lf 6715398548333900709904) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874309) (lf 138546787582064) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 1071933684510212108) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887797121270128132100) (lf 3391803) (lf 9445795942803289505896) (lf 9887797121270128132100)) (node (lf 100617462112403) (lf 17046683688) (lf 100617462112403) (lf 100617462112403)) (node (lf 130306960629901) (lf 1153044110086504468) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 9445831921022773657612) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230218758660702340) (lf 3342703) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12282405017) (lf 13690994764) (lf 12282405017) (lf 12282405017)) (node (lf 102762974726248130400632852) (lf 1062965523153518652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305913909) (lf 9445588731040941719572) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 55528894341157) (lf 1597552) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341879) (lf 109958679560232) (lf 8523341879) (lf 8523341879)) (node (lf 1826971) (lf 7010501413119470108680) (lf 1826971) (lf 1826971)) (node (lf 141304224719069) (lf 9445831934216913190948) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10134560903) (lf 3162383) (lf 8560145037491505184828) (lf 10134560903)) (node (lf 15906218149) (lf 109961363914776) (lf 15906218149) (lf 15906218149)) (node (lf 128107132035269) (lf 936823495659749384) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 8707601870102859120652) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863536651) (lf 3227973) (lf 43433863536651) (lf 43433863536651)) (node (lf 29140480991253) (lf 102266258800686) (lf 29140480991253) (lf 29140480991253)) (node (lf 131405666967751) (lf 1062972118612672548) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574767) (lf 1153014971685486606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1677893641) (lf 3473785) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550665754) (lf 917600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974871) (lf 1062965523690389572) (lf 974871) (lf 974871)) (node (lf 9298262528114529304756) (lf 8560036937906308562980) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 88858040197222780681601030) (lf 918841538581725238) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866527) (lf 837765195719196718) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353237) (lf 6936741458422261956616) (lf 16980353237) (lf 16980353237)) (node (lf 70927023726655) (lf 9445615762534310641702) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70927023808625) (lf 8707709972986590625834) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 13087146080) (lf 1400875) (lf 1400875)) (node (lf 46734412161093) (lf 900822186498523194) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 7231979435594699227144) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3227943) (lf 9445804925813288452156) (lf 84122371432581)) (node (lf 11142328850567594852366) (lf 10603528222) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 15772278987) (lf 950367282910494732) (lf 15772278987) (lf 15772278987)) (node (lf 15638249672) (lf 9445534683447366664204) (lf 15638249672) (lf 15638249672))) (node (node (lf 14026940557) (lf 3359067) (lf 14026940557) (lf 14026940557)) (node (lf 16443220149) (lf 109963377180726) (lf 16443220149) (lf 16443220149)) (node (lf 44535388905489) (lf 1004407181917274154) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856946257) (lf 1153051255569743886) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 86441664369572064459407374) (lf 13087473688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 9297942726354516951070) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973385241) (lf 1153055659991761012) (lf 5973385241) (lf 5973385241)) (node (lf 8523833403) (lf 7231970443788607258660) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1089541) (lf 17249059068) (lf 8707908131370195288106) (lf 1089541)) (node (lf 8633859947400709554314) (lf 109960827043856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172895966150788) (lf 1135019264605814860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 9003074032256896827400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 3195187) (lf 9003074065242245660740) (lf 11476885643)) (node (lf 1425552) (lf 11677319208) (lf 1425552) (lf 1425552)) (node (lf 130305886871749) (lf 1004392886789505044) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 8560226075896518934540) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645083369476) (lf 3228009) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292339) (lf 138550948364346) (lf 12819292339) (lf 12819292339)) (node (lf 114912791167120) (lf 1062972119552196658) (lf 114912791167120) (lf 114912791167120)) (node (lf 16846332147) (lf 9445498659048394145812) (lf 16846332147) (lf 16846332147))) (node (node (lf 417827) (lf 13423108168) (lf 417827) (lf 417827)) (node (lf 103916332548268) (lf 86869472444446) (lf 103916332548268) (lf 103916332548268)) (node (lf 1007691) (lf 1152996279987585032) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658419804) (lf 8707800041680603316260) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8707718984583891894322) (lf 11074117765)) (node (lf 11068532865973856010252) (lf 900799097828081680) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874249) (lf 1004379691844468744) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 7231790286609372577804) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 3309885) (lf 9445831973799331790956) (lf 112711552835723)) (node (lf 102816619585683) (lf 102266124582956) (lf 102816619585683) (lf 102816619585683)) (node (lf 8707854109071898132620) (lf 950357388916310052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590573) (lf 936838887815544846) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691241495) (lf 3457393) (lf 3691241495) (lf 3691241495)) (node (lf 1491096) (lf 139651667968076) (lf 1491096) (lf 1491096)) (node (lf 134704470204565) (lf 1099000917242314812) (lf 134704470204565) (lf 134704470204565)) (node (lf 112434676543674628493180980) (lf 9445669795834234535956) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88255274414891845003001860) (lf 1597560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148511) (lf 8053850152) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056395) (lf 8707601867903835865096) (lf 2056395) (lf 2056395)) (node (lf 141304224522429) (lf 9445498668943998795814) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13356032135) (lf 3326223) (lf 8560172059089269456956) (lf 13356032135)) (node (lf 103915460010125) (lf 10201333784) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 1062972116733624328) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911047) (lf 6936723446222775697420) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723237347941498886) (lf 3424585) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325524299813) (lf 116559910174766) (lf 64325524299813) (lf 64325524299813)) (node (lf 1071978771065200842) (lf 1153037514090479652) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 110620845065368920025317422) (lf 882808885621522446) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268876937) (lf 3219847) (lf 10268876937) (lf 10268876937)) (node (lf 103916399648939) (lf 983152) (lf 103916399648939) (lf 103916399648939)) (node (lf 1777863) (lf 1062972121565462608) (lf 1777863) (lf 1777863)) (node (lf 8121147447) (lf 6567806592340562624548) (lf 8121147447) (lf 8121147447))) (node (node (lf 88859811120685952352403462) (lf 954873085252239432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551768223) (lf 918829989012013102) (lf 140200551768223) (lf 140200551768223)) (node (lf 1040479) (lf 8707628889501600137224) (lf 1040479) (lf 1040479)) (node (lf 115457138711701987074490430) (lf 9445669805729839185958) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1335429) (lf 8658083953) (lf 7674701312056231444522) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 138551552344176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111747322053) (lf 927843785336537146) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 7674728314962298044424) (lf 1876163) (lf 1876163))) (node (node (lf 684626317392527492) (lf 3424553) (lf 8560226103384309628990) (lf 684626317392527492)) (node (lf 12819226791) (lf 100066161770526) (lf 12819226791) (lf 12819226791)) (node (lf 1679437) (lf 1071979316256817164) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 8560136003903971360780) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3408225) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 12214599734) (lf 103915996881045) (lf 103915996881045)) (node (lf 62128917192777) (lf 1044951123436044330) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186217) (lf 6936714443421567451156) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 122058542669974) (lf 1335336) (lf 122058542669974) (lf 122058542669974)) (node (lf 8389107771) (lf 9297969747952281223198) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 7010393326728413020168) (lf 8120901705) (lf 8120901705)) (node (lf 16980598971) (lf 8781496945983028166692) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630585349) (lf 2105598) (lf 8781713122063677227050) (lf 4630585349)) (node (lf 33538124898341) (lf 9664462864) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181639) (lf 9372081009808703979598) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 738667307118739468) (lf 7047258181) (lf 7047258181))) (node (node (lf 42332338626571) (lf 3326259) (lf 8707908152260916215888) (lf 42332338626571)) (node (lf 32439150206995) (lf 13422362664) (lf 32439150206995) (lf 32439150206995)) (node (lf 130306155323589) (lf 950362885400789012) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722662989) (lf 8707908114877520871436) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117110136283283) (lf 3244397) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292327) (lf 116561655005256) (lf 12819292327) (lf 12819292327)) (node (lf 1728707) (lf 855787288863948860) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 9002812830075578630164) (lf 16846315699) (lf 16846315699))) (node (node (lf 1466531) (lf 13826023502) (lf 1466531) (lf 1466531)) (node (lf 138551150149804) (lf 1134993975838441502) (lf 138551150149804) (lf 138551150149804)) (node (lf 1827037) (lf 6936642379230459625480) (lf 1827037) (lf 1827037)) (node (lf 114852675792886373586534460) (lf 8707908128071660404772) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221798021) (lf 3227913) (lf 9445669812326908952626) (lf 13221798021)) (node (lf 15906218155) (lf 1143993478645940240) (lf 15906218155) (lf 15906218155)) (node (lf 99135754527527676485861384) (lf 1004393985495842824) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547813) (lf 6125057699778824273932) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835717) (lf 3408193) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929061901273753084066) (lf 116559775957036) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523106831) (lf 950363985986175012) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135037413930598572) (lf 846767993437601806) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10268893319) (lf 3277173) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399019) (lf 13825409102) (lf 34638710399019) (lf 34638710399019)) (node (lf 9002984002601856041108) (lf 1004417078864248894) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461525) (lf 9003074038853966594068) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 810742502000967812) (lf 17047249022) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216672815) (lf 9297969755648862617644) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810525) (lf 6272640657369000624136) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 7231970444888118886438) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 40134925950981) (lf 3293461) (lf 8560226102284798001212) (lf 40134925950981)) (node (lf 8707709974640019669132) (lf 139648178307096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 1153044109281198088) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 6567806579146423091212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9346855575561) (lf 3359055) (lf 9346855575561) (lf 9346855575561)) (node (lf 11363716799950764785684) (lf 138550143057966) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 44535523156041) (lf 1004406082137194534) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773452495) (lf 1071960072789655566) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972861642219094152) (lf 3506557) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001394393259) (lf 17046683768) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023635) (lf 1062977069569114216) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 8560054952304818077732) (lf 17114783975) (lf 17114783975))) (node (node (lf 127005875298439) (lf 1144024269602144328) (lf 127005875298439) (lf 127005875298439)) (node (lf 1144019321196232862) (lf 1144009971320225838) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1826975) (lf 8560090965708674318344) (lf 1826975) (lf 1826975)) (node (lf 141304358953199) (lf 9445777892120896274470) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1335431) (lf 8658067577) (lf 7674728333653995716650) (lf 1335431)) (node (lf 96218878664843) (lf 684626314640162832) (lf 96218878664843) (lf 96218878664843)) (node (lf 117111478853765) (lf 7600977402648716738632) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 8707800026287440527368) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609028) (lf 3244331) (lf 9445777905315035807806) (lf 900803498022609028)) (node (lf 131404458746027) (lf 113260301500446) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928820162573) (lf 116009482878990) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 9445579719443640451084) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 139650191573046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 101553901283135817486237712) (lf 1098994318964588586) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111225898279995991999184976) (lf 8707601874500905631764) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 253969) (lf 11677491246) (lf 253969) (lf 253969)) (node (lf 4094074925) (lf 837756398552432670) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 8707493781512778776584) (lf 14564368537) (lf 14564368537)) (node (lf 16846315707) (lf 8560145024297365651492) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3195139) (lf 9445831937515448074282) (lf 2483200005)) (node (lf 59927477723179) (lf 139647641436176) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893165191) (lf 139646433362016) (lf 13893165191) (lf 13893165191)) (node (lf 7315693605) (lf 855760899175202828) (lf 7315693605) (lf 7315693605))) (node (node (lf 9887652990688889487364) (lf 3408183) (lf 9445795929609149972560) (lf 9887652990688889487364)) (node (lf 92487031319406406334308386) (lf 786472) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130306155323533) (lf 1044951121959649300) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 8781713105571002810380) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117110136283269) (lf 3211631) (lf 117110136283269) (lf 117110136283269)) (node (lf 16577388711) (lf 138551887888456) (lf 16577388711) (lf 16577388711)) (node (lf 64327672045589) (lf 950373883201585212) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867109) (lf 8560136008302017871892) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 55528357437477) (lf 1335392) (lf 55528357437477) (lf 55528357437477)) (node (lf 4228341791) (lf 98964099989544) (lf 4228341791) (lf 4228341791)) (node (lf 1810587) (lf 9445399573259522048008) (lf 1810587) (lf 1810587)) (node (lf 139105067245805) (lf 8781713118765142343716) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 2617319431) (lf 3195149) (lf 9445795913116475555890) (lf 2617319431)) (node (lf 130304812884139) (lf 95667712540696) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107132035271) (lf 1004406080123928584) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449944167) (lf 7010501415318493364236) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648401546) (lf 3522881) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1482805) (lf 138550008840236) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465414) (lf 1004417077119418404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 936842186350477326) (lf 1957999) (lf 1957999))) (node (node (lf 10671546503) (lf 3375481) (lf 10671546503) (lf 10671546503)) (node (lf 67624059232299) (lf 14227996756) (lf 67624059232299) (lf 67624059232299)) (node (lf 729111) (lf 1099000917376532542) (lf 729111) (lf 729111)) (node (lf 1135041812513980628) (lf 6272640672762163413028) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8412526040113556504708) (lf 107213927415852) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309471) (lf 94566053969964) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 7674593206973476683784) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513899808129212) (lf 8781496947082539794470) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 79790579942186610048679940) (lf 3178789) (lf 9445669817824467091516) (lf 79790579942186610048679940)) (node (lf 61026049810471) (lf 9297870665461944008728) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262138234951729288) (lf 950350790235832332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 8560054939110678544396) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898505) (lf 3539279) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443154611) (lf 112162266251316) (lf 16443154611) (lf 16443154611)) (node (lf 53331750412361) (lf 1071979318001647654) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983758) (lf 1153029265336860686) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671579283) (lf 3441023) (lf 10671579283) (lf 10671579283)) (node (lf 138001528610987) (lf 927828389891735582) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826967) (lf 1071986468652433516) (lf 1826967) (lf 1826967)) (node (lf 113643749955258445950943320) (lf 9445498667844487168036) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1035927981061849222) (lf 112163273048140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1056831) (lf 900818889037381684) (lf 1056831) (lf 1056831)) (node (lf 876645) (lf 7010609499510527197192) (lf 876645) (lf 876645)) (node (lf 9445881521099733975230) (lf 9445831935316424818726) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p39357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c4344519d9b7a3874335883d1b960ba471191978c921a226dec1b3126a21fc42e80a5107a372c01d81a90c7207444ad826b1c3e36f43858e210ce20a6415781fb01ea0cc40618df5092e12848cb8e169b7b1a5c16f86c31b7a125c70b91971bea466e198834aa33301bc0ff5197907a372c17382e91b72388c8cac05521ed256e16f81b3107a372c701850305c20bbc6fa8e2306621cc486a484f909e256a497c95d125d464e34e86d6a323061c0c2802c90bf25bc42f518f9c3e46363d686c4a317227c89f8bdaa3131a6471051878c461c0241dc83b001d46160c28388a2b319948ac51838e62388a8c0c6530dad45fe094917d82ca0d328bdc6ab0ba945e64ae8936a2ef1f5c3e190d8a2eb14f42a08e1722e7101c8b8c4c5085d45be20286410a8210528b6c87312ba21828b5c59d0aa945a626084af0ba909be185826e915b25b44565167865e0d2a8b2c7f907e5458e2e784cea2c31d3c0978959909625623f1c6950cbe1b04307893512da248a3edc7db0b7a1f8a8afc66b0d114576203842ea2b701bc2c351598ff21c028abc6650d15455620284150e9e454e47491519286255a137c1b1009e09bc0eb4dbd8d2e06b405284a11b79453e0fc81fb0036186c119514d8cae06c418981d89b7b36f410b514b909e24ea8a4c96d1115451e0d880570cb207728a2c63b080a00f425084150e921b128a1c6650d1145060f580611b5544fe422888ea27b183c427892aa207440c6f5513b8d2e085289cc69f226f1a842ea51358d3a1c02899c02304460b6a898c1b10cae1cc40ef801505b125563988760907b20f44aa512f911a44b64b7889c89a706c4148912d03b6184430984d2a25b004400981fd0c3608ba895c291045944a608b82bca24f1f4c36b4847908e22ca892c2871b55448e88888c8a243444442e511f880e015c32c842aa23b1fe441b4877880e015c32c842c9097212c43b511192da226a70dc88d12de22ba269c1fd003608ba266c4d30b76133241ec1b104ce098c13282511c3e380c6cd8deb2222386c70b865903ba386c70b865904ce387c1318e0304ca366c1288deb22221a5c11a82df062236e441e82fb1be9446e06391199272445e4898862907b00e420380a5035a0d6408b8219113620f442e8871018e04bc24b853d085d386e1328d9b04a237ac05282671c3e1a5c0d682631c0608d431e84a1007a386c88b8df506b2086444d883d10ba031a88bc03d080a0c141838db91c4615040638415222b2184889c95d11cd386e1328d9b007a099c70f84a10c7a10141318e0304a237ac88880a50d2e06b411a81b103ba185432b8e230f5a1b1449a8937107a211444d88e7043210541a983590a8237d470d8db8a223029434b81ad046a06c400a802f00ae074c0298e171b72101431e84a1018e2174430883d108a226c4738219082a0d4c1ac85411bea388c886c73105b525560d8910b1c2e2554009802f00a636e488681d905be0bec189830b1bea388c70181af022e1cac2a0812f10e220f445682c306a60d641aa8deb1c220a4c115510d80a636e40278d9b005e005400984050362184c30a86310c9a194c32b81d51c3a387c71184a10a82105447188e7107a2114445892310c244346f5910f814a0904063510d845e09e414a82911c4236ac6ef86950cbe01840d5860f03de1cac19082d91be925568858e170362075c0ed82df06220bec189830b0c2618c43298db91bea388c7018e1f022e15040d7872b0f5a1d3c4aa883d115a0b0c1a9835906aa37ac70882930459442e0d880570cb2076a884c95d1105441e31f803f03a1441635680b10461440e1b78e029c37047416d4dd3908a249c3074dbd8d86226c4b689348db71b6c30986dc97b706b4030827d03d521ee4bd887a949f192c3434a4d8ca21f62287c731060e1d92281cdcb1c060bb46dc44fd89fa140c5ed850d09ee295227ec4fd17b6293c27d8a4c89fb143c61184fd184d143e28a8509183d140e28d850f0a0630b25edca5114a614045254bb997723c741788f9297730bbc1798f3e9767017c33081ea974f1014021841508222e9c22385411b712e9e71184471c352e965dc867f17b52e1605885d49707258c4b288d896fb2e0c5be8ba70cfa2e92478c95111e12e0e5d98b850cf62e0a5d9c67f0d022eca348c6910c221a3a6d8cdb11b7a0b9c6e94db185d60ba46d850ed8be643b2880c0ab04aa036214ec29d191943fe235845b0b0d323635487029917322c64685868e67161c2ea87330c5e1e6c3be50fd8f421e7c31750fba1c6066487cc1810059120e33081ec88fb120c2b7847ca1ef101c2a78655085d1a9e35386a50ba943d648b890792e6241a879c973122d23f624884f28fe317d42c387f10ba9214642888fca1e317cc21b84890a4213b2877c797043a0eac1c550ed886e13c2875c79d100143a63cb87e08e0f1aa411947058e0e186c38249018d5a17521c3c8e512de24021c2c3870ba60e12873c6970d81439632f86990ddd438e0ad817f0331438636386cd0c5d437e594839515b11b2636486cf0c5d43760c18192a1b70ad419542f7856a0e4c17b4baf880a145c288841095131c4c387908094fb29f45d7819b151129f60d281a114f9436605480ad0ba9435e0d6828306ae085286ac11d05b1434e0d481cc9b93372401d80351b31372673080311b91) (ReplayFast.packedGroup 6 0x85a360c3510ec21d942f386c0a1af0cbc6dece1112af0fec7014717823a01340a046c18b3e468c2a9435f859a018c0db883d1b9606a416b82d50e62045408e8e231b72190c01f82f303a222144a1887522fd0b3603181b7107a372c11a82c71bd608dc16642c7846a0b1c166c3af1c050b1e41e8dcb048609141638d9a80c706dc41e8dcb05f2380c0318243046e09146cd8deb058f387c110c0ab0d460d7a031c83d1b960bfc711864305fa36e401f82f91c060b7c0db81a903a221fc4b6888b1136018c11082c705ba0c8419783311c22377c1668deb01560d7c89286a91c4236ac331869b80c207ba166c27b06ae08541098605001207ba163c83d1b9606a432182df007e0744442894310ea06dc08a8121058e04bc015801500463194634853d0a82385c34d82cd1bd51a6e12a835f220a184c355842f09861752166c5411c2e20f46e581a90c8600fc0e8888312ba232c49b869b0c96194470e8e1f0f5a439c1d282cd0e2e0d5c7108e251c220a6c8b2469b8a82385c29e802b002a20f46e58643085e45d424b8e1f0f5a1a3e34b86c48443018c41e8dcb03520bfc711864305be0bf46dc803f03a2221c48988eb110a250c43a888312ba218449b887f12da226c17c8e03036e31946348d9b0d1e377c11082031c3a1a6c16e80150056045408f812f0a7a150470b86c10c9610b487f87e38cce18ba360c6130d82125c217469b907a372c17f8e230c860bf46dc803f18ca31a419983350d22111487f90d68d1f06dc19882dd003a07e414c829705223884708869b1bd5088617e8db900c620f46e581a905fe388c32182df007e0744441895d10c221fc4b6888b036e31a411087e312ae197433086631c3a388414a8c8d0466124427684370d1d255e0db883d1b9606a44ab823300460b746d5832100c207b24abc83d1b9606a413c91408fc7366c44d888b107a372c0d48deb014a02fc07a874d042e18145ed8daa8e9b09e415742219b360bf46dc82f91c06018c41e8dcb03520bfc711864305be00fc0e88885128621d4441895d10c224dc43f896d1136222c34986c1092e1d3405f80f5044237ac10b827904fe388434e8277054d08861588221055d1d363128613107a372c01f81b70352002400580a5025e37ac29e85410d52385c710842f0cc600540f6832105b91b06349883d1b96190c06380a51bd61a8c8c7435f84aa08c2166c70b0d81018e16f82fd1b720be470182ff1c461d34164883d1b9606a4321803f03a2220c4ae88851286255c8d28e1d069e059416687370e5218a430a887510c206dc6328c6923561d3c29e85411c2e018c70f835f1b3604a4006800b017e03d415882af04ee0a54710870b0fc50d7e028842d085e1684261848121b205f621d802c80c70bf46dc82ff1c4620f46e581a90c860b7c01f81d1110a250c4ab872905f2380c43a86150e9a0b241a7816523561d3c2a08e1700c636f46cd406385fa36e417f8e23107a372c0d4864305be00fc0e888851286255c39482f91c0621d430a86230e9a0b24441895d234a38741a7816523561d3c2a08e170a7a18a430e88cb10c221fc4b6889b11160acc0db83a50252002c0be80c7017e125c07a86d9085e0abc12b801104f237ac0ff835f06ae377c1018062a35720f46e5803f0e8204c23a6c7290c46185441e8dcb0352190c01f81d1110a250c4ab888312ba21843a5874d0f4a1eb42a08e1f1c2e1b5436b8497098a095c6cd8deb2353029406351a58c3a468630a8688a2e31ea471250d79c2e319e20285410825318e00e82dc8d371a6486b460785f220f46e586431c461cc441e8dcb0c6218fc70f87d30ec114fe2a7876483d3193c41e8dcb005e010c01f803b1c2e36e46cd84070a9e45c2031c83d1b9606a401f81c9110a250c4ab864318ce318c30382170c0a182434d81e903d61d2c3a780630ede14fc19585b5117e25cc4884607907a372c32181a9001202940f58d9b0c0e19843a78e1d0a82191c70b8dbd80a245d2360c6950d81211644d888b042a084c302800903d521068b4842e8a07029441e8dcb1c2206a4281821704261a5c1ab91a11c3d140e43f883d1b9600ec70881a918ca31a444f8845116236f46ef850303a21804318863f0c8618e43228e1f1c46387470b826b0d221a24701845b08d61874310866706ae161c4208df506460afa420c2ff0666047c16c45039b7a377c44e8841111a24d4471887f107a372c01d8e1118ca31a416f85031c3e1a5c31f90d3040638748cf8e2305d20bcc8a28df51b72385c325834b06a20ccc19a8173234743fc2c386690d19467e6ef883d1b9621fc01d863f21a6080c70e82df18ca31a4324834b06a205648cf8df5068a0b9c3bd87751b7246943b2854f1c2d467e0ac86490e620cd43b2859f0b0e466e33486888a070b7c41e8dcb0352466c711864f233e434c2fe81e906420c8c6fa81b70e6243543b082d70756140a8cfc64f05be20f46e58c6518d2080c70e826b1c06140c344869105c2187431086690cce37d486a8765066646762ce8586a33720f48d18dca9b7b21fc41e8dcb007636f470e919d1bea467c16f919aa34f191c34451a5880a20f46e5803b126a238c34b84a1228a104471184450c921a2a8d1c2ef234309ac701519f8cd620f46e581a9233d46766de8e1d0cd621fc41e8dcb007606a48ce919f83a2)) (q (ReplayFast.packedGroup 6 0x8dc0e550e780c637d441e8dcb21ce072c16f82e91c461f4c1d941cb852637ac41e8dcb039636aa873c2931bd6018c6fa883d1b9606a411a829b1b56388434c866317b6222c446896d12de21fc49290e72206388c321872b039e4496003860ea2071f4c1da50e780c637d441e8dcb05be0ba41d887d31c45097e12f87d30761435e05785d486bf0a4c351822c81c70a6c8c4883d1b9606a413c835f042d037e06f801301c536f613c829106e637aa631c6a322550d0e0db87350686318c0ff4bd78c8e457a431c1b710c524ee32a876091d71a7413b48cd8d320a1405382168397018413e81a9119a07ac2fe8605039623ac42048cd8352222c446896d12de21fc44e81cb0bfe2102465c9431199218e08e830922192106053827d042d1b060db8297068207ea303c87512862212281c06f03f910be1a1858686e720f46e5823703522102166c60503dd018e03190d70599018e16683311bbe0cbc7088063059e0b4419a8333058a0d4c41e8dcb03523194634860706de0dcc1b88deb04f610bc4658e1f0d2e44ec44f88a512ba234c441893b0a06366c13488630d8201341db80e10292179c86c46c1907a372c0d48c6518d236e401f910705e6073471182031c3a1924360486384d2125c36287a5076d140e41e8dcb035238446ef827b22762294469893b1146244c431889f12ba239c441889b12da1a5c6328c69007602942819125039a467c1018e231c3a0bcc8a28db91c2e0ac4203805521fe192c07a842b092e030a465c83d1b9606a46328c6904d62f5c6de8d9b0076232c109889f11462574489888310c607341018e1d0c8e0ac407a80c3092e0edc36c87d7226d36f68d1837a97af20f46e58db922ca00fc71182f3224910be166832f1c22018c1b78deb058a20f46e582350476387c1db87cd07fe38921bdc04d01c245dc1db42cd80c620f46e582cd1c3e0dec122823b22050dee1bd8e0305f20d2a1bdc83d1b960dec6cd803b059a387c8bf8ba71c46190c03183530352460c3d691b286f70b3470f883d1b9645fc5d38e230c86018c1a981a906f609a470191830f5a46cc41e8dcb007e36e417e834a86f70b3470f917f174e388c03181b7107a372c6328c6906f600bc021803f1c2e36e420382fd21aa185439b8dbd1c06460c3d68bd70fc217a42f3842e9b7b0bf41b883b70292179c4adc5d521b236f21bdd17f174e388c0db883d1b963194634837b12b60b7c8c182f305b2380c6dc8737009a05240a083b702e6179c2ea90d90aa236f625880e092b720f46e5917f174e388c3218063035207444ad8deb06de0de46de495b90fe25b444d82cd1c3e20f46e5806306a606a434b835f04310dee1668e1f107a372c8bf8ba71c46190c031835303520dc41c0837b1c0637ac70891830d2e256c0e8821511d7444443f42cd907a372c8bf8ba71c46190c0318353035223ac166818706e20e041bd8e031bd638448c1823712b6439c41e8dcb005e010c01d8e171b36131413680e0974f06dc17f873105b1256e1408daa91d745fc0318353036e20f46e581a90d3e1cdc1b983830f2e0b647018deb05be0bf417f82371b72388c01f864303a221fc441888712da2574489889b10c223ac4ad826d1b36232c10982792381256e41e8dcb1c46190c36b86db0ca2191c24b8e17174e3872166d17f00c620f46e58c6518d20b3424b91692346385c6cd86450086232c8b8895aa377244c4755171907a372c11c82432205256e1a981b7107a372c0d480c710c221744ae896d1106226c0e882df23060b64701861d06de0dac6f58e11042609e413d81fb1bbd232e0518daa859b45fc0318353107a372c0d482cd046a09ac12b826d1c060e2c6f58d9b007602948dd91bd04321a4c34c8e21237e38744ad888312ba232c8b883a5230706dc41e8dcb05be0bbc8c182d8a2e31e9436a86110c9e1c0471187f922e1470641e8dcb00760abc07a80bea37f191c8a151bb907a372c01d88a31226218c05f80f91b550b3603181b718ca31a4166836f06f21a8c70891bb045e02c42ea8e030db61f2c8d751bb8d4645fc0db883d1b9606a413c8291052a377c7108dab0cc6018436c86150c62194432382d91c2e387416f80430406073c0f591b1a29221fa8d7c3fd1c490b368bf81b7107a372c6f582cd046e46bc70142cd859a00bc6f5806306a646c41c591bb10fe25b444d82a9237b20f46e581a904f20a6c8c48214a377256c70e91b98c8e1b648dbc61b0d1146d614b82a8859b45fc0db91af059a1b6a4adc83d1b9618e40d4895a859b0b3470191b51b3637ac41e8dcb1c0608dc0898dab01f228928dacc6518d243643e584011c490b366f582cd01c2366a166c6db107a372c01d91b11c0608dc8bf81b718ca31a43d291b50db2188c31286a105b2175417e82ff0bce36e471182cd15ad46d68bf806306a606dc41e8dcb0352185431882d905be46ce0e8888312ba232c1d2495b83a207344ad9174a36345fc0db91af85f20b648d6c6150c461b628d5c0e1234712cc26385d4a31f10e4240517f80c60b2c1a551758406377a8b2c26b22831f4c1db5125907a372c0d490e783a221fc4b6889b1083084c1afc0a71b550b366328c690a7a150470b86511081018e1af82cd00c620f46e581a9065e0cc47088ddf21ae0ebc134825304d6366c6f58e1f04f61a5c05285032222) (q (ReplayFast.packedGroup 6 0x8ba43ec915109b25ec4bc48458bde1dc41e387ea907f060c2fb90dd0712056c0b082d88e6707cc1a2472992e625c2388c2b506cd1bb61ef816121b9140e2f7878b101a140c3f5897112e625f236ec6650ff91a6e87989708c07247c43e4601923a247c4b4453f92f62352281c80d0f161eca261c15521b9064e0c08192839b010c0e644838bca105c2a943db8106222c4b68852876319d4339858686e71aa438042cd8f3a0b1e3bc87fe84eb06cc33a919884bf06cc1a5833f0b0e19d428141e98c46189c09082da8397189c30d806903f906f602680e081c7013486c80d880c722b443f40078c8e1b62002c0e31c2209e40318df5107a372c0d480071c460ba4321872b037a0d4c1b083551bd6380c0da8291052a36ac6ef8e2100c20c8c33181ef111622344b6896f10fe22bc1608005022e07446dc830d058d06f60318df5000e388c395883d1b96190c17482790352072c6f581e91bbe0a640de8e211b56029c10d889f12ba220c45889270586001400681d10c1e08ec32f8e1f17ae38720f4c1cb1bd6018c6fa80071c461cac41e8dcb05d2038c708827903520c8c15f88b3128622444508dab014e0184166821a8397018c6fa80071c461cac41e8dcb05d2038c708827903520a4414a8dab1bbe388419180610cc60afc70d81ee800f038c708883d1b96072c00386310c7e387c0f482570d461b5c3e987c5235e380a0f4c0e303d220f46e581cb000e18e470e863f1c3e2f5c15141e98396001c2fe80e31c2209e40318df5107a372c0d48295053237ac6ef8dab06c20c8c03080a703de44bc10d41cb81c6384413c80631bea20f46e581a90d2618140de8ddf064607a47108295039637ac6d58e1f06c20184053864f03de22344b7889d04260dcc11a91271c0507a60318df501c638440de8ddf06461814305869304f220f46e581a90d321a546f58e1f036a095c0f48dab00c207bc446896f107e09d41a983550462380c050800f022e36e418d825e84eb09e441e8dcb035206f46ef860500c637d40718e1106461a646f58dab00c207bc446896f115e1a5470f82570c120afc16f82e12282380a0e0c0f9018106f61488299231237aa003c0070cba070471082991bbe19840de41c18cba197c0ded1971c39001e0718e1104f2018c6fa883d1b9606a40de8e1f03963884003892b11a6225445284831bd60a440e041cb81c6384413c80631bea20f46e581a9052a0a646f58ddf1b56120c1918061113e44fc0f74007837a387c0718e1104f2018c6fa883d1b9606a4003896f1102227445784831bd60a446d58ddf00c20c8c0f7888f12ba23444a081cb1c4a09d41a983551c061f2412983b484eb018c6fa80e31c220a446ef8323107a372c0d483b1046a091470187c904ea44a46dc831b076d0ec60318df501c638441488ddf064636ac13c883d1b96130c1708e0307621f940c683da898706a415e800503a1120e0d48361047644ea003c1bd1c3e038c7088279127e001c71281cb8fce1c343764007911a001c70e864901c6384413c80631bea20f46e581a90d1219ac0e04007927e06f470f8279107a372c0d4870b0dda1f941d88e030396001c021803f0c1e385c6dc87290caa0c5429f43b18f9220ca0dec1e90c9e06f470e81cb1c0609ac3e986d70c460c3c3b0437b8fce1c44376427585be0eda0e5c0e31c22018c6fa883d1b9606a417081cb046e37ac1488dab1bbe01841918203090646c40e741bd81c638440de89568397018c6fa883d1b960b840718e1106aa09e40d481d110fe25b4445889b1b7a07066ef83230d3636aa0dec26b0c9e1f4c36b869d0d4606f45eb8dde837b038c0f082a281c709e441e8dcb0352072c1498deb01c608d411d8237047206fc70f8e031b360a5c14d8ddf1b5638841018061014e1a643318e1d037a086c44f895d111e249c0f783210986018c6fa883d1b9606a471181c10e56183a0dec83d1b960a4c6f580e30476387c0e582971bbe080c70e829b1c42198c34c8dab014e018411c8d9b046e380c0df81bd046a09e40318df503520d4c1d88e230e560704307892b11a6225442681ef0572003a0e0c64718ca31a42028e17098a014436e917701c1038e0e0895d113e038a0e0c27900c637d441e8dcb0352220c447892703820a5c14d8ddf1b56388403086990cc607bc190837b1c4609d41a58e1f05be07a40e8437b83520ba4395912503a109d641e8dcb03520d2c16f8315220e36e20e1c27506f5070645888430396018c6fa883d1b9606a430086430382388c0e18db9022e0b04161832106b2380c261c30f06950ec63e9826b061e0ec20e1c83d1b96190c711863f1c3e191470b81cb0386180c0d480550a9e43dc2628d9b014a0a5c6ef8dab00c2003c18a81150291072e0e582971bbd072e13c80631bea20f46e581a9052637ac8738e1f0c7e1a5c11d81cb05be0b9c1748db91c46130c15a873312ba227c10b8003001207348d881e68e6706a4441888f039a00040f344c3907a372c11d863f03523194634913b108a227c4b6895d10fe223c0e6802f0002010c01d81eb03ce385c6cd865d0cc20c8420386550a9e43dc2618e1d085a052c258814908d6116c0b5802902361cca873d1031c060a4c6f58279107a372c0d490e706a60a6c6d58e21014e1a64331918b0435440e1498deb00c637d441e8dcb05c2) (ReplayFast.packedGroup 6 0x3c430496f808e012c2a9496d82c601ac2c3415d82ba00b24b2c30f22c9154629a855092c7177490d495d901e47b24a8c64122a9251e2fb90fa92871dc48f7437b8cbe0dea0e6c645039924f60d98c62926706d48a7435f836a0d7a420c1ab108124a60129132835f06bc8944925840a2eca48fc1ad22751fae0d4910683cf06ac0f342c1835e0b0215fc1af057d0b0e0d782c2857b06bc15e41eb835607aa0f7c1ab03dd085e0d68216842706b41094219835a086210ac1ad0429086e0d6821a882310142084413880a104a20ac405082907460d481d089c317b427045478a66151a2a1c5330a8517ee2f585fa8bdf17bc3f5418f8be2063a3f6c5ef0fd91fa62f787e889c717b427144df8bda137a0e7c1a9039d07260d481c89087247c42148f3923e23ca007c95d001d21ce4ae887290af257442b490d92de2432472c96f11c922064b788809133254444c456992ca15a244bc965112d248e4b289629177259445d490b92e6242a47ac97311e922e64b988b8914f25cc45345b592f616d2462c97b118922a64bd88a891a7234c4a3491391a624ca482c8d3120923b646988ec90db244c43648599226216243ac94310e9183e4b6860e907725b441d491192da24f2433c96d10cd183e491860e921f24a4307490d924a183a2dac90f0b69242e48885b48ad3242c2b44843921a15a2007c843001d07b60d581eca28b17ac8a2523d85fe1cc408f833305b136ae2ce85e51b5548ee0aa81988fdf17bc3f751e38bce478a36ec5f50db9388e2d08e22832717dc0c9409f836e027a1a1c673068545be020916e919b06b4466450f8cae143a886c1b7221944c61839130853b19c414e50eb8bea43aa47ec5f311f91c1e0da870683bf06c40ef41dd83620772213c407084d10b6203842c8e7314e439c41238a76048a0ecc1b103b1076e0d881da83af06c40eb41ff836607fa115c1b5045507f60d981fc83f706cc0fd41f9836607e22acc5350ab1154e29a85528aaf14d42ab449588161252214c407085110ae203842a89db17cc27644438812110a119c1b5046508b60da822c846306d4118422f836a08ba277c5f309dd13ae2f984ea89e317cc27844f38be613ca402c5f510091ff62fa87fc900317d44004dcb907a372a16dc1b705b50b760db82dc85b306dc16c42d5836e0b5216bc1b705ad43560db90d4832f17dc0cb41918bee06423ffc5f50ffd200e2fa88029beb1dcc6fa4221836a0882882c1b52209134e12884d2a1c717dc871523982a605da0ccc5f7033148de21c8586a46b1bb41a45233886e14942405231803a051a917c489099d48b6445802ca457060c1f181958bee0652914d1af0f05489e0228096a44b149c23d52238c921d7c30e8688a3c714d43ab91e28dbb1ddc36e522182c2161a8fcc5f3086e161a445c5f7111545e6231858691cf45e447348efa3f223ba90fc64d0d15466e23e847b0c92466a90dc593103a486a90ec76f0f05486e8e687b2a4332e0c20152178a2e1c9287bc1b121ed485646f8402a4271e543c9862ea423148c264520f8b7e174c3f0520d92ca23ba711c155012a05da4bcce2312f1482e0bb830d075d48263c2895f240f25ec2f789790fd522c64ae88b0a40b1e3c2f783d10ee21faa901c5f7086e149427652018ede1e128bfc59f22fd0b1e2fb83ed058d47fe069802c8a8b14cc2a245518aa236ac20e86d897b319f43408bd8a3fb1c9c8fdc96323f325944a651f7881e1142424c00f122621228bfc75b22fd155629a85e70aa947d60c3848d0ba90b362fa82cca3e705dc0ac834aa3cf160c0bb4de3a3ce259a6e8ce291ba2080c6f148f792f623da8f8c04501b147b62f7876d23d9220e0da8882a3df0f5c8ef51ed8dce1c943f7884d129147ae19688bd11a9157e2af855d065936ae29a8daa890714d424151e9883213328f3c725129f25444a751e58bd21f628f1c41d0aa145ae29a85e70eb645aa261c3e70bea130a8f0c5f7098543762fb90dca2ff14d42f3917e91c317a43ef48ab91c222aa8efc1e30659477629a917ea39b1e0c4b8d1cd12e1476e39488d6a3b3470c3c151d7827e04dc01651d58bce1f828e9c4890ba947462e884d0a39f04d401651cd92e625828e5c78d0e860e6e1cd87b2a39316f42df8388a38f14cc3a085468ddb17dc37642cd87c20b328e2c30d06a1470e4838960a383023c044802ca37b1d1c3c151b38eda140a45fc367117e231e4b988c6917b25ec45e46f58dea467a8d7c84d12bd24264bd89090ad1467e3b987770c5d15562cf855491bf238446f48fb92a223ea8ccc75b0bce1f728c4c7430f05436e3b790daa30717dc1f390dca2ff04f42aa51778b2e45c633d8784a28b164428b85faa26f14e42ea512b8cd61a2a893d0d9005944963c987dca207158c22a50f78c9a0762879c5d30fb9439e1778f8a918325944604e2592e625c43da4e2392f6388229fc53f12f1388646a84029c3f1e6c3cc862e9c2f01340a0802301c137d629c87990e71377e2fa879d07ce20126dec5350bca15526dcc5350aa936ae20b855098d3148c24484ca98cb191c36b49578a6a154248ec91f123924ae34e8006813f047416a409d813a004404f49278cca2346323868a91671b7c39248af8dea1be4317489d858a0e1244dc78d072e1eca448c2b52081223e1628388911706040c848838d46)))) (q (q (ReplayFast.packedGroup 6 0x4e9601d90d2a74711a488f53a191da216a4fec6eb0fd927ee4fe89fb005930b63b6880f0fd1309e39882d89847309c61184ff1859307e2888c1e984313ec2808c20983f141428b8c1e984f13e42858c26a73f1a7436a524f9012493a936c5e924d94e76237864b009610b29cdc59109fe17ea9ccc591272f17742fd52c18f1e4b029cac5970cf6453a2adc981130623ec48e84df0ab617ea9c9c59f011e04ec0bb53918b22145c0a5538f8096192c237842aa71b1a8c329825d0db12f1633e867b17892a365468c3ea717271c33d89b0a7131a045565387929e246a9c2c5e70bd245729c1c017004a17a40705381888a1a1a800c6510caa1f6a7e8cb3b0cfa2ada5decac10cf62ada5ddcbbd0cf62eea7b7c65706261d926fbc6a925852f7e74590d51ca12f662f486cd0fbd2e965568bd9174a2f7a6eccdf7040e080c6ec4df79fa208046fb4e77808e026a72dce5b1ede40041218e769edf08dc11c8e889cb73dbc7c0823d1cb54dfe9bf8f9104723a529bfc23d046e398a9afd00b1cfa090c7ba4e79a6fe4d7c73c823b1cb94d7e120935ea6ff3a647ca8239201d4df69be823d04863de29bece81046e399a9bdc24120f14de608784eca6ef004c0118142a6eb004400e8142a6e740d411b8fbca6e34dc49b9901b047a3a929b9c23f049239ea9b8d069200e0904748536f942219ec4f8536d831217529b5c04926d3194c0ed5367807e010c01d8e4e940f281c9b389f30a2227aa9b3c5170a162802503ca0f13e214045035019a0320d841aa900ca033419c1ac9018a6cb1a749b1c2350db14d8632b81d8a6bf091c7b8535d809e075a9adc6a9052a08ba526c5e70eae29344ab535985d23d7296dd2db0f094d5e354822ca6ab2c1c59682b516354d4e354829504594d469a89353047608e474653539f0e090472d5351a0063dbc1238e768327064c016534f804605229a6c65303b14d2e0268148a693199c3be53478c3210aa9a2c5db0bf54d0e2ed85110bf54d062ed850b0bf54cfe0298558a67b19e498d533b80a6015c2a953398c261c0a99bc5af09bd4cd62de85bf07154cce90992a6a663160c0af84ed265f1244016532d8ba20662241c59d09054cae2ce8480a653186c3435327809a01442a95325a1c6065c0ca815f21f14c8e8cf8802a5cb013c97248019c3e1bd63ff86f510014c863c7814aa63f173c264531d8306065298dc5730b0611fa98cc52708f94c5e20888e510d14c5621f84eca627188c3b252d58eda4b5237bc6f7082149160bf92448f071e0c4b887b6a62317a4987c6d30fbd4c36341930b810624c642c8930a61305fc2ea5307808a036a982c21d07094c0e3cb8388a4a3173c40048bf82be49421e7c2b5079e22fc86d484390861e12980c78d0d721ed286dc14f079e436a8e6c81d0bba473297fc76f25a14bf63cd8804a5f7442443052f98d7e1ed28e6c74323994bde30e8764a463004491852f580a64bce32b81dea5e319ec4ae52ef80aa4572976c7ef10fa17ea22fc47108be161a975c6690cce161a2a3c5d90a8d4ba63c992e78cae1d92546ca8d033a2ed2964c64925914b5640892e2a1cf4b5497390e720994b9e17282e91f354b567e392d52121052e0a585faa5cb194c13981dea5c7176493e52e19b0e1eb46c752df8e8648a63c592290bdd4b763c192db8c0217ea96cc76d0ede302a130c26111054b5e6788d5305c234d296ac2e120c54b4e10e838aa5a316343a085e124f94b3e89e8888a40f46bc90251cda39a472a0a5d207122905160a5801502894b363a08782a5971b9c3f752c98c8e1f6a963c48909e5183e30788e2a3031a8c8c052c58e621d92961c0ab045d489e034922687371d241cd52c187a649aa95fc04f03bd4af63b68782a5771a74317439b8f1a0e6a487c90f2376104295cc79d07114ade3c5876d0f5e1dfc38587e8a56b0a6438152b3a226104237bc8ed11111bce37b86f30c5d4ac66dc89570fb204ec957c65108554ab622185869087210c4b452ab8c3a1d82954c48d09a14a9e3978760a54b1e7440252a38b021202950c525253f10dc275529d8cfa1e1a8a7c923241a453a94dc5710b0a05da94cc05108514a5e2e884cea52b10cc89452938d024802948d2770fc14a3e35887d8a51b0b4439c524d8ee24932945c65922b94a2647d891aa50f13e489452858d3a1b62941c40d0e76255a940c58109e549fe1f68198a4fb47642a3527b80a210aa93cc585033149de2e784d0a4eb1de41f68804a4e70f9c9375271803a0502937c79d0ffd49b690985d4a4d71b9c3f65269891618ba933c77505921ce2932c2270715498e1c185d4a4c320ec43f525f886e13b292ec48d0995496e0258428a4b30fbc0cc52578c9e1b5a92ac48b0ba905760b1815ca1eb43d42a147c38f861752923c5d90e8e491a929c4df0e3e21464288952a4a3056c016524f8eda49363c585eea49702cc01651c38caa10aa3b4d1c30a851d8e3b486150ec5492631c90d2a48f17ec87a8546a48b056c09145b58d4e1c0a1aec35d0b69490e3c88800a2e3209c8b852419092243a91fc0630581486e3bc87fea3df192c215514fa29e1dfa8f6c83b10e1459602b865903bd45563c887fea29f158c228513b8cf6209c3c351338f221ff2894c48709bd441e4ab90fb80aa10aa631c48909d92ece37383d70fdd25ee325842692e7) (q (ReplayFast.packedGroup 6 0x32e418593fb0bea0ea403188331ac233c41b68d4e86bf32e418593fd06be33c42be83a900c515f665c830b06be4ff4678883519b217d42fb83f5068e29f4414888e86bf32e49fe88350b6e0c34187856d1b720be400682df0af615f42bf8be3076a1e94546835f127a322c65d8d291abe33e401d81170c861cac8b093d30a8208041018d5518c24e746ac4a8d906a4fec2fa85f71a9e2fe41fa834714fa20a44098a8c97f315ec2be857f0ada322c11c8d0e97c732e49fe883527f60ea45f1836d00c6353a5f1c0631ac120d665c830d061e0be418593fb05be17dc1ff8be319e2331c69a8d8f193a353c01c81170e5620d41a982c3195622d40c6884b154606940944be399724fec2fa93fd17c6320c41a83a9106520d61dc883519712f8e65c93fd07720c2c9fd8c7d19ce09046668be3075220d641a93d105222fe268dc57b0afa15fc2b68d711915320e68d8c830476325268dc239048e346aa00cc7d199a090467353fd8f9a2f8a6a7cd230472327265ccd4f27f6322465c8cd50472342c00693fd1a720a4c15453fd9a9e17d41ff88371aa5353e65c93fb0bea10046a788371939353e2fa8243106e33c265cc5b7001a17dc2b693fd06220c4c6dc8cb91a9e442c69e854127ff2a840d08b5ca7fb4fec1d185c7001a17142fa85f705f60c4c9fe819b0342437c5378389071a0d1c14983f8a7fb16dc2e285f50bee2fec55453fb801a17dc9fcca9103422b629fbc33727eb19ac0fd53f38e560b0a9f8c03b185d2f5642b889e979f2f544098819179d2f562fa8bd110562f529f6c64d278701240ed4d7f9afe091c1218d48a783221c969c85900fd48fe0418859110d448e30d86d89aff33541248ce69ae3091c6ad4d4b801a17dc67fc34714ba33a60cd8a90992f171c2e292d298e344844664c4783362a8a61bc03b014630be9e781d097fb15ec2bf81f100e107d630f81f50059018e2fa93c100c620944068c4297f720dc3ee4bf98afa15fc5fac2f90689003600682a527b12fa63358bc180d207fa5c7c697042d003600683a727a608d416f830b061a0be41878b8f0bee2e265c48a92971f17dc2fa83f7171e0c8441a8cd91abe32ec6948643007e1cac08b923f03a12e3e2fb85f507ee20d466c8d5f197634a4321803f0e56045c0e8887f115a0b040f18cf917c224cc6ae8d0f050a329a447c5f7154a29c40ce8b6686bb17dc53a8aa9033a2daa006c5f30bea1c1400640638bea4f046258819188100369df8be9001a018c11a82df0b8e17142bd857d0afe16dc2b6835d0fbe1f7412b826d05fe0e2c41a8d391916343c69480a50d320d6410c83d9a2460e921aecbe900c617cc2fa8b8f17d200340318d61106a223c1ec83c917f10036031823505be17142fa85f70b6e0fe41fb8bc106ba0c8419b835304a2095c12a88370fbe2fd46828cf11b0e4fc469a8c9d0356198c01d86950c7e0c540e88d8f10fe222439588ad00192fd62f985f5171f2e3c5fa86e90dce30da5facc3d1056311a5f4d3d3055e018c2e285c30bea17dc2db8be907f22f0419b825104ae095441b8cff19d235fc64b8d8b0fbe080463881111ae2133c38d849f185d2fa66a58d5d277e0ff46c54be18ce207ea5c7c5f517fa2fd44088bfa87b317d42fb8bfd171e0f645f048cfa22e233a5f1c5f5106520d69e18be880c7018c5f185f30bea1c143d2883527ca362c9f686eb0dce2d529f6c5f30bea2d6c3748b72a7cb17d44068823104a30fa5fcc5f30bea17dc6c58aab0dd62a7a5f1c7a50bea20d465585f517f12e260d08af080c72f8c0318b890f4a17d441a8d6117f3208c4068bf897c7018c5c485f30bea2f8c68782850e0a35725f1cd3904ae356c3d593bf1ac12e4634a86c29713018c5c483cb0bea17dc1e493c30786223c5cd4b8980c617d42fb8be9111e2e245c883c517c52e261e683c717112fa62fa85f727ca2fa41e68b8aa7cb17d42fb83bf07822e42693c4d921c9223e2e385c5111d018e5e085f70bea0fe43d2883327ca0fdc1628353064208d416f825725c24fb418a93f108023524693806319714fc669a8d87198e018e3f58063035d4fb69f68cf0a7df01a40fe53ed99aa1eac67353eb80d207e29f2c25d27c94fa603493e78cd607f2970d2e11a9e354c3d38d48a7cb4f946a98d490f4e0c4c6a753e586264b8697087ab0f52360a9f1c05d01054f8607c80bea7bf03dc02e807ea7bb111429453dba3624eba1aec5f50bee0de41fb435b86b60d729ecd3d50bee4f5e55181a714414f560cf81a1146d4f4e2fb8b86a7a317dc9e88b99879a0f1c1e08b98a7a317d42fb93d118120efc5cd53d18bea17dc1dd83c517454f3e97d80bea79b068455f4b87957e06845474b7b8bea17dc5bd85f50bee0efc1e08b86a797063407553c980be4ed29e3c67103f94f1614080a7042d4f0e2fa85f707960f241de8ba283db017c0f653c18bea204c622c82b103e31129dfc5f5106d4ef623a852ea777197c34153b981ea036a9dbc33707f14ebe030828927692f062fa85f7275e0fe2006c2c3001a44f25bdcb7b079a2f029dac66303d54ebe9d783f6a7671b2c3174329868e0ca29d8c0610cc207aa9d7c5c70b8a0b141c645678d06244c44a43298ace0ca455f45678bee2a3a194c19d14b50c9e1948567064d4eb601e84112757445406053a9806a434a9d3c06f09d9) (ReplayFast.packedGroup 6 0x4bba53ec43714f94f5e034809889331ca448385e30b1a1d042a18499121543d6285840f21ea17ea9e8c6570ec14dfe27784f3086e14c29b7c6fd09291ebe2fa879d170a0e2a24cc4990f5d4c4e3099312a6d308441b445518b3a15429afc6570fc14cf64b7817698130ef437484030e4a236e4a788da97471d1c6ac4b99878a0efc6044a7b973229ec5d147b387421d0c3d947b18806476c3d851fda3fa1e12997c2db0689243635b86b312193b8e77a8ed3046e3b8a827d32f2036413c1ac9068a65f4cbc807835520054cbe1b08357208d4c86118861303bd4c0620485370b0d4bd635e87229fa3262c0d389c2977b3f443408bbca5ab176c8a2529d8bea14d42f3879121b149fe4ca925f8342270a923c0cb01a200b291cc59f026a48e2913c9bf0342264a3b4c58d0ed1481e9ea93d6a3cf0a6414b880498a307c462851e3859645ca8ecc779069546762b5857902ed45ce0a98122a2e3055c038513b8b4202548f94ff3a69a076432b87d89ed7385484f82071f4538a62b791e698a310ec0384b9d812a31445ce4a7b877e29ea70dc64b22b90d9641c83649ba316348de4d8b995e1e3c1c982b51aff25f44638366921714cc2ef890a937326e44dd802c810f26a44d3802c810b021400080868f031e042ae87869ae3257c4268cae9ab3177c2c68d589abf1d1c2c6867d1bc64a726acc67b081e1da63b487869aaf16343a085430f0e103499e4d5582ae02340bb4c738b2e177c207874718e5352e1f190dc9a5f143469745038eda0f342814d398a4a497a697c5df081e166c8bb867b12c2259c48388f10a8a059c22b4d298bc6103c63e4d1b87820eec58f4d1582c2343e1f481969a031bf42784b9b872a100a53dc3bb07822e6a50fc1a3034a28da50eca1d033e068450f4a1d94f6069c50e4cff8b264b5267dc5e326010f3e0bd83ce99f316448b84cf78b26491a67ac591227528363518a0c83eb06cc0fa4c23983e308a610c505184133b6324914297671dc45d94cd182b60642666c59b240132be4098cae924b176449247b78caa1eda2d9c78b0b65332602481d69977058493f41cd8352073249ec25712791cd639a86230c3a1c0c39b880499730c7497a4cb18b3a478a657c78f078217be3b685ee995713c4277843f265d329e8a285171236253c3934c958a6a467263ec74118e747642a14c6b89fe10cc26f406b80d611742214c61830617dc3cb85e90ba9316e0c1819098af0e5c9804c518c3e185c3444c399a5e339c1748d8298371d048654bb19762374410282071ed52fe620386290c2e167c2a98957027a1d820b4c1690b0d2f8e3b69320979f174c3ef4bb19c523fcc1008fb8973f4dbc5074b9d880e10242d0847e95174dfc9af4a8789ae2422541c1b91cf209149be437d86fa17524fcc5f50a6e10244f6c779150527ae4f584f90a1627b24f5c9f909fe27aa502c82d14092a0e0ac8586941b095c36c4a058c5e20a450849f7940a27dc2078a0c94fb124427649258b1217ea3dbc54f085916ce406884486cb0f94937436386ca16cc1b146a58cca1a9431747b18f62169c3db487d8bf621f43f6484f8b36481c900474580a219448b944019a2a08dc6a0435f9afe322463e824519290986055826086bb1abc317406383562492006c06306be00343a2884f179e0aa415893e5150e042c200835d18be33541008cf6909f0d7c427874500c62a0c9e98a87277e29f2543c5c70b8a0c2c17d838905260e32541c00d055129f66828cf1040231da45bc8b71992338c1028c54916f22dc62b820318d522de100820719f51d16031800d0e8a0aa21fcc2c507f10d762bf856d07520c340bb835c8e8b171c2e2829705220e2c17c838e8afb042c91343298afe15b40bb40638bee17d43a283f5068e0cbc19b83f70afa0d7c00685c50b6e20dc15882930536042c08788b700c61f741898d4b14fa33dc62f8cd504020ca253ed0df072a20ac4168c1a916f17cc2fb8d351aa632ac6ba8d231b160d6426c8a8303362e723a2c74506be003445b93fb14fa356c1108d0f046e3364540c04f26d129f611f82451a1e33640558231009e29e630981da916f0fec3a2c57d0e8a34e2447c64d0e97013c0ed457d8afa1d169e883470bea1d143a581a1079a2a2a3a5c5f50bee29e41e08a808e8b17d42fb81a503362e7c1e08bb08afb00342fa85f70afa1d1467f83f48e8b15f418782f9061a0c2c16f8cd9197634a46af803f022e190c0e8888510ea003416f85f719d204a22bec30d06160d7c00685f30afe15b42be8cd91976213c63093d9021e05dc6538d5702ce1d146ad823b1a1e4d4c6ae870f09b22a1a3a2c57d06be213c630830d19764f640b3810f1aae15b42bf81770bea17dc9fe8d610bf229f44098a8a8afb17dc2fa83f707ea0cdc1a3857d064209e418785b70ada0c346dc82f906160d7c16f829b27fa223c0318bcf0f4a22dc6578cd119da29f43a5882910261d1461c48b7837e22dc1008cb119ea1d2c68048b7916e2f8c3a5884f18a12f8e4278c5a916f31cc427c10b27b11d2e08b85f50e560b0445b884f0e962a36409882b16d9223e6638d351b1e34146558d8b022e1cac03086630582386c0f7457d861e0c2c2e285b7277e1f640318cf11b0e08ec1498d2286bf00342e285f50b6e32e4187835f0afa0ed441b87d8906b346c66c457d906a))) (q (ReplayFast.packedGroup 6 0x3a40898af109ea51a4a334b99879a2e62a47c1a11671522e9c38724a8e31d4c946542396060e7c56c519b8cfa466a0b1c1632845515e33e8724a863022c628c16318a14be60db81b507094b7e800915ca5a31d4c3d851d58eb647528e3d3152321355e3258688853b1de41f092a5068a0a741c74d29a47200b263ec22705450f560a783d523bd318e328864f12ad305e280843301d21ba42714c11809a050a606c59b0ede210a4a1c52318c5242630d86d69187230c28b84ff182d230e6068505182123068a384d08e7b0e743da46b38a4e105c2654545a916151224cc67d0bbe126421994570e7a1aca3aec065291d140e2d08527090101969ea806528e225f4483819b0342140c537875d027a471a3aed47112fe2304491897d0e52241c55f8347162e053c4a192931672168404a81770eba2d1c2418b5d0bc2355a3aecaf10f164be41528ad88933165ca184065a94252f40cd81a10a060b7c2f8818b240e49fc9138b17137a27045b6876f078a053c24c8b5d0a6616342f0874125a231f490e81250082257c4b088bd12121ca455f832d0656019444d81e3022e2ca4578812923c60d94438929b107602848e04499834212645a3814f078a1dbc0c5922724fe140c2cf813d09062afc6de8b390eba4a4c4af896b117a237c19681e315e252d45948397080512660a783c50ede062c90381a111862d742c687411a524b4490e8b39024a257c4b08095117a126455f929b065a2ca41b281e315e1230e0a783c50ede062c90381a10a0604f455f94c108060e5c1d18b2915b21e7496f88c3117a253c4af92931672025494d883916ce1ff435c867d0dbe1c8296fc32d0656078c15992df15e153060d085030316481c55f813d0bc6053c1e2876f11aa235c46c88bd0e52248c196929303c62ce4578809525360d945948c5716cd4a4e2cb9292a97f19ec53354bda9420d1c28154bb850a086aa5ccb63167e103c5a651e3830a478a53cc4b92531096e02780ab04b629e411751c7824a471c5ae54b78e82226aa5ac36507ca467c17f830f04520e12a59c77907d6517aa58c4890a46133aa57c63903a14b7e1f292dea95b1db4966c58d259952ae32281d0a953479c15454a7a1b21252982c3c9078a2b9296fc3a726094a5620f896f264e4cec02c44f789ee4a523d8c8af28cd140e28187b0a38f17848e345038a06523a5e2c6810f01140ea5085030e8606845e2947125be25fc49187810cf24f542cb858d16ba2d1c59c9319882e025498c4bc583422f145b652df879a4b7a5e2c7b103422f145b554a58a021c92a51c4170b3a05f4045847a978b2f141a5549b8b2e19ec21985331085466e90c8780978b0e843a18839059a2f143b1949a978b140c41c82cd293e0e840d094a116ce4f542cf8bc51b56105c04a852723352f1641c8691178a0ecc84354a183360684537549f83422d1aa4ec5e11135526e1d9909097072e0c8bb5499a3221752a4bc48b04521abaa4ac5dd25bb164c96e48518e8e1e02271c72510a2138aa11c7792845524e113838ea92317d43bc8159254a139c2c3493b8dfa519a281c7b10342140c5948b6b077e0e5c3c685e323b61eca486c553127636e2281c5030f63068458145038342523c1d085e30e86140c4868b17078a2d9c1d087430d721ec2a47c1a116d51e1e33d859712461e1ca46c56322ed522e206847ca9131ae45b3490d96da20e416646f18726100a359c6b3121a24fc378548782ae50a291bc77b246d52163ba8586a9071de41f092a4a903486490051dba3b6100a3c1c76f0f0551fe657947d8a7e2e6a97cc5e307464be27a3d0511e8e0b9c7d1547b8eb21d5431754798dba1a1aa3bc50d23ed51d633e8780a8e71ab424a5471879a493aa37c3c520d151b61998586a8d71844381417d881205f2a34c6df225151569099454a507217c42a4787924648343c3928308a1519e3bc83eb100951963bc87fc98170f341e28c0aa8c7018c02f83da87f30e341fc838aa8c31d643aa88aea8bf20e43ff545d8eae36e2a2dc7570d9e1f82a2cc52521d9515e33d850d0e4951563ef87dd0ea61b228fdc78123f61c7a5f2c3c9077e2f92a29c04f28094aae30892aaa8a30ec40ff541d8c225072a27c61f0c521df4980544d8c2e187c343544ba5d61a1aa24c6190c421a22a23c58d24f912662f8817b0f1a1262a22c2570db5510e6788cc705ce34d2945c057251551068008426a36f184c8db543f862250f602981dca877193c506543988ea1a42a1bc053281150d608e82daa8671dec3ba86c8a86314348fe542f8c32189c36c542d83f207ec03683b0a85702c4119542988763252253c6a30461128e25185a5094d17be42685eea84f508432885d50f421b52a12c67d177547be23391eea84707c41a251c78b1a471aa10c6510d421b52a0fc65303b94dbe2ea86a726dd507630d86d4a8371eb486354198c26188c3af474b8cae09943a5540f84ce1b6a06ec25501b9500ea079402a82f1de4401541584da1b6aa09c56d0ba9504632786510ab1503e30a86230da930a62c685971851503624384f90dd6156c3f7540b8d4608b2a04c65303bd037605580dca80f088c1c554058cae077296fc76d25bd500e327875ea7fb10fc27953fb8f221f7a3b4c5f3086e32522efc6810bbe103c3b450f58b26176c3a390f487a70f4c0a553e58ca2) (q (ReplayFast.packedGroup 6 0x1cc416b543d863a50f2a72c05d006203dc04154e38c66198422787190d05538631b8063299f1044472888ca3bb167c8ee53218d5608c2180c30104b20dbca6782db00464c829b3c039017d3c6618994049cc3028c0614e4ba6ce3c6472580411cc13c6601c803d1e31300e2a082f31805537e1d892aca9bb0f741a651ed8d5608b2095d1ed0255052e3b888190295536e2f387910fb1536608d81408ecf14d429c8766a9af0f2c96554d58ef22012a69c155032d1a363ce87fc85071924955868c842b1a641418214a9a3005400882d90c3a07faa67c01500260dbc12c82310c460b6aa66c44d0821473605382129c3f08fc48f46ad8d5a08ba62bc5932399312e70f87b0973320946254a7b973229ea2a3c82318ad0b3e2c48546830b061416745438b12150a946c775251930a62c98c28a84312bca104d558b423552668c17f19a150ae356942aa56f202495b52b18bce4ac29c8c81527214cc60ad9330a5c71634971514f8b2e453a41fd2f9107d315e2f18c56a5034a0440154cb89161abaa64d09b21321c2c84b46fb8df613ca625c8191895531e1f292a4a98b19fc65354c380f619fc71654c18816101c26854bd8f161ed2a48c53b0a720b62a47c6fd252947a629391e8a8d3089c0595429887a13b29fec48927f950363bc83eb0c061ec253ec52514f9385607b8e14a39717748e553cd891a02ca98cc66f0e0534fe69f82371a254b667bf8fc3048239b2167c2cf22e54a56291928f891213ba93fc6d30fc149f63a3921c91d321d447445438bb2150a39ec78d0d761cf28e9c5f323a5499683f87ad217d485e472892ca4131224290929ea3c70f9437a51378c5e43f489b51c39c3a3eb41008fe8a2ef07c48b851278cf6329a86dc79128cd362e2bc8157224d340621e858698a3015423d4c0b8e8e33fa4ffc5db2819236e190834a912b4644932802c90f719f4900484382a604cc0bb473387ba1cca3f7d0d901c11ede6dc85590b3a447a3b5c48926291d76328915c8c0f04742f8c0530291138e20789fe89c301543db44dd888201c224ccb15081e2c4221ac8d311290f5633d9216831f154c8e18db8829f4f340a7818f0d02165c2228691034220dc5b38b6d0eda0f343c2909f12be25ac42688df0fde100c3738af1054a0a4c56c9035046e08f411f8fbd1d7a2a04863429d8eda48220a7d4a10eba063c1ea814f0696068458184dd16ce111434887910d020f843bc88050dbe10d424c8b47053a0aa41d580d50da61f8439d8bc512ce253ca2b84f50a02133c2448b52853b1b7c37e82a516a6508c280829d080512661f08b67088a125c2868ba3212e13845ae44358dbe06841e4818d15e21bf42718b52829f52840d0814f031d0f560d094a10eba17d40c786810b2e062c93f922716522d9c1df814f16060e4c26e919b08061cec3a388d511b22d7445e8923241a14d42cf90db22ee255c6dc8787162e1dac2b1840d00aa04d427a850102b2161c2298b53087e01cc016929d0225053e3ae89c1137a2d9c3f286810b2e17c48bf8b5d0a660d1c58b814f0ede4804421895f12ce10c42198435117a253c5a983d509322bc45a385231a0117be2f480d50da652c22efc05303ad138e219850109c513762f385e916ba2d1c3a385de89b7181c0e8418fa942523c0d084db031e02542d084dd23e604943ae8b6d16061db41e6887b16ba16343a38dd124fa257c2d385ee90f72afc3cb85e710f62bc45b6876d16ce20dc373867d0fde25fc4c08923129e51d4390873b251d21ee65885e713f2077404a8b03157e2e741a589bf18a20f748c890ef15b220dc0dd8fa289bb0d1c605875d22fe0d1c96c8b6d157e2d7458b858d16ce19f4900895f109a1fbc36f86e528b22d4a26bc13323c50a7646d9456831f0684a50948f09b61d740c7875d053a0d2a0c7c29d162e45fc1d48b5d0a6616349e6876f031e2bc41ea88bd12be0b46900867d16cd063e1e2876f029e1e5c2f883e516ce19f4900884312be259c43d88bd129e0cac159838902f217440c78d3916a6135c26e9456853b168404a879702b20d1c1f0877905a205dc55f8b0316ce4a945ae829d0dbe05246af804d09ea044a4fcc5a102764a5214ec7790a76046c08e91f905390b460ac83e10ef2180c95285a113f217d43cb85351962179c64a9429272647e421c91910d4e0a74168862e921705643bc83e10c064a942fa87970a6a179c2cf89f90b0e4644337844309d21752301c1b703660d12270c59f0a6a0f84a48852889b752843ae85f1291e02542d081a1165205ec1df84e116da1db43c78caf12fa25fc4c189851246180c46f9319162e053c6c5818f160645fc5ae85330b1a15a43c284310cf248cc2408b530a4e136c4858b46a6330d1c3788b0289c35284a4781a109c1388633e948089c3062c9138e2116ba16342708b172632437c5b393cd0ede19f4900895f117a0f541528af0a633062c9138e2116ba16342708b170ede2ca41df8b670806236449187850cfa4f32710c4e1162e2ca41df875d22fe2c0c1c990db117a3882270c75d16520efc0ac8347157e2c0c1c984e1168e51a42fa85a10a6a32c498c94b5a5d61a22270c34716062afc270946996ba1d1c8cd8b6689c31de40ac87910bea168404a853524724e4c64a91f9086205f45a9929d090e100c46a88f728d2138427d8b66a8d3) (ReplayFast.packedGroup 6 0x261446f81a514ba0d1c3788acaab87567c56695c3159e48144bf892315ba164c43d8aacab870694aa58a5cab8325e496055bf8dda0d2aadec1910ba2480a99bc67b053925be4b6896f012d30b621985010dca4cdc61652d380624b4a933c75524cd56ee2738704a5e30f2c97841df8026077aadcc13d0aad4b8e3a3876f25c556de1f794d292e725cc05f55b582aa352a3c1c58d0e821e0aa35c69d28d64a12a6fd33b25e5456e8ad94dea61314ec98455b392020e3a184c73106110c6618c9360ab631dcc16b54cd806e5332ad7c527099d56b61508be0ab570cdc5f055a980aa10a2ad3c4b7255d56960fd8be10ce6200aad1c17302d6161aad0d34d26c21f6aacfcadd10562b62aced361267e075a448c3bb1121566e1b582f905ad566613e806117b6565e075886d11255656233868aab2712e48f75591821e12e406f495b80a2256aac7c64b24f5542e053828509b2542c10d558d85324f1aac5c587067e5142437c70f0cc6136407786ef11a621baac4c10f0561556e02e80370c7a1124a9280ff2ab553fe0d680a700ba20ea4acc5410c7a045c4ac86bf29fd561e2cf89568acf0814330844d006e18f4a7080630d7a159a633c04118cd23a68b780410a8223a2ac2c06702da025aac1c29903f9560613c810f05594fce08b93f2aaff05bc1a8557d80964abaabdc49d020a292aabcc313269923a64748130aaef0c6497951618a82010408b872b05d645824a8c54100821cac1758950aaeb445c0615369872a4da2ab9c829029d4cfe02b933eaae332ec2e99274aadf22fc2c35215a42a2482914c7410eda48a2933c79324cd4a062f486d32a65498e1c09262a4a3494494054a38bce17524ffc819079627fa359d56d0ba216fc29384830d6627e408d94d9019a528c8eb556d8ba216fc293841b01a6132a948c5e90da64a424aac657070a0c1c4aa54b58c9a52d2a1ec65728792f3640788111799533631b94ccaad7060c3ce83e7071555a608180beaa0f198c34c827f2a0d559e8a4911117b6181442055658af615bc2c1857525d6118c345501fa01a3f6c13e8ef29ecb407c7b282052385407e0dc8207238537ae80f844d1bd5372601b8dc8aac7423c80a827f1fc555861f788050b9e174c27985830331511e3b68813288d46ce2f08741236501963d28064a88f1d1ca23555fa20a1a8c86b8230aabb1a5c05280c7176f448410b4b9397562e4a5d6c53905b52e5e0aa8190972b2eac5ca4b9397262e5a5d5cbad176e1d245d54bad8e861d1c5d6555b91da216c0405115a22a031aaacc44d27592e4e3a08b9293db17d44f654a7a94e1752aabc0a301f230baa0cc4a1275930be123863f185d24263088908a4af506492b53198b0e1a9c98c4d8b82a6362a9b7c5f50fe64dba6e8c76d1ba143fe33390ff0d212a26aab8a8920ee1c2c83c5557a0f6420c38c9088a837506c8655555811a024ca03c02d2322501aaa9c089012a05b495651b1806a07b48d890d2aaa3098c664425fa85a0cf412f554f86de0b6aaa6c63f048e4e927d2d54d1f5e18f47d2554d8c8a18fc852554b82aa316aaa4c8f7109a44a42b187e8aa8f011c0a4469b8d364d126bfc2b51afe4812935c78b24d5550e0c19542aa8b0b1c2e98cbaa4ab4954317554387c643baaa0c06f03f954fe0f188d5117a0c9aa9ec3a1080554ee1e0881728fb51f490255398a7e4812a9bd08d1f3608ec80a5535a33e44caa99c79707561f7aa98c849114554be4b7818eaa5b033c06b802caa5705840cc490f880a243a8c5d18b108154a6a0885591b7213142ce927aaa4f124c35785d301650d7629b85390b92172c1ae47518c821d429e2c6972789549624d84490821548e2338426aa43444448f51538d22192491e82ff0e621a24975859d0ec91d462a08c6722a61d42a8fc70f09b2147a22fc45f0d2130ee2b9833d26f92a365468c3a8fd709143f5551d84c60c2c0ec5495814a4f6e34b8218a6fb09d40ff806d0b0d3e262378a4e9e874f6c0e74e7986760d3c73c80950d2139e619d8667240e0fbc73c4f37903a5252798c82b25b5019640f80649e43006c00980989e2b3c549be8f3105de0b8479b4f159e2a3c847cc82eb1f013c8617182f11f113c5678a8f1705ca3c82798d37d1e620ba47a1537d85e60bb4173904aa343006c00980969cf346849a44e599cf24df4124823f1cb1546e3878b90aa33042c158551782160114880551582ea11dc04e5513822e04b2a88c4710d21543e32182f3007e073aa86c0a7119a542e077886d1145542631c81ceaa0f07ac0048216aa0b16840be802d011a11eaa81c157032127e604a85a10bca105c241852713f211ec09a817d019a4972a80c23b0d1d256608b85410e5604b44ac874ea9ff04b44748414a9fb045c09454fba9f653f479182e31f1553f617682e11e7153ee7cd8f4505ce4132a7cce0d089a41d2184c30921a9312624784f2987730ec40b882d188530ee61d8819189153de008801d02923552a7ac2d5013e047c0bb54f382360622a78d41d234d53be2ec85db168953b63e2873898af1dbc62b52db8b264b6a9d0c3e7030649e4937477f8c6e113404293a1082118062c9867b228a18043bf54eb92ee247449252cd92ea248c96654e98092509632681dc97ff14ec29a81488f871f5c3e14bbba84a2eec3408bfea67b167c09d933ca9cf))))) (q (q (q (ReplayFast.packedGroup 6 0xb7c17991831965478e07e8082a3971a74381519b9902306c6514a79888a11342278d1114f2344a8c4c5411a3d460e0268bfe8ecf1f4c3b3452b8322481a27ec52b09fa344a8c0c245046e3462851c56b28250e1e20883870a3d1bbe07f86ee90df03ec43746ef8936428a21ac663275e10d43775161833601fa897c4d9275e224c43680ee9ac712846b147678c9e1d9a380c6110c261c02858c49f1acd42a68978ead2152127c8584c41889255ea5cccb991032204c4068c40a25f44bc85f849d1d8544be24d84a11d690fc61f8946507ed23ae380837311d5449e32487648bff17fc10c491f83ce44bc48f437f8d3209fc9e4912f042d0df61bf837ca1a300c4082808290df018443750a397a2112488989032a3d21be14480a310dd1f8e3ba87e2943f287c53781a7143537260c192b89abf1134209475180821d4261dc585187533e63ce91e298cf0a14a864c2f807630ba622c03b2aad310e01b94e08eff00dc3bf4601904e1802614c82923351bde02186f6983700c49ef49bb84b226ea5fcc64122c12f4631e9524979b20748e54b9f8c7e54025cec81729ad10563228414950309748c042a1854256aa50cc2eb27e5285e34e8c64942b0cbcacd4a1380e637223f5c2ed0fd528463208c6693e71e7c4f9416387d6058a507c0491e31223e132888e941709cc5404a09816251ca356c0b10d59281e4148d5e940b167c9584a03904e449a500c81f231127ee41494568f5f061c3d747b3903e1eca4fbc82928e927d62c6927c873717841cd49f38eea51c2399c77b0e651056021841493e31c949c3892493df05549c9932493d71e7c94649e9814a445237bc6450dee07324f3c0692b1927968638fc3040e38c24f1c0530622075a4f0c0510e8a131499592ae93bb276c97d954c93b700ec24f80fb01850c0e1818371024244324ebc2e705d63f1a4ddc30b136d26e60da8013004e4c924dbc1d903ae184c0098230934b18fc9d449a18af2175245cc5a1012605da411c0eb0ebf219c42e4709a94229640d28aa28c5b208c1e5926a8c4b1bf4ab04617894241d2043c4070e761d0c3a089a5183a26ea00cd25f003100ae0a79206803300644e1402192ae0c742a94019932a021c4d68019131e17dc31681550b3e1bb4a27401993b6263c45c89cf136e006431286290056009c30f861700422774419875f13ae274c4dc8741134209e4375870921a12776205853718c2276c4c789d7136a273c3b689b713fe26862b98d4b1341276e4c785f70dda513c0aa862c9323460c2c2883924e5263e1f3931c917320ac4e7455d89f2176c2ae85630bf64a2489447e9812a11fa2adc5db090e156caa487e9122a15742fd489b923a4d0a1e9c76d0b261e3c40883d28e7b2f345e844e3a59a52da043c0871fa231145ce898e85ef16844f64087939e1cf427184f70bce101c44d859f22fe154c4ab81250e76021c9c58780810f006401580270042257c4b0884d117232bc4eb89a52bbe0bdc043489b938618b60d2898e89ef1894314862d0c3e185c50284f71429138e4e784e3105213de4158a0e89c7226c5038529139e513420384e313e6282c500840f21461a044ee44e39136281c294873d139e30a4a2689b713221e4427b86df0dd226c4203867b2146138c4ed9343081e24644f1892328ce27644f449db803200ac013802113f6278449294671232279c49189d98ede33e227bca070a5230a4a2689b7080e006401580270042276433d90a309c613dc4fd89251236253ca2b89da89ef4d0c94484f689c7138c50449d9940e27c44f789251236253ca2b89d89323281c29489b7080e189430f86ff106e430485486e513ed226e4dd89b10e7a273c4e185d91136271c41585e9080e102c33d899113bf134408784c893231ac4653489b8bd2101c00c840b004e14bcaed473d939e18a431686170c4a187c4db88390e7a2644502875f289a226c5cf8a131836282244dc9d3136e20e439e89910a0a30a4314862d0c2e189430f8a05003200ac01380210bba17ec48b872911361d044dc499193e628545078a17141613fc41589250e82310c48b473d936e101c39e89f3142a283c50b84ff10561e342ee9399122e1ca444d87b30e76279460e81a513211cf64db840708161894314862d0c3e185c50289eb142227d450c850527321e341cb85dd122e1ca42a387b50e7a280c35889df0bca530426480d50a5d27ae314862d0c2e189430f8a05289a2fe42f289c3271627ac29490ba97f331145fc898e981b053460655e39f863b0c11c903aabc30f048d95369877a4da2aefc5370812167c4f655dd8b3e179c2a955db8996132436980d8ab730fb472cc161032d2a0e5418e58a93b174c3ec4c45834a270a621c729293930d62cf8552983b167cadc4a578b9617142c340e594ae2ed40728c34979f16fc5e74b99988a2e646214bd3877e30725e8cbd3104e2f4218cc263063157662f38956abaf00540c455d591a62292ae9c779106d57461298291055121be34a886eab9f44e4632431780a60c5c0eb40858212113c04246358c6a113463355cd84a24f0aae5c4b901b553ae2ee94eb073557262078aeea4532024914513d8356198c89e55c78bd2474aae2c6f115c1570e567922b1591261628b89248de31bc41e383cb159a345456446f195b6567c56c95c31a2a1bb45648acf2582) (ReplayFast.packedGroup 6 0x51e0728ccb229a347c0a380e513c6332a0a3c0e5199617342e585351966442c6888541028e345c32690f72a3a0bec6848d07071a2fe4593839d15ad051e65980e51996442c6888541025215e42b581770aea15ac094867908fe3164688844d0a6a059c542412981ca332c0248f191a3e04a4659814727863324885865306160bec6888d191a12341c3d68bf8828f039466581291966012478c8d1f0b96172429a85b904ca098c1338d091a321f843d68b630a823444945887708d2133a094c0490a6a14ec188816f028d03960948cb314f20392094c5cd0af2064407285c90a6e14ec094810b01661c2491391c0825317342bc81910fce347c2e5853b0aee072467982af04f20a5c8f38d0d02522e9c1c78a7a8253343407289e71a3a1f9c68f803f09fa345c31c8129046a17342e583210662341c1c7811705ce074443f88ad122206bc16083550c1234241bd830f1a421f241d941c9994600fc27e8d170406198403081c910fe45243a647eb80961d723f3cca30fce03d40948235007e13f468b863905e60744443911701ca042c64080a3017d1f9e0948235007e13f468b863905e60744444891310fe45243f38d110fd6212c67986610406328c030874d8e9a07aa425c0e5009601a404c84691a26212c0808ca2909714dc29d80e5009606cc034802d014204a411a84fd1a2e18e40e88887222e14d40618c81019e4574308884a8fd7039402584fd1a2e14d424b925b22ba1d7422284690c2234646898719194604043f58cf31097039403485cd0af207fc19b809703320d1c9ea8a428fd718e410186610d051f9e0948235007e13f468b863905e6074444391bb110a21d4072854117b913f60728129046a14d49ce8d11008619143f38a41196613f43f58d1f0a820bcc0e888872376212c5eeca11088a02740b281308fd70c3c3f54a418fce039429a939d1a2219140218129046a14ec0b78047028e027416f844508ea074468988872376104424d849d1a3209b464044fd9a121f9c0728535273a34443228043025208d417681d1110a21d427e8d1308ea02740b294fd0262341c2a08d1f05fe1faa27ec129046a039429a939d1a22010c3228d0905da074444391bb222e1f9c27a8d11046a17242ba85b9194613b45208c8104da3464264849b0822111427e4a4181f6028c9b347e781ca14d49ce8d110c8a010c094823501ea29046408a7919661f9c68482ed022207446518d13110e028c24e95748fcf03943f381111a251f9e0728a4114f232cc6408535273a34442e485b909ea127426587e7168a0c3c8c44a798a6a14ec0b780470285290608580e48fcf039429a939d1a221fac6018d1e8a57111404e40e581ca344c62c8ca301fe017401a852b088a1f9c91f81c88fcf039453c452b8d2214aa1fec2f31e85039662c87e701ca0ff23f3cc59194614ac01a8129046a03d4152810f1902028c3f3820119e619ac9fa83311a0e29045ee81d10c621914aca8d1097bb0b7c17487eb1a3d290605193ce8fcf316401a8129046a4f3c0e440e598b2080467985cb0aee0abc07291e7106e3482295cd170a56316407e8ca28a57316401a82070392221c42c9117025208d43f38c590a56320452084970186028c6514a4198b21134688852b088a14d4ad48cb302ce466a3f3c08300ba328a1fec0350b9a15e40e4888710b2328c0c8805d01fa458452041c9825208d486981c90c8618e416f8d1f0fd6345a072c1290b9a172c2e485750aee15e41008cf323ce0a6414b8ca31a3a13cc68681990fce03943868d1904d60ff46844a7998b215d42b582070402345c67986910cd6355c23d452b8a6a29e2094d24b18b200d4295928d24ae04a4321873b0b9614d42dc8aad17ba32049358d090fc20bbc3a281cf0562344444380f5021e21646898ca308924f8a935d257251a14ac5568bdd1902492c62c80350252190c3e6926b1a32073c43f88871112452442c8913257233cc2e58577295220da95cc05f2572345c34882b1088a03d404152b9a9c6018cac08d12a49714ac9469257155a2f74a8c8c8097bb091c1218d190f9a3422295c1290c862f7468b852b040e342462c82ef056203d40858ca31902028c12193f097bb495c2e685cb0b9214dc29d85770d22512441b82a90562479c679820118b2022c0858091249514ae94692570f9a346409485c90a6a16e468b8203040e33cc62c92b9196614ac022804b1902344426882470a8212845ee452ba57201a40d9928d24ae1f3468c85cd0a6e14ec2bc802d01424b34085852aa59b04a465982f30c86320412393f1034e2b6295cc5350a760c34aa352b1861a460a946c83924af495c5468d20a51308047a152578b9615dc3ff87fd05360aa2621c35314311d9e2268c428253347c946831502521d9c68485350562495c690959f04864a2464052578f8a495a946cd1f0252193c8c0c5390a6a1d923b3c30f0ecd04a668f81292302342468c824719020c3c8c185cd0af214ac944c5cd0af215ac0c8810b24fb05dc38447eb8a7214d489341299a32347c93e830f062a3424659803f0fd6221443a8d1f061e0c5417f8d070b9617341c68cb3022e342494482df02514a260d290dea4fb34642e485390a6a16e43b286110c92195468b8d11155a49f464084d109422b4a93ec203040e0d2c6798c5927de042c68a9206a4d7)) (q (ReplayFast.packedGroup 6 0x251a4aec67d12b9566e33d85970539565633e94d6ab0318843138702aaf7173c2e88388aaeb13cc2dd85cf0fb91ed62c9882d0bba1e341cb840311ae236446e8729124624743da87850e3217eaab0c1a514d9555e65d85d310720b1aaa9c5bd0b9e132aa34c1a115412ece066848d030e51a229fc53f17655526403952f859a2a322d1c5cd0b4547fe06691fea45b02549165525aa4a54bc7c982491cc954be12282471d2d549675b8fb7048642028adc33f067a456a584c9ab072e2742521c3a1148529065208b08aa4739347a082411e5154767068f9b040e421aa86d315091251caa85c1a5131954069c5934aa9c316fc1c654d78ede4b6aa54c59f02de54baa51c535264e1fba3bec72d0ef952860ba955299d732b466782eb19d53a3676082eb1d195026a0492f30fb551ce008801b01c14c3602f8661261951c62b785710ced518e3cb838ca8bb16ec2df80b2a89f102420584eb003146161659184a89b4c843ef439996520e6456c5413815608c29f9d40b23da1f7a9f1c5e70f261d4c3ee53df8d32542a2d1c5a322b54e2e011801501c14cbe29a94a285a718ac3ba82d3005906765368aa1033a2d72169c2d30e7105c630e877b265d05a60b88bff02d14dae00e8011029115662cf85588947143420784a2902b20549a1536784564d3e0578190a657164c2fd45598bce4594a6f95d8845b179c2ac41df845a08ac30981de92af537c4ab51ab802a04848d5532380264d3a987c04702814b3632b92bea57316dc2e287d8a51b1be43bb94c68e7b1cf4561527f8ba616fc98751878c3a461a938c5e924fd23062e885bf04ca2302935c053286a18540ee525796fa427a926c79707522252925c5e5255148b62d09232a42317442df80d30a46132c0258112a33712249084543881a150a0a5c3c7029546263ce838e91cf18f469088e70d89458658383931659291690387e90e11287650e81a314891fa62c085710fd1448e551957316cd42c611786ad045a061c2ea49dd848e2772825c11b29e60ea40a45019a032412c7b982411cbd412e123823b1cf540667528fa10472406a0ded0d903791ebe11687af045d3f860d38a249e871b342684dc98bce51726b6c7311429291650e81a5033629126b1c3e71b91355e183940497231c2c5c84d218c7a00f42084d1f84ce442a68ec639040e434a68cca6f0a2229c268bca7114be1ba45354d13968e06945344d118d3209fc10b4d0d847208f46694d0980224572683c6112245340e102827f194533ce052820104720dfa665c5f50be61c12659c5e9099d328e0189462990317948e94c75885a17949174b8d83422e32410c64d0d1120062f484ca8f3740a475882391f5d1bfe00c870310021bfa34dc8210d350d866ff8de706c237ca3ccc7990f3622bc99147a79c1638343d38e06980741ac601904c98b300449384c0386c2405234dc5110d3633ea5eec691210d22ee45d8dda979b05648ad8344975b0554a81922c975748dc3174a858c9619244ab490d99760d3217ac015013105ee3c8817b05ea2c221ffc3ff16050bd60bd82f50ba62c0c5cb83ff83422a5217ac34d0ba632ec0bd8b0700ca2a520bdc17b0ba632ec1a5417b82f61e7417a83ff15310bd617a817b121a29e65b4897580ca2a8a486c3a1104a068455391db179922ee53c8fda878b47040bb42f58ba60f1465d82f50e110e6e56783bd15910bd60bd879d05ea0e6c1ffc06516590e6e1e282f50ba632ec54242f58ba60f1465d817b07421e443ce83b30f3216f41df8bad056650d4486876317560ffc1988fe115422a9c547839b12ea22ec49182f504061e02486c59f12192eb61df85d3078a32ec0bd83a1175a1d0c5534bad877205643bc83450f221e741d985cb0bea2eb4825836120260a44269825f02e63c525d6c3b902b21de41a285d319761e443ce83b30f32172c2fa87630ec219242cf825f05222a9c54789b7174f406482249b78cfa2a921e2c3b902f60e843c8879d07661e642e982d7078a26dc448834d24762a5a4dbc9b7078a2a163ce8a98936f0ee42e987fb833205541a643c58f3a0f141df8b0c879f09f41428fde82f71e442e9817b163a0f3c5548b6b0f1306945cb8a74879f1e443ce8b2f14861e241e78b7482f71e445ba87910f3a26dc521817b10562daa0bdc7910f3a2bdc1d9817a8feb069c51e417b8f221e7459783bd0f12100c46a88c50fea41ac1f683370ff62aa47f1908f02f609fc1b447f58f22174c3fa952b1552067c0a78a3c936f1e4456283eb0f3a1e442e989b7147a067ca958aa894f3081c7b049b7965e290c1d9952b15520efc1528adf03763e344db81d7269a013c9b84a4387262cba520c39715f521d629d8bac90970f1c4bc924c86f70dec6b18d6c8fcf340c677820118e91d3632595228a6f11a492d44fd86420d3a1ceccc11b0215046b34147a6d6051a1bdc49d21610c2e32181d08583182c10b414786163172094d121018503960728ccb028e098c2e685cb0a7214ec09482fb05b60b640e4c32f071504a60728ccb028e099c68c82631a120994640812918b2172c2e485350b72341c0e48311062632cc68f87e10f5a2fe4688928b10ee040c2678527147907260728ccb028e098c6848d070392099c68c82651902451c68884a10b7217248a384d115fd07260728ccb05c60b94659943d1a3d) (q (ReplayFast.packedGroup 6 0x559c43f81cca22b00f488a8410acbf099c20691b908f9597608180c8aad3294cb2e90871a3a55a4443565d94a6590c05f886122124ea41008bd71fc5596e082849d275959667cd8e0d007a348412388ed10ca595e4b88ef8acab111c20856458cca487ab1ac697202955662239558a233032488c951aab1f04442985559893a18dc9d64c218c661284aac4a5381463be2525c53120fe041424f8a530a2e292a5f8c65124f52f762278449210e563c83a40bb97ba02ec087907f02162d1c6a88d5316ce143427d8b3916a634e42dd85cf0ba2123c5f8826d000e256c23e4bf1a11a1f7ca444bdd97ba3a7c5a380bb022241fc24e9075271e421c55f964516cd2f765ee80bb184258d42928ef917e248acb26d12316d12fc65a98af117e203a49d08aa2ac6b2d1c74f907f093e423424e90750ca22f7405d8c2116ce283427d8b532c9a4a14b1a564d9c1a00c407a8d511aa659341338abf1f365474100846b1fc650b412f93f71139594e24f849d211a55f483a5651a002191c61f4bdd96ce2ce455f867f17b9593e26c8b54ac9b08d41a98279043a405405282132c97448405f564981f23be2b23c1071461185e24f84a120fe11a483a40bb96ce2d1c51b80bb0a2a41fc2988abf0c2e11d484396458cfa2da230bcb4716ce145483f8e0d0c2e09b474f964381ee3be230bcabf168e30846a88d53211a52243cb87db179e54cc2f38617071a590c74f826522a65472b21d08d016a128413b928b20e9185e12882552a3a3a7c2338616ac8338347cd951d0402191c8958fe2aad3445cab44971814603dc05f47b392e21ecaae0cd1b16620f1c58655ad846a0ac2618c5bf0b7a0fbc6184c3398662b9c1dd8ae4a4f349e41de83cb166149e657383c115f130fea7c908698670ef41e18b0c986349e43ff4c25ac821b943738aec9843304c5948c211a2a2c5c1dd906b07de54e45b64c2196522d9c57883bd20d656b41f695c116d92fdea9c8b1697e73084612850d18552fc65f98705211e2fdc3738bf097ef30cc3748bf697e730c461f8705211e1bac5f955ad962e2bc455f81e31fc656b4499908f1df20a1480a54bfa97e29cab20cb7315f21ba45ad563f84723a7ab1ec9e71fc558ee5de8b3ca97b00ac55140bb95b22d1c51b80df01763a7a609caa317a700ac5b445e38bc652f25d0cba1079a2f4a5dac3cd077e304a5d0cbb507822e82914d229147545eea15917aa9132daca448b46ac73185431186d6937326e42534bf18dca2fc2b1bc6ed0e11537e2cf916529be561a8e3c5230912471c8e956358db21a8494f534b823a4d2ab19cf971d3608e4808402b831600aab18d3e305ae4132968c75725a12fd60b083ed0ef22fd28d7c76d259646bc43d562f821605dab16c139117158ae4bc8cae92b301044ac5629846a0aa2694d3931a51589e11a82a6ac4b1d04a4b562385f24912afac68100f6082aae5ca850d1130f6414881f1879564e28d878683cb36f488f415183ca0542196c83927421c220a8c151065930b6280867b185938864148e20aaf348649495497a43248725cecb9d079625e2616c6e50e4a252447b884d1859513e2448d0124d9156e27c855aa3630144ae544e38bc2138a5cac20123610f463c783d097272e4c5ca4caba89e32aa97bc7a1292d290e30892f69483290c5204b918c662e427a1c5e91e851bbe01b86ee9abf18dc6af49dd814627724edc24713b552b62f094ac9a4f1c4c69352298b1a48a261dc5791875538e10294e2aaab1e74afa526b860a49aa68ec0351a3934862508d20a96f099cabc4bd1806e2f428c1c0512b25362e97c9554912b4be444a44e3903e138a3c1c5e10f0535fe2bf8d8a87a30f446bf41c3a306070a4edc0a313b552b640f94b690132024a565599814e5662693c2851a4d3d960398f64861f0c3c8ee448382fa120218dc483063636aa89bc187091a44da229c67b0b2e114ab10c3ef0de91a1e5428686ac3f04d40c24d0f82b2343ab0ed2450789586e2cf813d23ba0f1417f92449a0317cc3bd8d00ac3318bc3ab84212b0d0f160aa888b0789585e8bf834a9b93097c1a247998f22179c6e492d11b711bd63cc86f4ac2b1b7c0f0828cac27205cae054cba1fa56cc31754a5854a0fda883c6af299616ec8838db8a4a71ba4a524e258e3e494c4a585af1c4925be29a896e83d307a435356119bea22ba92ad0fd24a927fe375855d13fd583e02b847cac1b13b400c560ba2721b5ab04c5bf0ba62fea8fbc50b23ed291e1e583c7148d581e2dc85c909a158162e681988a7f0f2c40b853e98d317a46345269899a133c20c92688a7f14fc20155418b0e0ec4aa05539aa72100ab01c3e92a5558064bc862cabff191c89544578cfe115a9d9c6d1276554d62f4879117b21f7c3ee86c728c254d2afec16107da1de417e8344abf7194423e55f9845e004c0ed55f787de56ac00c9324ab570fbc3128585032d200e40195ab100957d61f38183071d57ce0228f2101b54d3e9a78706897b12b425e85d4a55b00740a992ac98331874af948af8dfa00644574be787760f0c5f34c158b9a0642607c1110999230e4618c191186303c4618501182957ce3118702abe31b4c8f255ef8cfe1c92af6c44f261957ae3748c6aabd3144439255e783c6157c43d55e58eda2e72aedc3ed032d56ae3c88838ab530584a9594312ada) (ReplayFast.packedGroup 6 0x44aa489c4752c8911860b78e76826300c405194e501bb4a0c06040bba9f2533490b927a815b02b406e966d015a03743428e9f14a602ec230907f026224fc48990871df203ecb3390750ca24a1484790ed09b228cc04a8941834a29aa489c46120fe04c42228f9b015a03743428e9f14a6191c9c78a0d20ea405411c8912927f118483f8131088a3e6c05680dd0d0a3a7c01d8a53017608d412b9673202a218442e91091222244c83a938f210e18e49d282031fc6279c847892f9a4e3be2489c645093a4452098c0ad01ba1a1474f80bb2ca604c2230cf9b015a03743428e9f017613d4088958f0a5a118448986db125e28e45188a2504724054506864f196228d4492891b129e4bd436f9574925f037405686852c923a7a489c0dd015a563c23490752692421c3428e9f0076294c11a8257202a59948478ef9119a228c88b93e08d0b09b408580de8d0745b409740dd815a3834341826714163a7c342907f01ba597c36cd10b20e91a16056868314163a7c3298267250a423c706940f271a341c36c90150d3e20848438685088a24bc98d891301ea340c7f181db0022014c45c81fd03fe3454384492fa51646648b24913815a1a0c3298267250a14b436c86a126fd1a1634180ad04ce341c4109087223e53e4b1d46839c1a02b47cd868320fe1a1474f8a53125e421c48984452cde41d4322965a925f3834341907f0d0a3a7c08280ad14a63e6caac875f20ea1944b3849138c8e44ac5068fe3202a33cc493908e8d0b1a0c83f8e0d1f3600d4056826d01be03d477c805d0d0a111448990872a3a11f404180510ca2214c0709285122202ac8478d272029244e77c907f015a02ec495908f21da13645a1851116a91a16341907f1c1a02ec5ee8b330a222cea341ce0d1f3600d405686171d3e1a0c222966f20ea1914ab482352ce246b432786472122421ca8e8ef929ca215442d888111ca244ca84950f1abe0b7c3a390e71e8a1a1486a83310cc23f8a341c0ad0c2e3a7c5298e0d1f3600d405d85312c8214a407a84d51df2017434190870ebe08d411c86db202a2834b2894e510a6219c0d080ec8ebf00d49e78d1c8d0702b42988ef90a52135407a86171d3e294c323912b141a3f8c80a827d047203bc3af80be8c2f043c13680de81bb447c83a849d08922cca06dc1a1154902b606d908d015a3a7c06e907f093e02ec30b8b491a26145c04a8b328c2f02b48468e9f01ba41fc24f964681b742340568e9f01ba41fc24f80db210e1c645a440db8c2e036c06e907f015a3a7c846849f0c9a2d2438796568c2f42340568e9f01ba41fc24f80bb02632ccc28b8b4881bb02b474f908d01ba04440988f9b274641d42509649146104c606e80ad1d3e4234123958f088a185c234966b20e903760568e9f211a383401880dd0d0603d477c80a3125e421c61090750cb24a2c8859147287e14f411a82df1e8a25c40b3886110e604c2497c0ad1d3e1a0c77c80a301ea4234348844508ce41d437bc63d28311a0e06e80ad1d3e3834018908d1df203dc4c48a31094241d48859147046a094418882fb12e240547a2904d10ba045ca7f4507846a076a06ec0ad1d3e3834018908d01763e6c12380db149614a407a84d51df20174051897110c2217488488672a9a03b4077951d0402063413c8fe327ee41aa06dc0ad1d3e423422291192cb241d2056d08d017602b4087810b20fe3be470680db04ca223c843844f221641d423e849b1665036e7068f9b0dee08d411d901501564d6c070908f00a21bbc83a40ada11a02ec06f825504ca40547cd8683008a036caf980ad01ba41fc4978507210e080cb1e816c8a0f41fc05d938f08c641d4276849b1686141c518492f9446144c55c40ddab060372341c0df04ca3e6c11a8e0d0dee00d483f9251134a221c42c8ef900ba14c422291e282db18e483f8ef9003635446a9908f09de1c4c26c828521ca250449f892f225a23343418203037602648d08fe30b4205b4a288101068e2922341c65f0d061114790443589b210d2ac1c10b008a35446a99349210e080c7f195850afa01a40ba809928a211849ddc33f0b0d0376022810b01ba405411d863f2692421cac7844508d241d4b3281cd211e2224489927aa69311d4ac74473ab0a026423084732b1549467cd8e0d1aa2354ca8e82011fc614b4298866b2a2230ec21b8587067e4694a16934905320a5c928527b8e164eea37bcf9b1c1a1bdc83a927b2a3a0804325915f1fc549ee028863f1c1a00d44d28887111221648a589132c6a49ec308864b210e113c38c94e30d06020c7f1865f00b6560c847527b9c1a49ec222808300ba3be2b1ac0f50a26147406e96350d851bde7cd863f1c1a00d4224849b17a21bdc8dd951d040224e44438fe32a360744335908f05324fd4b3ac331232e439ab39c0bf0a26031ab37cf9b1d3e383401886512ce259bc082907f2ad2119c31c9086ace33e6c11c8a0d202924c6a7289310d0559be74f8a531f3600c405f886110ba44248888d1d210e3be45069015119a595e8a1908ea237029434b8f450d8600e488d51199f36091c7068031223241fc23390871a3a221c88b9656a2333e6c123863f1c1a00c4082849f2232032484788612212434ca8e864b228559b63298267278559ae31e8a53222959a6051966781f65562b32c9e71df23f8cb31c2032cc3)))) (q (q (ReplayFast.packedGroup 6 0x559c43f89a5039a38340e0cf8920e9036614a86a90e9101b605d8665015a35446a9829917c207f403686890c261c04381877909124e9ca8895408177070484380bb01b259b47068267015a125c505910b03973a7c83a94f914a618dcb2193ac838302ec06c865304ce423c056849721ee076c885805320ea3d1420281c1202a06b434c81cb1fc6198ca5b82fb21224134320828a83972f5c05d41c181b202ec133865303b6004c0568a81094e17a43cb94b70fb9036677c8f9b0396421c06c8fe3040602ec84780ad092e4ebc446885f11ca0a0c74f8a5300760702141c639092e12fc262907f20ea010cb2a40d9a11e072c8438f9b0c72036405d80ad092e0a0c80a82391d3e12fc262907f20ea010c223841111c6244449742838396421c06c8f9b050602ec84780ad092e35446a9893d05223be41a9826111061ab474f801b014202bc01d841527de4fac33a832109e6183c83f80fb0e26556426c80c120ea21844329169157622c448283830376147c82681af088a11847a2460f82220aaa20ad087015a125c706951d01ee04c422794f9096e41fa0e5c0d91f360a0c05d908f015a125c5eb8fe303964054ab182391d3e12fc262907f20ea1054a8c8e0c882b1914021820100be1124a6793b4839702b405d8f9b05062f5c7f1908f092e1a8c6328ef900c20a240e58e9f14a600ec07c80c110c2217489f8867275e03bc10084d509b2383483f81112779072e05685e901763be48478d511aa612fc259822120fe4a3c630837d09b241ac0c68a9e82db017407f80ee81b33e6c20a90870c1e405405d86731c1a423c14180ad092e03640e58e9e81b312fc2598045021605b406c4673815a125c68e8887222e46ec5ee94cd0ce5183e7cd8415210e18e414180bb211e02b477c860f1fc6080c9d7888d110207349d28673a0ea131474f460f9f36421c31c80ad092e35446a9829104c2220c74f801b0026008c050803b018e218488490d3295e547416f81fd03f219cc198833d2a8253ec0ba8140882b3e6c141908f015a125c20a90150d322ab43078fe32ac6080470695191d3e294c5db8bdc8c1f02ec323908f015a125c8958ef9088a233444f88a32226445c5ee8e9f098a41d402186450821105605d8f9b211e02b424b8ef90c1e29247f180610512545c74f8a530076031c430885d10ce06a483a84b720fe136407d80ee8353444c88481a9080a191420a800f03a214f408a812705be551c7a2460f815a02ec7cd82830d4631942f481b50c8e354c7068aad040259047f19209127a0a443358019226e220a141c0bb211e02b424b823504da095c74f90150397292c5ee40bba11e02b424b908d0d2a072c11a80bb050640540d6824104763a7c7cd888f0e9633249e190872122442c318865f0c1e41d2141c235211a1a5424b828327da33249e184d32216421c31886571fc641d432f90910356183e202843593c60bec3078f44850742347cd82472a2e3a7a05dc1cb046a423c8468695015a125c7068283017640540d682411d3e013c44790870c66197c885907529f200dc487874b03ae424417d872b209902ee706908d015a125c2698fe3086a421c3198205221602ea21ac4d31fc6017c0d580ad092e223c32690f71d3e076c885803100a641d47a284051df203dc05180c110c2444c007916f022e424417f904c850738347cd82831fc6423c100908d0396091c74f8695015a3be414486ef20ea12e483f870f08691bbe84682471d3e08d4377958920fd0a0e84681cb1f36091c74f863f211e02b424b8283210e54743858ef9017612e483f928f2c9d02ee70680bb20e90a0e0e58235211a08ec80a82471d3e02ac14891b7045d072e847908d015a125c1419087172224d449b91112226072c49c8e0d10de573412886570cb2424483a916f13c63d1249cc1cb211e02b424b8b911272445c49b9113126a4524a669075185e3f8c1028ac8985f02b424b84d3221640541328e9f014a00c406341cba11e02b424b8b91126a44440e5886f90de40525eec03b2351072e0568497172224dc8848f9b1272445c49a914903963f8c1018ac9a75e3be20e5cf9b1a3a383405684970522072c3a48e9f007624fe52980c68e9309549614283a11a423c05684970506223c3268e9f0e9238349f694e92b9a4054052893f1fc634444519117018e031401c803d01ea3d1483a943d273a11bc2f291dd013924fe847866b27de24fc77c82a520fe4a3c38784d901f629523a4c88f1d3e423c056849700622b24326869509a609447f181db21ee442c0d5866300a641d47a284050c7a0c4c17d90910c1f4134145d16f0e56183a141d08d211e02b424b8f9b050638343a48e9f00760a2c564d015014a031c525c85d222221be4668ef8851702b4847908d050638343a48e9f14923f8c77c886f05152926335829127dd1d267cd863f092e545c80a8ef9119a22948a5951b051750e483f42839f3618fc847803505063a7c3a48fe305163be480a8c7112e11d2601a80ad092e08049d48887222e5972145cf9b052219ac77c93f5014603dcb3a8c2e8507423c056828b202a00d431f84971df2233444f88a52212444c8a581d12a362e7c16f907f0f4a12e483a841508221d24222828321210a2e12a828b1fc60804556428b84aa0a4477c93f5066e41ac1458ac8931311bc348493f88ea) (q (ReplayFast.packedGroup 6 0x5bc62c809697b70c44abf48bb917638f407e8d94976f2e3c3ef493f8d5a1c1449f8372821304246ca4b918b7a458a5c7c5bd24ed2b262df929694a711143484a4b9bce381c1208d94942f042c02293d6927f19bc276493d84fa403a260c611098124de49e906f089e3802497c937125d24f622384491c09239647290809273042c04e4937926e3b5c13d8edc926f0a1c1408fc8926b3714703823b1bcd24be7768fd504fa401a377c6ef20f124b6841900d050a3bca489c0fd02020012488d0071f1a08ec83448bb81f2040c6d34883910622ea487cef51c7a091c7664905848e3a423fec7fd0d1a47b2472cf9304764032441c883040608146e248899d9a08ec76e48839f2638141008fda90df15c4a164767a0f23e441238e948ddf402c11d8f908db30184a9888408d87069453a4673905620645bb44358cca0dca04dc01b0026026a064c4350191183e2fb956e8a3f22fc0cc44c1a46207f2239c01b045d03265b4882516e90316027805709a1000e0628003019110d64158c3c882b00c404142ab87d6505a145d43d06263dbcaee835083b72dbc4158b66839719348af410d9a9a34ec2a08cb681774444a8340ad80d20114086847281432d5427f8b6680db11142154027817601b4013966d04ce194c70680c7210e028410281db1fc60044ac640a1817601b40138267018e421cb368e0d015a125c5058e9f14a600c41458fe300be028425b907f020a113c0609283010502860568497017601b4013966d1c1a031c8438a0b0395009e05d806d015a3e6c01380a11c1a279c7f18203237e421a141c23917b906a6022810b2b0902867cd869d00e60804a8e96411fc6199487892b4804f3e6c03680bb015a125c0138e0d035241fc050901503823a7c01d823917ba218488490d3039a18e483a908708de249a0e0c26d2a31028603680bb015a35446a98257052a098444181311df23a7c05085e9098203ec50b90752ab2421a0d4c06d017602b424b8d511aa612dc25f84bb20ea3a7c098901504722f7497d81cc82631a7412b8295281642c43cb879d0e021b5a013cf9b017601b4056849700e604c47f1805f035241fc013901503823a7c11c8bdd0ce6218484388570c8e19949c090d08383017c01a8497098a41d43228449082223b442d81090105009e03680bb015a35446a981b504ae0a5413088830d5a3be474f8027015e1054323866524da285a0d4c0731f3601b40568497096e12fc83a8e9f0c8a06a480a823917ba4bec9d441a980da02b425f8e9f097602ec34e8d511aa6095c14a8883281642c477c80af0f2e573c20a413180e602ec03680ad053219c48e5848902624e9c0fe413180da02ec3388299239602b425f85211d3e3be4aff841480db02ec0568497211a01b4843863303523a7c14181311c1a070483f84cd0e32196488595cd287e08d488d9014838302ec0988e0d13ce3f8c14180ad211a01b484381a91d3e125c08882ab1df24054051827d04822e3c45191172c920312098c131050602b405d908d00da421c0d48e9f092e00c41028fe309a60a8477c901520d609048879121278904c614180ad01764234036908703523a7c0988e0d13ce3f8c3308435099a196488595cd046a070480a443593ce3f8c0888ef9055640541c1c6970482462a155c251052a0aaa098c0ad01764234036908703523a7c319803102623f8c1c1907f0e320414af6438380da421c0988fe30cc202b405d908d03523a7c0188283092e35446a98ef9014603dc61080c120ea218425484b5227e018c5ed8279050e4054835825106fa4d5a098c0ad01764234036908703523a7c01882830c66125c14584d3046a3be480a80f712e21a5c098886522961b0c33d8ac2850701b484380bb1f360a0ca8e82032c790a0e05680bb211a01b484381a905063a7a0d4c633092e036480a81ad0d2e06a47cd804f04ca0e0c3a581d72216424483a84050a3e38344f38fe30cc210d228fd10b20ea0814a668fe311c60a844f182fb115a3d148268c0314310e0e0d48f9b04ca036480a8697092e0e0c706810b13ce3f8c33082ab04ca442c83a874b2122279c7f180d9202a09e414d8ef9014e2f6c446912d11ca086c8b78353180649ac7a2438383523e6c132849705163f8c1c1907f29c624b447294cd0db10e0e06c9015092e12e483a876704fa3be2145c073053219c40fe910b00b641d4a7c94cd006e23b442d808301ea0aaa0d4c0d9202a1a5c11d81a91c1a279c7f1820313ce3f8c33080d9202a08ec0e0c69723163be20d4c633092e347444388892376452ca6686c320ea1c6425c907e80db01b405d80c78cca2082036c0ad017601b47f181c11d3e423424b8f9b048e031c80a869717ba217488888411df1031e0368fe305163e6c1008e0d015a02ec0e08e9f007642341238665092e0a546468ef921e20184051868b018e192c43081a920e90a2e05680bb00da3f8c0e08e9f0cca42341458f9b0c9a487c230901507063834489846f09990e0e056849700be00c41c18861221d118612882950d5257e21c1c4452226215c69090d120ea119c83f428b815a02ec0368fe303823a7c8468283892e091c01d954d110e445c49f41c18cca423424b888f1f36036480a869704760a0c1008e0d1df201840538841113e07040d4c04303510a0e4478f9b01b2405411d86651df2) (ReplayFast.packedGroup 6 0x25e43f6469b874e01941c88b990d362ca442586ed162d1a6e1d38a6f16ce01945cc878b07220f045b4859b236632bc99b8b5d12fa2ce4394831b0bc62d1a1d3c69b074e1e0a34dc065074e2de41d38b710d361fd41d3884f074e0e440328b9916ea1db45ce8af6909f56d459747f580ca2e641d3869b16ea32bc4c1891d0fea274c4e88a7f103a2d8c4c28b3e8d371b0c1d3c69b068e0e9a34dc69b0abd1e365348a6721e229aa34dc3a70d360d1c0d287090dda299234dc78d074e0d1c1c8878b078206941a985dd14e61db42c993910d3626b23c6c3a700ca06941a38a76874f01945cc878d109e0e9c4b18b18874f0e9c91889a9163600ac54b49a98f160e444bc8844874f26a42ee8963161a2c6c1d38acd0d76280c0d38b0f103a28aa4b1c78b12c526a63c58963034a298a4b1c391108a0f1c4bc484f80ca2dcc032878d16620e9c57086bb0bba2ddc4b18a03034e2d0451f881d0f6b069453b478d80ca213c3c6855f16de271c4e281a1154a0f041c891b3034e2d7c53f8a388f1b01945cc884f00ca1ed41e085dd03421e341c88a97154e1dc42c991b327221a6c92894688f6b0f041c881a70f6a2c6c4d389a914564b0c0d28a7f14c51ed61e085dd034e1e341a981a50ee248149c8897d0e52151c4d687b5136f2cf440e8a3a935b0e445398a671a260c6c6d6484f909e2dca4b1c1a11555213e1c88d1b16ee2c7c2c98e21158d1bd633e884e810f2ca41d38ad880cb01940438b688abf06945384065810e019417cc1a7147501960438b7500ca2b742af80c90dea0cb41d385dd0722207459e89631242237c59682f915e9258e8a28b6e8deb021c2af95b70659157e04383e5834a29ca168c5050dd227c2155c6f505560062043c963068e0f940438ad9010e03244db8391074e2bc458b8abf1866078c20188d511b222f4491855f05a1258e1f289b7010e03244b18a6f033656e4551496395b20e441d38af114de2c5c55f8c33029a1dbc20181e323d5021e4db83e50722021c56f83a710562cbc57b83bd034206940d38aa914ea28f41a3881d163a2cfcabc8ac4903b0c347114087936e0f9440e80870e1200ac548903715260e9c54c93ad1549021e40e8593136e0f940d281a7135a0d4c9da808723c620741c883471352269c6198a7f23b64ca2043c1550f1a0e443b7896309c61cec0438a3523ba30762df8190810f1e341c8876f12c6021c39d84e3183a2bbc3b784e3275a2d7a60ec1550b3e04f453f8c1d272636f47119346a76b0f944db8593103a06940d389ad14be4ed4aab8a62a76b069453893ad8ede0ef43da49ad87224eb426189ad135628b453f8347164e2c346199624a75b29741d38a6494ff167c09e9623078926de53f89b715520324015535790e604ba53fc3ef032a065c2e9858528bd26de4db870900ca25d42c9839115220e9c54c8347152e0eec5c38e21154926de0d0897480cb01945ba83e580ca08d44db83e5076a130c3c149b780ca26dc1f293571056053c0d28a7e936f01943fa83e48f07068455443e596d601969ab806506cb2da4196c1a1154d019611a832d276a019217cc3bd080501969dd8593065a03241c8834700ca2a5c17c8a930786100c46c8923240226dc54742f9819201941968235076a0d1c54b92071326265426b879d07220d941f293ad153a1afc3c18aa1027a0c3c94d85bf05f2524c8e053bb865a08d44ba93b589860ed29abc23513220ed23fed35726ce16143fe53ad89ae0d945d985710b0a47041868176865b08d419683b4a75324942828b56a4a3494454e53a79286160c0cb53a3858e0d32155c6fd05553b267648eeb05ce3b529bdd31314861c0a9a4c1a314d54ca658694ad1629178e40585e29bcb080c6f252f5909a18b457a46f587d61bd2961cb1f23662c5295ad21d068e2c6294bc67b161d40de1a38a969d7f3afc81b52858c264ca2941c5ed293549de0a78aa4a4a30c6c54d5231879a0f1c54b52179466067c54f51e3868e28aa2f1c6b90bc546a61f29188a3432534393518b94022c846168b2494030f04a3f47b38f161db43d98a009b5b29b4af08a649b4b0f345494da38b0613c26cfcda31b59364e6c88d9f0476364a6d1cda50406368a8b6caf516ee1bac5ab516380ba4f7a75fd16d047608e475f4e47a2c6391c0828f04a06f40dc74182471ef545b67df82411cd1458e07f80f71d65307e60f8e7d01fe38ea60fc0f7020a3b7a013c1db004d11ce3518257052211cc50686d70bd2439a49bc937183d44de19e93baa2573e5c76682851ee1446e351825d0ca657e209bc13722d541b676e82391d99357e88d8d94821300dc6af4107a0da041c08441db83b64486414882d16d141b674a81031c05307e83b8e03089a41b25f9cc1f17e5446e6f382391b89446680682391f25445602481dca21f1024205960c9847308c5b350e78d46502c3cb90b09a1b03946868c86a1cb3e4c74b82392019401e7c6900704723a4230bc4bf0c2d43561238e9ea1a30a4415744738c22184c23981fc85173c6402b828aa1070a641575075abaa349a805c2a515e5316611d8c589f1317541be80af0e0d3dbe0d38a389df3402c9bd8e949ddb1e449884e77834e2d9a688c4450a61340e433885298e300d49e089a498b3559c43f89a4987b0124a024c2fa2e6470220ac05f08293086889916e97bb))) (q (ReplayFast.packedGroup 6 0x3af280bd14526862cca7a2c5e52b0d36b659585111645346e03e8454999b184c1194ca3a9ce449416b4c818bce515262ccae325822bea623c59f228e4ceca029586987745ec11948fd91fa160c21f894691fb23f427985d10a3d30b60ed90869847076c826809f1e891bd640786f48b2b16542cd8b68982741441ac901c980f076c82647ab8f5638ba600d1a5224d2fde2f394a88f6f0c443db4bf585ea48e25f9caf10dce2d9a5f8d19f24dd2efe5a78b730d722de25ddc61505b12e760fd81f90c3a007416c4a338a0a14745194b8397762efc603867f18012c7e97c940683cb0c140f28556950f145c3c342f5803a0bd253fc1e32be928963a092b6940301948c249f18dca4bb24f4c5a10d21274e293869081bf08d406f49c1906e430222bc07b08ad26f60c1815511161bb49c99503005a135c1a549b7812a388c2d08155111604e4099834711ce25c24d6c3b31072009a44ec89d2ae126a62e884ee930b44749d34971805a05f40384959a28a145c33f948a91ff4e1c1ea48f98d221684a5a48d782aa235a473c5f7182a50b246bc19122e243e2460c535190122ae2f489430aea474a454c5bf21e5227636f83d48ffb4e843fe48178892596a2c5c58b28ed0f5641383d486d3205c1b4489185d62562425c065228120b68879330838701940e1481d81fe458a405c20118b11e865f98c228f0703d450f4673806225c2314c63324f5178e4078c2c8b6301941a64559a2fe15622d6c06523a916ae032889c8b470194aa7458f8afe30ea2b4c06523310c7e032831e876f01941db43af80ca0eba1d9c065076514ce2628bf0884b0194aa843f98c26441a1ebd4c124d10eb601191aa875301941fc4369878254e21b1c82d2bd10c9629d92ac86370fa4ad442d3840a4c320b4c04702d10ae63d095b2828f051c9a642ad848227a20f4c87503d10a3e31482d2851b0814651424d84ce23020c9c4a111cd05461c98890817b0f5c8d740b983f2057c86e40658ce62da45b39121297a0a3405c95b700ca02e43398b67075a2bc414782ac817319cc5378c4700ca19cc53783a916520e445b38b690b3602e4578831b051a0fbc72c40b980ca19cc5b4859b16ce44840c98b47075a2b6435e83a9165227044de839105be0ef4108840311aa235c46c88a9117a2314453892306c6093412580b9017a0c9458b876f1c42054466682b924c25422192c0650ce60eb456c83a9165208441de828d0f222fd4b0a9274851b019433983a916520e445b683c116d22a34b15419380ca19cc0c9917f16ba2da42c68b6707522ca41c8831b068e064e50f8325051a19cc5b381932b6e2da489094bc83271c24032867314de2d9c1d48b2907222da42cd819306372c5c1dd831a83270a3419283ef291e19cc4df89c32b52064a192c0650ce62d9c1d48b2907222db41e0881717ee19cc5b684250ce62d9c40b8c13064a01943398b67102e17a41d68ad9137e270c1d48b97103a17342e98b6902fe462a192c0650ce62d9c1d48b29051a0eb456c8a6f03362a8ca9d8d15162d0a3603283ad051a0ab218dce21157d0a363398b6715e20a345b49121297a0a3e0328673075a2b641d48b2922422da41de8347103a2c5c59c876f17062e6a146c0650ce629bc1c883ad15b20ea45948af10b462db43c88211077a17a44df89c30e12178cadc80e5162e05340bf8b530dd20da459c852706362d74299858f0ad20d8c8908b9b11aa0a348158783202d0a362f688a9051a0a3c1928a868ad3019433983910752202c59443698ce601945788b530dd217b40a683ad15b20ea45948211077a0e442cc85010866212c1b185ab06d216b42d885688b5717b42d585af0ad3137c47c88ff0ad222ac192828c90970194339839107522ca4578880b877a231c46b9121080505fe2448523262a474c0c0817f242200b22d1c3bd2c25064e1f785f50ef2580c0b08bf50326168a212c347143d0c362c4859514d9064e032879128ce1bf400c87790ffe1f2493390e302c22fd41868603281a07c40c98425045919ce03286730e1245fc0d08aa10bb216241d48a99240e202c552882d10962a6c8a289151232246c4268923129e2a9c5be83d5195e480436f8aab21b62a5a425c065075a2a941d48a990722212c0ac8a97077626a45534673901626b4adb89ad034e01941d683a90ce626144db89f1103a28945168a01147d261603289ad22fe202c1d683a92b8a345453f89d3163e2dcc5b2898516ed29fe5958b27161a261459649d380ca19cc8bf878f13a617645008b6093a701941d495c10ce60e4453f89d3163129fe2c885172722052c3b68b1a93e301941d683a9167a2c845688a011681274e20188d511ba213448e9145165648145b949ad834a202c03283a9072229945388d1514c60eec53985931c42296a4d4ce21151d26869c492da930b1dbc4b1c5d9109f19ec28b8f309097168404a920a901701941d682a88f071fe4816469b8912148ca58931523fd178e3c885f7220a1ff49b3822b015e1f3c4d043b583422a421d3c1a115310c3e0d28a64810f3a1c1238f7e80cb0e9c5b58065074e2db41d3808700ca2e646094087874e2d9c34d8155074e1e0c043869b074e0e441e08b69249e46cc4be8b5d0e520c3c2f185e5168d021e04382351a960ed23fac5bf23a11e0e1d38af107961b9c405878b0722) (q (ReplayFast.packedGroup 6 0x5c63cb83ab0562060c913412d89b605642cf917f0bce14d40b892370bea17142e3812d054e0eac1588257106e54ca158cf6507150a9eb0f86210c3e0aa40f983dd054e1994158943118fa00b2153c61d0c4210e415483dd03e6311c29a859f02b248dc2e385c50ef6184433b829505620e2c04a8ba10732101a096c5350b3e05640b892370b8a186c2f393bf025a0a9c3ee826b0aa10a9e09685350b3e05640b89237277e0a9c22286210c3a45fc2f3853d0fa61374a1a854f1ad6311c67892d70086191420991bb110e074411a8d0713f20ac226ec5350b3e056491b8d530bee331c6238cf105da0ffa096c5350b3e05640b89237277e0a9c2e2865d0bce1e943ef92b91b0e111419081650a7a0ebc11a826904a6098c64e8d2319e21a5c01d863f032635ac2a7812d06620cbc6828d61172a2dec63b820308de35f2153c5f5151905c630e917f02e2137415387c2918738b41008ff6854f230c153817109b605642cf85352c3e295c1ee82ae94af1e5c3bd861f163e11042c38c97055d230e0b882b0854f05c446182a7240e05646a583ae918713748bf81710c3a0eac3e1cbf505b513760b881590ef6137429a859f1a024f645e644dd82e213741f492068f331c4c3878fb71fe20804713466f960a0e4c59544dd82e20aba0f8c6ed05b505c60f8917f0bce311c310861f0b3e14d426d81710aaa063c1cc84dd0f8a19bc2209127142e32cc016961f106e1e64154942b04ed19be4f6883689bb45fc2cf81710732136c2f3818f03e2311c3bd81590a6a2ecc26e86910da62a3415481f30cde161c33b8cf11afa0a546a78ba48cdf136c2f3859f02e2154c0ac877b03e2063c8bf839909ba1b4c15481f30a6a2ecc54684b70aaa1efc3488c470c42187c680857b0cde11048b491912abe0a8c19794fb15962e0c5458e5b210e40d41ac88c289bb1f7c52b912717210e6608591f282e307c48bf85e7188e0564310861f09b6167c29a81350f862ecc54684dd0fbe2f3c2e28797175a0ec40b894a507312ece3bd89ed0cde44ca26ec5e70f8604d40f8917f188e0564310861f09b62a3469486d3055207cc68a83990f2e0f745d98895238213721ccc6912afe009c1cc8b8315623fdc7de82011c590e661cc839f076934a63e185e7151a04d40f8859f0a6a0564680877b0c42187c30884db22fe10ac6838a0d0a521e84ac382a51aea1efc2c38d2908822c7c8c88f65865e518a694c1590a6a167c3bd858708820ec409a817107ee52a469447c3826a07c48bf85e7188e1dec30884db02b2167c29a8ffd054a402c85080d5277e0ec42c387c30cde153c9258f64a143136c308900b03e245fc2f38c470ef6188430f81590b3e14d421595870f724efc87c858704ee1104923500b8bce1f14369842b2b0d3ff630f861d0c220564154900b0f763ff2805c2a903e2187c30e861102b2179c3e187b91ffb503441b47c38fc207de3c8883683e345fc2f386210c3e187430884db0b3e14d40fb87c90aaa561c09a90fb0f860eac154816f03e11f0e3e6880707220564680877b0c42187c30e83af286a4efc41b8587179a0fb4220802d142e13d43e18365029e2ef454c8aa518122a7a3e1c2a520162bd4ab98a9283ef1a448bf85e7188e05643bd859f0a6a07dc338866f0b0e3ff45d085550fa64f4c3e18111116d2e86abf8ba09ffb311ca548ba1916e4f4a3e1c5c327a632cc08588b683ef1dec0ac859f0a6a1f0c5d085870cee07dc2e3833102452e863e185550fa6136c2cf85e7031e443c3bd913322fe311c0ac86210c3e110433a9127151a285c016961f075e09a41528ac9024606441978ba121423f1486482031ff942868a0927921414506385870f21752e865b78ba1029e495a50bc0cd091a32ca3e1d17f0bce0564310861f0b3e14d468084db026a07dc2bd8441005a55fc3e187c10fa6153c86c924b0a52044a3e1c13502b21dec30884db0b3e179cac387c321f507de887877b226645fc2f38c4702b2188430f84db0b3e14d42c3867703ee00b42e385c32282285cae880b2a2832a34892ccf11afa081c63b510f8ef6056426d859f0bce14d4887818f224a4f4c2c351258ef644cc39e815922fe1104abf8d292281443e3bd91250fa60564310861f09b6167c29a93d30b0e110488781350a9e00b48ff924aa21f056429a859f0ef644cc39e93d30b0e110426d917f0b3e47cc8879141958600ac5475127822238a2892c5e702b21dec30884db0b3e1554ac3813521f64f4c3e1c6210c3e179c29a8587088200b48ff848d224a09ac3e19191075d449624687d90ba61e5c0598253075d34a6310861f111634a2887c6210c3e167c0b780992c3a0cbc4f7510787262ad287cc59f0a6a05646808a090ef6188430f92370b0e17540c78441015e473a7b2c61b04ee3d941199483106d3d9630d82772a6605c414982329b973d948e191751b9543ce3dc883725a20aa25fec2051cad2eae6d08e6d040e3af226dc5e702b24cf2096ccf1198e361c69a81170c7e0b9c26d812c880f167c2a984072c3e056429a81f1031e50c48c8802d044e02cc24985c3175507c61ee8159176600b45fe81f122ee110492a858106e20d12641cc83280141466a78cf09d9708fc765504da09a38dc1248ed2a09b09141218e44a06f14d42f280d32931079618381e492af45944ab501d8486) (ReplayFast.packedGroup 6 0x2ab21b3c3932b3e0ad420188d511ba231448e85fb0b52169c1b34325aa7e100a112c28f15c20aac5658a5d044a266c4cc959f03422a442618acf29d62b5c4f783ed159a315c56e42ab94ba0ed4112899b1332567cadb8347136e2b745668ad10ede0aac56f917f15ae17644d042abab3e17744d0428f8de20ed2112cfe115b105c65b883a11609058e5b386bd168d048ea9b81231f8608fc7bf4123846e091481d406b8ef205642a8812d22fe179c29a859f13da1de40ac81630ed205c41f083ed024601aca79861f0aa501ae0b883ed240e14d42cf89ed02c6179caef812d0556048c05781710ff24a74192958708b21de40ac876900d6044a091c2ab02e21fe41f583e10ef2058c658859f2bbe04b43c884db0a6a27b42fa932f2856048c0be929d09260c942f1862e83d3063c5a384fb16a5063e28285111685048e0ac8135065e048a0b8c7790bea058ca4381590ed232c4aef812d0f22136c2f3853529aa05c44f99191281a16d20b8c4db0ef217d40b194870f22577c09681590ed205c49688cb129aa22bc147929d0a6a167c4f685e72b0e11640358d15092905c63c894d5025a45fc2f385f50e0607a421041638556167caef812d09ba1e4426d917f0bce14d44f685f502b21a1c0b1843f121608940c787f90dfa139c27485d508420efc0908170877f17d429a87910bce17548bf813529e64a74057910d286a561c30a83bf21f510868bf87790bea05642cf85351b910efe8bf85e7099e10843e6900b0ab2110c24186030a2e2c8454d8ad1077e401a301caa315b22f948034483951641dc568867b15b9110e8b090df07f2145c33d83fb212d0fe6590839315f9063e15581632bbe14d42cf89ed09b604b421f87910bce17d40c78135005a32ac94e84910baa02bc19295872b4e179caef812d0556058c0ac85350b3e27b426d843f044a063c09a802d253a17d43c884910baa02bc192958719560fe430a90fb0a46481a1fcc4db0a6a167c4f68163087e577c09682ab02b208940c78135005a4a742fa87910bce12442ea80af064a1f841fc9587195618bc21086590a6204445c384db0a6a167c4f68163087e242c1d783910bce577c09682ab0ef2063c09a802d253a17d43c884910baa02bc1929587100a0ee4343880709ba100c46e8483123a2cf45a592d516d10c963ab87530f8a549c317418f8f22519c0b1859f09b6179c0c7928f0a460aba112c3ed128d058e0ac95db02c505c6886855482c714d42cf89ed025a110c3bc85f512da006c0ac83250556577c2f3879102e24b44a3381632b0e08940c4932f26de12c425484958226481a112c79128ce179c29a89f3281a318c21087e106e24dba0b8c22502e20aa2112c5350b3e27b40968443003617d43bc83250556577c3c885e703124cbca1585b5044a1254b0c85350b3e27b40968443003617d43c88779064a06242f385b5100a1d4c2f1c32f0e7108962fa87910b3e14d42f395df22720fe43e4822521e50aae3c885e70ef244ccaef85350b3e27b409682cd149a0aac2f1869d0fb21cec30183910ffe0ee416384dd0c562a9c6148a8e8c5744840d08bd28c3f01ac8f945e38e0610dc2f146038bce1f7c9f192ba8bc7167c526862f27c61d4c1d795f1140913765b3877902b213742a8c60307da489a26ed5df09ba0fb406d44dd81b627bc7b7448391b214d42cf89ed0ef2056433e84dd137e154459c9593146e120c89145518ed2105c22c8b53168e13ec84b83371b95137646e891d11b2167c3bc81590b26069c543934309ba1da420b8b2314622d0c152850518122baa26ec9af145e55cc54d848387da4c921ccc5e70eae2a14210865a844b08941cc812d054e320426d9325080f0fb441b4399825a08941538c8102e245fc2f38c4709b6167c29a9207054a572c9df825f080e1b2431782770732042c06580d5021e04d4a7984830d4e32ac3d08dcb15822a248838ab0880f167c2f3812d2b960a9c26d87750ea61ce42aa87e1065e05bc805883724661cd2153c5e728b508968bf85e7188e04b40ac859f044a1f7c13b82a7106d0fc64df81a7130d0a9e31581b30c32179c3bc940d0c06572c88e82af0216043c4cb8dcb17621e644e24225805200940b8917f0bce136c0ac859f0a6a089430182a70bea27b41f583ed26da1b4c31380250c321254274843720160fc2153c8371346009c1c989aa844b265c2cf85e7025a572c8bf8c470ef20cec112816f106e2a3401383fb1ed508963bc85e7036e45fc62385550f8a268c54694fa82e30eac4f98797025a179c0b881b504ae0894a9987e10eae18bcaef883682e30eac3cb81590b3e0ac42e3861f2602056429a859f0f2e0eac15885c70c3e161c0b881830ba2179c09695cb13e645fc62384db0d924644a9987e104ee201c39d87570c5e1abc36f806f087e0a9ca43896d1582101c26e810f055e312c55b8abb1586178c56344dd956e2b0c33d91fb1c3a409c7f48f0110163eb2203c7a101aa137490b42a789b61e5c1d582b102e246440ac85350b3e171c30f8587087e01bc4f9812d0d92179c3f0875722fe311c13b9533030e572cb0f84070aa2372c24182a68c3f0cec19a838480df01bc89b45518b3e14d4ae9896c89bb1354153c7a101aa0a9a203c9f3025a05c436487970756179c3f0875722fe311c13b9533021e0a9e1578c4b106d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51a475c8eb0449129e11a84a693c708d44f14317846a0c5a7e8c2352aed3df611a95a09ef708d4a354007846a001a425c23510953dbe11a93c29ed708d4ac8495b846a256a7b2c23522c93a1e94882249d074a041124e6b846a43da72dc23526c1385e11a92be95232a441124e0daa8608926fbc2352641372611a91ec8d5b08d43564d8b846a4bca6bfc235284535ae11a94369ac308d48d64d53846a50ba52eca5d0449295e52b82249a9f08d48dc4d29846a3fca682c23527d9325e64b82249a0708d49c14cf9846a37da674c23526a5337611a935a999308d46644cb9846a4d32658c2351971320611a8e1698fb08d48da4c77846a442a494c9290449318e11a910498a308d48984c4ba1de0892364c6c904491b2e365822484e309c4112427384e60892133c2670449074e0e9822484d709ac112426384c608921d5c3ab04490996132822484d309a4112426d84da089206bc0d70449097612e822484b30964112425184a2089212bc2570449095612a822484a7094c1124c2f846a437a10fc21f0449033e067822483b308d40ec41d7846a075a115c23504550a9615282248db708d436d40e1846a0382118c235046108be11a822e8da31b4411246cf8d9e089236bc2350dad0ede11a83b6875f08d41d7421d843a0892065c0cb0449034606882248447088c1124c0fa4e20892369c6d30449035606a822498130e545954c05808a013470381671e812fc61cb802697cf0fac90d42a997e22dcc55288392b6e0aa44e28b6717ce2c145b78c05163239dc51c95b7136e2cec3b7917f16be17645de8f3109fe142c5aa85ef169130165f3834716092f9e5f38bf587da534a5f3c2df100e2c64adb84c315e62f9c595866f056a0c945604bf18fca20da5f2d2052a962caa1e8d5b5172e2cac33783d097c7222c0164bd3821647c25e6cfd51bfe4194833856720d12ece18883130aad00860108956975b38346f8823d1b412e96253944c9347442c9a6935d13452e8e06989f28177452405d4ba183b642325cad23f039d2e0e354862e8033006481b4b7b8032320247ec01911f92d0e00c961c963f0064a964ae180322fc256fc0191895235e00c88d692e300644b849b7803226da56ec019163d26f600c89bc82ff00640bf469b80321a6a56dc019238d183e00c860e8a3f006428f4ad980324b4256bc01924a92b5600c962095a70064a6543c580320f12568c019289d2b3e00c961a959b00649d94acb803254d218dc01906352aee00c91fe955b006492649ef803227ba3f1c0190fc51ace00c86b2952b0064a3d48bf803222fa548c0191b152a1e00c8d7e950b006467c489580322252541c0192a091ec600c87b094c30064a304a5d803250ca52bc019248d057600c815c8d4b00643524a25803249b2503c0192321281600c933293e7006499246f380321bca4f6c0192425275e00c91c093ab00648eb49cf8032467a4e3c01921f9251e00c89469387006487046c980321b22317c0190c5d00b600c802c810f578c96c823b010d1f663ec90151d0e090c7bf47b38f663edc11b902e8f67091411f8f768ecf1ecc3b349b5a0ee092475747b38f6609141248e629363042c60749a3971e3fca4d0c7f90e01267600c816f185d266e0a0814500aa57624ccc5830ae648924cad35b04ed262e87186ed184d261e0d28a5a92db40fc79785412049242e7e382391d8d23fe75e8fbd047240d2462c2652215202e7bd82431d051f663ec82372c7d1f667cd823d1cd91f0e3e18f9b1cda09247e147c38f86435484647c3848a090c76147b39f5e090c75847a1889a0a323bac66107351da60758d0300fd1ce67be8fc1048239aa39bccdd19be1752396c51d18551bc60238c508d0f17742c987b287a305e41e8465d934626fc32e86870de21cb239ac3cb2c011cb61d081b5036e27144d5899d0342264caaa89d50a7e1bb44d346f1937e1a1c4d5950b034256d44c9465d8cba2742353c15906891976913865d036a06dc34389c513aa26ac0c1879728c60e3c1c883df07c6269c29f899c8d0f268c4e5865d13aa19b61e085e28cbb489c30f834a842308441ca90148c5708146e0461f8ef206cc0db83ed02c20d12301d27f0449178e40983932c5516d64eb93591e4516a600c869d0cda484c317872d0fb913ee308933889ef13dc4158829180913de5828b030b2613dc27d8ab10cfa1544585876d0f0a257c42695e5195e2b8c9158afa8aa30554aed834a89f7069453044f7952a55cc0a7882b180913a60a78aa515362a845d18a9c89cf16f498f44dd887e45c224ac79723d9124e43194350e6e1f82241d373210d110e0ed906a8817090c7bb440996362cb49028b768033497c27b8019081226547e88943136a270c2ed840a88430f2c927440b939e164c00c840b0812069c4c58943240613cc4e3901713621b7c47f43bf8b224d021dac4471c250e6e0c6959884ef09dc541822486cf164c5f142ab8eda46f2147c9191246245c3948915109a2892112c28f14ba33a411282ab159a0f0c1dd95c2855708943768d1507350a3e1478ae1044a0f1c1e683c1159a2a443768ace851f4fe411283b923c256dc1cd422595b2089456d85050a22145c56a8ad321e22b42112c1a5044a2b7c1478ae105562b2c52e81a11522130c5678add0b260d9c566957100d61b7c56b8adb140e) (ReplayFast.packedGroup 6 0x15e4aaa81df85723f82073c0dd01ce30640ef82710ff258a406e87910bd206c4607828f092a441c0cb8657036215cc45f81d326761d9224ac5f70e0e50ac00d8013030217542bc8946851f03746b18307107d09c606e81df0f2217a40d88eed0fbe2f642d492731fe507965b583971651077e06e883903bd039e06e85230912250c98a858302be077c3f987f9033216fc07341dfa7422dac5f88b2882bf1224291931501ba17a43c888ab01cf06045b940dd83ca0f3441b81df1732037436f9295184a448c2ee80e70a4e2cd48a28915109a057c372922b07662fc4598415f96b616cc68a8b1281cf07941e6883701ba1b7c94a9123184a077c5cc815f224e039a0afc3cd01ba1b7c94a9123092e11140af87b5034a1e320afc1b1172e27e47118cd12ada0c440a440dd81ba07941e6883703be2e6415283b70d760e8c8478ba102b7194c87b40e7854a0edc1d1907e81bb07941e6883703be2e640ad8b6d0bba037424492031682256456340dd879a2be407a84970e0a2d6c28290c10a4e043c0888b411d8a3c44719895901ce00c40d280dd1835056e0f283cd106e077c5cc80f50362125c14781910b06057c0ad894315761c147628271211e0e8c1cb800310ba44441288267207a5254866427187220edc1d9827104b2000c1a990cd207a1cd4a90885c851f15643c58b9902f2060c1d992790fda25f4463828f15e22ca49b4839701aa1254847428f8f162e640c192790fda260c48e83b30ba20f342ee9145034a18b414786b314cd18b60138397148226dc5904559973217942ac8b5d079a2bc4316897f124620245b445598bca175c2dd83cd0ab20a3e1869561051e06948a2939714ce1414300d20314d50a3e48a828f25e915662df8b9683cb077c5b581e50b7e1e220f2c1e5054a20dc0ef83b703ca009c9158b0483cb20dc0ef8b9916f20f340d88af70dce156406a80cd01a60edc45f86010d1e1c1438085230912250c98a920323361a6c70b856f03c91a3e8478c5b160918062fb865321ee1b5c6c4908f2272060c5824559906e077c5cc8b79079a2bdc3738b6b036212547628559076e423c124823d219a2a0481e455996f22bdc1e5826729622b145ac850512ba2dd224ac7050e02461c4a194b1087a43dc56641df906e077c24a82631eb50c7631e868e83bf20dc2f489a3106e077c3df86530d6217a40328c69079a35fc013839516620c743ee860116422f4c2ec8b270ab20c3a5e9ca03165918062938bd30a0d0c7639d831d0eb62cb4593876d0bb218045908e23061d1efe03285e903621f7c3ed8bcf0f7e064406680d3117d35fe0ef85e9106e35fc0328c69092a3fce6178026892b019424a4d7f906e35fc13188370bd2268a6bfcf5b1afe009a7adc6d301aa42848a38b8e98d31e5c0c19463060e1f7224ac6d301aa42843df87da83cb079443b43e398d2282c8cd41df83be12541f18683a4560eba1f1c49503be17a441b868307c61e5c3ca90f9174a004c3df910f0fb51efe2e785e90f7e1d6c26895af10ed0f8e41b85e903be125434187df17b21f7418383e3094e262e009850687c7060c1f193028d0740dc0098ba50f2e060c1f187dd13160e2224ac1df0bd220dc36980d504b21f6c8508bcf0b9e2e3c5cb96032b5e21dc3ad834c83bf17a441b80f5092e077c36980d50bde096474187db079a1c14850942b0f262e3c3ca95af09c208cc43b80230a7a1d6c54682db184a3b1484790611eb6000c08b803905c61a0a0efc5e9106e1ab424a81df030631844558705079a2a346128d8883bf3fcc03281dea2832494ab047b58dca1ed259acb410dca2cd2898d12716a6140459c51278a2e141459a512396da1b945a9510f8ca6141a885c8bf0321289630d848b1449139e2f48c770a0e09bc273935ea20f03340c093cca20b1ed45b650fd834a299a5f2c1a515e12dce2fb9309036200b455d8b7297a7173c2de804f16e7015c26541e5836227540f29244960b0e8c1ca8b2e85a718dc22682d293eb3a3c72a82eb1d8d26f6a4f8a9c8bc70e441cf90a087a30a8c7ea8256879b0fcc5958b73079a0f4403288370bc62fc45b845e396e62d9c1e683d107e62cac5b78837034a29c4657897f1246164c40c81a1154a178c39d92b48bc701944548b9687e72d9c0d08aa5034a552c53843cd87820f1c1e68b2b16321bb455243d196ce06945388b67160a2dbc5b981a1154a0f4437685e316550f4673b8b6703422a945b78b0516e6206451c89c516320f445f2897f124627d45af89ef137a0fca11ac23517a5008611a8020974b08d45d250fb846a453287cc2352825268e11a89a2932b08d44ca4495846a125287bc235232543ce11a935c854f08d4ace4225854e08925bdcb7b0449255e11a8956963f2c7c1124add95ba08923fec2350ff9242611a8908927f08d449f50e7846a439a776ceed044924ae11a892aa1df08d4b1c45df846a177a870c23529bd156611a8558937308d44dc50df846a528a566cacd0449435611a960aa16357c411250a1a62208923f7c2350fdd40de11a9408a02f08d4a805015846a4e2a805c2352a193ff611a94729fe708d49f94d07846a341a0dec2350379038e11a80e29fe308d4966424d849a08920efc23503bd3f8611a90b08bdf17bc11243ad846a0eb23d7c2350f5d3f5611a955e98cb08d46324147846a)) (q (ReplayFast.packedGroup 6 0x19435f8445073a0ab478d85cb0b72287403287e104e604341ce84450d7e0ab43d68b4d06f6128423a8d65158a2dc433e8b74855b35a464c803d1a421284156825101c91afe2e585b90fc21afc086839d1e52092464c46bf8a6a2d145b186bf0746351a794c10d073a092478dcc790a82323a789cc7919320bac6424ee5998236041758d2c997b35a465e82eb1a55287629a853b0be22874771c5cd0af246747714a1d8b9a15d42bc856b29d211e40888ee503222872772c0490b9a332412885c91dca06c429d808d016600b2772c5750ad6223c1328cc908fd09ce1398ee50a4e56b2772c5c90b723b9413384d09dcb06c429a853b163e3b946aa831129ed09ce2e485750b7215ac26484cb08f611e468282729dcb17342bc8ee383221c22770c34d1d9758dc1d74ea5846e31ea71dcea51ee6090c71d4ea5a00e08f471d4e7b9cf608e411e8f169cf73ca41218f129cd3144428e8a309c77401c73d82371cbd38ce6778cf10ba90dce14a8372901758cc405823d046e39a2713c2fd2869385e78b81671b8930d609e8c349bbb131c89c90d526c61eec8d144c78f96131c36d4dc99dca3b843898ede9b871c049b24dc19f423a9412190689617389c702823f1bd928ce5858a3318b314245a94b0b946628da4dcd31d1371057e2bc85750a76057a514c56f0ae601c2488ca29122122267718889048a2c2a377c6ef18b208fc1228f7498b340a411b8fae9777370411f8dce96173b2c7714b079d6208f48144affa0da2bfa581c7bb21a92c0632980530a0d23964728e7f049240ba472c23f047a3ada205d0e5081608f44724aff9c7638dc11b8e3c91cb08dc732422b8d5a0df411547b38f662392115c6ad1b92435c115440b881639fa487d04d121d2bf60eb81d9002a2eea514ca29047e08dc7d04a299ee6091480d49ff903227fa375c6a326c5056e1ff815b069515162c485d9124a0b4448b8679120e15122adc94912a623dc48e95eb0b4a45120adce5907da0f7c1f486eb15fa2c0c6e18b0b15f61e3c57183cd0dce156c0ad8b010e0a14144e0415b87da0f7c1f486eb15fa2c0c5858ae315f610dc5148aff1286056a514c5db0a220f4c583455b8ab62c04292815a8ab7156c57f852702b51bae1f68b0b07be2bec3c783e915c60ee40b08b031b8628a458086eb13fa26044c188fb123a31ac2d2939a94532c2c5148915109a31641e64a29911619740d383bf14522bfc29184890322334498a92110059370e40388190ff62c2a512c59123ed20363098a248e6b203439a436790220d9a409c3bb28f90aae40982aa85631e5c15844578a36115a407c80f2b350b4e01b82d28a07025428143998d9a0e62502c65d1409010e02194aa970706d45c144dd811213726d2c1b70e6218ba568c5f315a1362614f8f88875b14ec1d64c25984a0f3205ec80f01792b663c88ad8959701945654af98b7a53820a1c143063d22b61018ddc8f57451c8798cb909991ea61a7835107ba16aa3d3c7a70f521eac71a47a98f521eb471842f5a1da0bd465543c98792369457c43c987920f2c555460986a20b141a742bf894e097215ec6d30999002e88888ad057a0afc0058609043135fe34c80a72975313e503838c989b313462785d49a6b060c1d74b838cca2e0a638c39f072a2bea5e9cbd3037931a61a98bf18f4a0eca5e9c5e7202d2e7602f8c7097331bb48f0834c870f111c01e8637070d2e0612f817306a10e1e24e838696e705ac0b983b096b7273c3464b3590fe4e92566c28f0fa61f342da4a81a79e434a4a3cf7f1e5e0bcc81f41f180ca285487181f105b122ae91e8731060628540cc483f86622e72404d0f5154d1fee0bd82c6817702ec43f47bf9a6a33c41748d8e868b1de41a245b58b6a3e2c3df90628f6b1ed47d98f8305d63c6a3dac7b520aa0b9c7a647f39f6a3d3c17390568fdb3ed486182f31e9d1efe1798f388f6b0ba41798f328f1b125454f4789939e531a372c49517011ace03292350e111a6e94d834c8d1f26f435e8495154918b65b7880700560aa213dc27b0acd16a66d88dc28ab315647bb82471cfd156611d82411cc913de40380c90f222f9a24ac1a116d22d9c0cf9573146d0d2609a802c859301941a542b98cfe1c9a147c06516060a3c0328b06851f01940d384f71451056e0d38a2881cf056c073962883ab22fc0afc0710059056e06e815f03a6056c3fc80dd2a8a06c406a825104ce057c0e981d502222b24883910a83ab06c40af81d304a2441c45f80e717c2099c668819112e216fc2e889df10ee2b3c1a7415f81ba0944131956b049a06543fc8eed1482009a0adc1b113e5039e15280dd07de31dc14780dd2b6e039c36f81b10d62194c0ad966d14162b5428385e902be201c99f811309ea450448d894f0e46157a0afc1b114c2396a073c0dd01ce0fbcadb81b1054a31dc0af81d515aa22bc14790ef0f8a5844164834e851f06542df85d113bd075606e83ef036207544f9415f81ba039cadb8d150691039e06e80e700ca057c1db83b304b2060c1f391890dda4374871858305b2250c60c4271a87e05da0afc0dd01ce057c26183af04c5057e06e80e700ca05ec9d185e901ce019406e87f90f9a057c06a827109a2174465d87fa84e303743fc81b100ae27ca0afc0dd0ff2057c60c85e900ca05ec2fb83af0306438c37690dd05b2) (q (ReplayFast.packedGroup 6 0x339411c8682970b479c9e344078592101c1f08836880f2a14164840702b22e1440383af04d21a4441b83eb055e02542d0828f02ee049408984f5092a2a8c5508cf7154d2e16542864b0c92167caec8838950b01941a8479b96fa1e6c0a78b6e8f372df40a78b3d0cfe2b0a3b4c33115f918ae2ea8e3305e633122f8c62b0be10c063cd8a85048e0c020f6d03903da0c5c79641ed85be3d9481182eb200633246f78e6b15fa40bc19083310c6a3f344718661040a45240f646e59d0a08ec760468384ee0a3c73381c503763a04ad680f5022239146c980a700ba58a413c86830dca12540d2876896e70a145574a859cc63ac411d8e7c921b24341db83af0f2e037c41b91e4921b0ebc9038d350986019448647c1a87a05da3a5d0351c5a43247fb8cf31f79077e0578b8480330c5400c91c506960ebc1528d0f240d04d63ab8753025a18ba08cc2f916d101be24a828f15462a8455392e3152d006618a8019264604d4ada811903be0eac658873b024a01bc026934b20961d2c8d4849515462aac5508cff154d1d2e3e483ab051e0db406c8291248630045468c7f170d01be3e487d3075656d4147806f010e0a4424a8a8f180231fa037d5490695006618a834b062a19740ef87c90eae2a143a98535026a56d40b98119075632c43e987c1051e04b431782290e9646dc5469207092a2a3c8928c7f17a601bc24580188e975524043413583be0eac18a834d0e961c2208cc1df0f820c5432e816f261e051408c811d0eae1d4c09a834d04521ccc317438f803a14ec08c945083bf47140b583b31a960edc1529206826b046c09a94dd071d06de449886d2795050e1b6836f06ea077a014d0a10da62e3a00bc1b7002e00a40a14a7ba02608e474e49a59c76401a05dc0bb134924e65b98a7a915b22b449c490b921640fa64cca9f0a122a92649c58d10f5324611882a5046509be0d3826e991f0124b074c8b972e481a643c39f02b532161978331054528163978c79140931fe0dd86a698f304b43b24bbb8f2e37da3d1c7b90f4524d649a8bbb048a08dc6f74c6d8ba63f52626cebd1cda080c73a4c1d9f6a090c75a4bc3a476481a482c1b504521e221fac3f5120929ee2209170943b4c0c14994629437286c7e582011bd9286e10382031bad22b64568fe50402384a456c207115926ee10382031bc124e67cf8f63040a371a137ca3d04de28fa482ca7b26e120666e08811902209241228e5e902324147c644e7809e139a3a5cd352c051afe3b685d910224b72353cfbd1eda08146ea462b93ea0904867905f05d63d622f8d0051e5e0bac81f45b3a3e60d422d1ce8d1ca515661a586a706a10d761bd835d0ab209043158f5e8333066451f43fda63a481a1cecfc5207a08e4762437b9ed23edc1028dce86bb399472b82051b250c067ba82411cc50b8679e8fd91de241f47c883fd20f50aae08780de84f709ec1558cb505da333a155c2e305c232b213dcd2519a60b9c65b4273872e28b2137c1a1143e2884139826f145616cc4bf892302aa043413d8a35027a167c51d8593243a1cec60e8db884f728ac1e3922884e70d1c137c26f02b5066651b8199034a286a0ccca37051e066451e826f8d0e28ea0ccca370332068451081551a960664b1383aa8333066451641c99ae20aaa0ccc28f0cda28ea0a3c4951441043640c8a368213051c137826521e60bec02785070c26066450585cb0b721d2c3f08109160a351a084c14704ca013c283861304de43cc17d819921f203944f1874b111e14d405b8877047e04346a68d25196e350c65281171a762244020816512723172020c40500820424a7f88e2833317342e5838d07120a4c3a441478a6a02dc43b85cd0b9214e42bc85b9028e0ab426881c9051e098c18c84250bbe39ac139835d04f60904072830106da32f40cc84a1137909ee14785cd0b96172429c853b0aea15dc2bc85b90ad6323c7898c4d1922168c1b582d906620394645827b18fd0d7629a80b710ee14e429d8d671dca31b41ce8d7705b20cc42268cfd040a2f0a139c5df051e14e429d82db13763b94789824101c907260a385350a7609cc2f881c884e714e429a92e6839317242dc8535016e21dc0a382ad09a217342e585390a7609cc35f887505b209440e442ad9972099a0a3c06506220bec189827304ce0ab40a380e4855b194c1338507002617342e5911b094e0a4c1c441478ca6141c01785cd0a6a02dc43b85cb035a083c1c682ad1a7604346438d25196e051c2028b37157a029408b807500fa04aa156c535047a323c63c8c99190a15041ae42738b72173429a80b710ee172c2e484d10fc21afc12880e5071a09cc1bd8d65055a3534698835916450dee29a8d471a5a0e741aec359164d09ce29a80b710ee2d8ca5c8b2f021a0d6469540b7816e31dc02b8535251619640d885cd0b9214ec2dc8d1f118a09cc12895af08d20abc1bd829906ba4f340fa437b8b9a4f340af42738a6a4a2c2e485b91a3e099426740b7943a0c4450e8313016e09cc2ba856b111e099423f810b01bd02de771966d016d0ab629a8d650f5a04345a240b7943a09cc03286bf0b9616e43f084450a6a0ab45a28b631aca324c6a38d671b020dec1cb803d0c82104c08888e304a228d488882af01ca02dc13c82129acb35942508d690f5a34ea6b2cc870f5a3262156c273143a) (ReplayFast.packedGroup 6 0x5ae03290f3075e56b407187bd0f9e1f240a080650216043c0b581c506d64c7438482f7065246745c3895b08fa12541a58aa315360cc46e585170c590bde0e280652562168c9a5895b0a96328466c818d05ed05ae1d795ad0d66552c0b581732562043c08580e30f7a0504032849506960bdc15395d32c521f8c88e855885ef15ec6718c5509022a6c2278cde854f01941998b8082d756b4087810b075e038c3e48141051e01940b587b50d66552c24a913b1536113c48041ed829e2a6a071c3af051e06ec359954b170d02163e687bd0f9e1f2414781ed01c606ec1d7808506de30e417482a702850ba69158b86810b0ebc14780e3037602140f687cd0f920bdc174935106d616c48f08b86854f36041748d2c81c756b40328ee1075e0194adf87cd03da038c3e4828f075e0dac0a4816f0821038e0b280f50f9a07b41538f79010a0ebc1a981411f6e399c3e487cf051e019480c91e10962052478f855500720c046e780e3107e2e1c14c862d1d7e3b4c33f8d7f00ba2f54040430181ea399c7bc80a50222023c04a83011da62e1caac818d1f522a8c54d84290cfe13fca588b54896305bc1d791e103da1f34208c14100ca10445c38ce519ce0dec0b9825e88231f340f68141170e0dec199c2990f7a01943f142a7875e07b43e681411f6e02147338ce519ce1ef43e787c9051e0dbc0a1836d029209e41fe80f524561c240b2816f1b9e0a447b4837b00be329403141c784fa1e82071c0f51ed23edc1bd87751da502160f687cd0f7a1f3c3e480e3010a0a3c7e08f1f19ca339c0a481c5075e256c1b5822d1f52150424a931d154102163e487cd03da0a3c0718149038a1ef43e78141010a0bcc6608f51198643641d7895b06d63d2411a890d1b76043c226847d032a1bc2042c7c90f9a07b40718085051e05241d78709037b0dac98e40858f921f3414780e31b0636040f68149038a1ef43e7808512b606f2042c7cf0f7a1f343e48d8103da0a3c0718149038a360c2ea8085096242ba0e2c371075d06f63e487cd215e0a3c0718d83028243146c081ed02921ef43e780df075e1fbc1b5804523c238bc087844d08fa1bc2042c1650f921f3414787bd1b021f3c6c190d9028243140e281c70376125c25e90bd088e1044476885b010a08d47174149829206f482e82e71ead06f617982e91e6905267e08f1f05d63e1a071c1ed02821f243e787bd0f9a18d4958828f1872038c07a81bd092e43641d7804d00ca197438b838f097a13240a28165029226740dd833305d2416415390528667431419990ae89931f243e78bf8871f01940c194d92b0e412a0a4cfa91f6e03d41d780650cba2b6c24b828f187213242e88bf9028a05240b28173133a373c23e877f06f6456c1c74bf9ab0e16c676585b08e2f0ebc3e792b10f7a0a3c3e681ed0f92050431a8c3901c60134032865d037a43644ad84b90306281ca6c904b011227e438b8dcf1f6e3ebc22786f08e2f0a3c0dd8b868de3125454d4635875e4ac4032934b0b461c5c1b8836b0a9647844ad8d5b240e15ec6bc8f6b021632a46b7848118de06342278a9a8b4701949a595870e2d0cce3bf8e2e854f1dfc6fc41ed80ca3d943e687cf0f920504147831703b20a9c30a83af066607b486290ab1ea20bac2a0905903e24ffa199c06501ea56fc90341ed875e019440381ed15fa1bb4199806503ae0c5c38488b90f36481a0f6c06521e6332418b8f650f9a1f2414785a3196e32f4b1482790f421e943e487cd062e01941478f65197a18d414881ec8c6b3c9c7fc8bf91fa507b6ad683170f9a0a3c3e480651eca32f46648cb703ae00bc3d281ed0c6a019418b87cd0f7a3c9c14c87e28c6b113407a84050c6a41740b381171e1a0174a7f8853010118d62268bf90c6a23b40b3885b0de23ba265ed0af1e920bac8294cb79c5e36ec1758df898ff31fc38c87131f7d31fe7d7870b1f6124067dd8f1d05d63e123f1c8370efb519c1a5471187261c42372c3210dc91ce639d94968dcb0b7c1a545a9834a2c5a0c3c18721b217540588086880f12544158aa2869319242bb86670efa24043f1413b82760d2217bc7390dca08e41239038828305040328837107205ec20383ab05ee459c63f440780ca20dc1d782f729060d2a17bc40722850b462bb8142828301942038141106e05ec1a582af2286519a0b5c5a91b6237ec1798db4828301941a88839277e20dc65e8407100e0bdc0b5817300ca05ec32e86790d12450c348834b0cd64bac3d8806b2ae214ec0a082d085ef019441b817b107232f465b8407100e197433c85550d121a441a586691c461ec417b85c905a2450c9504ccf892a2e1265eccb71bea20da65bc7c910712e165c28aa6996b273c40246f180ba020226ecaa30a222a720a0ca7d086e149432e86f1028213740164cb18a5e571c29842d1892a2a8c549878d154a0b445504cad806600dc7274ca5a5a6224a63fc80529aa56c2605c56f03a922460b38890970b0a3c5558aa318162a82347ca73034a2da2341c837107201ac24a8bf51541101e032834b0c922a1432588390f9e561c032883702f6101c323864d02b2535434885a10d061a3c1a289e723e51a3e0328615227607c4903468380ca20dc0bd94d52ba61f3c30a936b02de4c8c5c2855903e2389c9a583ab06de0dc4903962923d24dbc089868f01ca)))) (q (q (ReplayFast.packedGroup 6 0x2140cc93a1028d05d60ba83af04d105d650f954b240d05260238085051e37546df82f31c69011e0238269008e04a608595ac808f04a40238085051e01940a48049222a283ca0f91470c2a3b1c4fa835102ea09640f88557076a061a12cc0470252021472a80650292451c7568a0f1d8e150414789f5222a185450a81752476155c9ff4149808e04a43e680851caa0a3c73682f31d8e1cc450a8303193632740328a8524760d2c1988b8722a63132094c0652afd011e0238129240d011e09480650292011c5ee4149829204a4455842500ca02141a59545033203e40428ec9051d0526042814904d60b441da842502520a3c032957f069616d412c920685a310940948085051e0194abf834b06a216d41978300853f0064042890a829356b4094c08501ea04a414f82d1029209ac08882a5217e3c3c1b690cd09b2319c02d806127ce3fea1b6c14904d604a421282d10cca465c0428fc300ca0a3c86782f32afe3d620a4c2d1053e109405a801900ca197404290510472021c0888cef0c8e2594b14814906da0a8c34e892b0cca249c87886fe86db191cab295ff17d20d2623b913685a30a7c05280f5084a02d400c8085069208e404388ff02223b547da896505a2021476a811101ea01944f38f6d0cc209f403081491f460634075886b227e1b921a4c29f02521094042826b02223f0c86390bf0c723c3c18e90cd13ce3fec101956716690c7683a88cc85a30e741428d2709b22514436849500110a7e09484250032021481d89650032021414780652afe251a094c425016a006404286b1010e0444094829f1efe3b9c816863f13ba127c4ed88652296546c81e89e71f9e080c81a864b08de455a14fc1290096109400c80b50d62021404382a502220a7c24b849f271e3ed485d8d751e0e0b447f793eb27de18443bd86750856457419e8c9485a3080c1c1429f8d2e02942128019016a1ac40428087053e2174432911122964f6c1a982d117e22e7a168ced5119a21047e289e71ed90a7e2128019016a1ac4042808701ea000a094c425003202d43588111010a021c07a90a9053e00f40948e61018602947734129803202d43588085010e03d443091131a421114094902d088e1a4481a412990ca452c0948c6906390a7e0428425003202d43588087204a3eac77f86970076398442e9111119a210485989e71fcd0966197952a84a7065c14f934e80330064129422780762a020c3c065092a2e4a0a0c085051e363c71982f3198d006600c83af1096050200cc3af02820ebc1bb837506da0dbc032865d010a0a3c0c3822705220a548758319076e1f54546801928860ff41a8855922e656d44eb83490aee2e1a0c3c3af06ee0dd403286ad030e3f4432b8013045e188c3b087650faa428c4ab41878d5a0ebc1bb837506da0dbc032865d076e1f548518259030e02ac3a482350c26186c311931323022b4c99385f70afe038488089df0a9e49f212cc37706da02142fa82d10ffd061e1d783b70faa1ab41bb837506de019412c932f262608bc9918a8d030d09661d7836d0bee0f2441a4187810a0a3ca2187c9030d08a691587088283050412c80650bbe01940a0825919920dbc1b684d306a24a6c2ac4143810a0194166869b24dd05060a080852a5e0b220a0c253010a0a3c1b787bf0b6a0ddc1ba8065076e08a40a285350bce050c0a0870884530edc16489eb010a0b341b7828f0b6a04941bb836d00ca19740ac817323c21f3c11487330c5e293466747cf810a0db414782c923c22e1c0dd8fa3059a0f223e6c085051e3a3c73682e71ca91f26042828f1a6633bc1738cc48e971d2c75e47bd810a469c13b47b5854a2aba3bfd62904cd1c6e84e83fb20fd1c5e2b892a28dcb236c0f746b3851e091401a8ef125123f62341d2fb03a118d635186d68bf3090c35345e1872a2cb22e0cef9160e092411f8e7c8b634a5c58c414980ca0d441a5832f029216c4b1483dd075d16c6546806506a20214147826904c616c42da4149865e0f841d7826b04d2098c0a485b182de044a0a4c085051e1ed42da85f916ce052438d87b4870719841c145a984022e722bbc085051e1a9c6ec857705ce080c7aa45779bb20b9c79282071b650c061809206825300f40529495094204a21dac5bf293903ce0798e112126113484b40f381e6383c227909481e711241da40f1859600b2004c0f1001203ca2a8d57b18c5152e3fc8704860b0c1430344c98bb217845b544b181564972208c2330e0e4bf21aec49515450d361008ff4866737a41208d98865301948794085810a20e2180d1e107650a9e59483bd15e1021641b8a85010a01942a84085810a1c22071c4ff0f19021604283ab092a2a64551828f07222a9c31681a71442038c1528683170e2a4c3a383bd185105ae2d48a6282d30c3c594414180ca580c1a640e3851e12543728a96810b0ebc0b580e3010a1f240a0828f00ca0a9c2b585790aee15d42e085cd021231ec6708191193e090438480e506de0db46758cd717fe05a40c6805518a611fc66d844d15350a9e15387bd00ca0c0414a87e286030a9c3de87cf277e050a153d5ad0f92019440382a7092a58a491582e90e122a8c15488370aaa476489d94c715422a6c36f85d912b10a9e0328ee102d6038c3e6814100ca0c5c641816f06960a9c376835d170d0bde40385270f35) (q (ReplayFast.packedGroup 6 0x364149908920d213649d7818d112621b400441cf8032042c7038035038607147ee82791dea0174087907901ea029c0e79069053644bc84441cf814e00d402e839b031a17f4075886b221244fc42b81cf03ce01fc16f832122f9071600c82a504f23bd40858e0700ba043c83c80f503660a4463e8299201e41a484480a7031a136440e80eb209e21ac642885704ea01fc2788c0513e62dfa0e1c019054a043c83c810b1c0e3bd46a38d490402081c7ee9081052231f414c866b201e422440e8353209e32141a1937d13d20d3a0dec0191f2a043c83c810b1c0e3bd4b14825501a2035480781bb155e2bcc10082071fba420457881b327ee14444f98b8c83770064142827d050242247ee82a120d106669c79070830f19246d2417596ce05260d081a5055229c20a3ca891581050e1a3815a8283006467782371aa1038e0858a28810f006435086a30d3e1cdc04384012271021e00c8d3e810b00647da907f046e40b2037c019024633e43e1404d98ee11f200cc04d151a0062032ce2b069a3eea026c2c9010a01943fd8019080e0d92023c5150a262d9a00cc04d04c601941a88019024a01bc026826b028e011c042828f1c46021c152869105921bb41d9927901c622ac7a383370aee2b0c563866d156900660a3806f05922a1468a81650bee013413580f5008e00640428065028240ec0728df11e5e2e041318fcf0b523dfa0a0c14700de2a14164804d01ea011c042826904c605046df8e231caa3c8c34880a50ebe3d520a0c14700de1bb41d9804d04d6058407187d504c609a42fb80f5008e02140328173028238c46c28ec31f8602943af90c725d6572c600414182e6051c026806f02c209a468a808500ca1fec02381970322044c19d85cd066e01340a383cd04c609a403785f701ea011c00c808508be161cadd874b0e1618cc7888bb11d8a3f14053822681c702141da8b96810f01bc04280650ff60b22037c709028e01341b2849500de021c1d58a9906ba164c1478391054a19b45528a93151e2aac1de8e2100d62a5a043c04d06ca0a3c24a835d0b26051c04283b315521a1c3a18aab059a2a5c90e896b11be0a9454983c32a7901be1b2828f092a0d74042870900de0ecc554868715560b34164406f892a0134147836506ba164c55083ab15321d1c1c8806f152e0eeca4b406f80ca1254026828f06ca0d742c98aa107562a640e48aab02f61d1c2ec808517ce519436f806f0f1a021c4de937b2161021e27c855d25b901be24a8aa1009a0d741b2828f0756164c54c81c9155602143bc8159028e17bc54e8aa509d214442d085251ae647e2026c06f009a0064042808705920134042801900de038c0328d6b0e1212541db8125075e0b345c38b85154e04b48d383cd0cfa23fa071c187075d021e18b808680df0ebc032814906d62e641db80e302820194042804d0032021c7b2822d028e1254037828f0e1226f45518aa1101244ec54d40e3875e05241b5804d00de0edc14787d70fa64c7407186a126c6194ca088143053d038e1d78149076e0dc43e987d70f2e019465c80e282930edc1d78797010a01940a487d71a522b320a4c04d0032021414785f10283021402680190632021a026c329009a0ebc00c8085051e05040dd81491e5e0b9c5c381bd200905060428141028e043c026806f076e0ebc3cb804700ca33bc6788fc31baa3b547918fb502ce556c7d580510fde179c94c913b150905260428141009a0a3c0dd823b1eb20bcc17390cf20be22ac5c3404d828201bc7fe83b7075e1e5c00c80650cba0214958804d17a6405c6408a070b6e170c6918d8721c208ec719414180de0214147806525ca05040e18cf103764f4a0a0c141075e0edc03292e5159a1f4c3eb9529051e06f40a1c49527fe1d1c5534141876e0ebc3cb806525ca1f5c3e98acd038a038c35095290e8a0a3c042814900de051c02390b5021e001c3f681bd08fa112437840e3810a0a3c0a081430ba901be1db83af0f2e021414780650bd205d403792e509661f4c0718acd038a05048d181438c563632071c17500de13141db87d300ca4b940a380cd01a617a41d78797010a0a3c95885a3071e1efc8d1406f828e05d406680d3076e17a41d78797008e019432e808523ca1cec09d8709150e01bc071849502ee46746b68aa30b3e168456d814327fe2a6c555878d154e13fc35f413b917e316a071c08502ea051c03283b7075e1e5c8f28ff1021e034c2f480470cba0a3c543954b092a2a8c03787c90fe605dc56d85a101c62a6a037c3af028e05d403283b70f2e02148f28ff12a9603342f480470cba0494958817300de0e643a9813b0a9e277c2e185d112722b5a037c3af010a01bc1668cce82eb021400c8175010e051c0238199096e044a0ccc199024a0edc042801902ea021c3e983af059258a416687a90dda3d14667419982ea0edc0428019010e1f4c14f86c70d9a41442f483af0f2e011c032865d051e2b341b8836b0c562b8424484ab095e12341e687ed00b244c41648351030a2a0a0bac3b70bd2021403289a2828f0214147839102ea066412c826b028e481c1d98a2d147655145158a370776164ca4b873b0e8e536c51a425982ea09620ccc175033109660a383ae82eb011c0ba808504b203e40818dae84b3011c0428da101fa39220f8c1a71651061e37682c8828f) (ReplayFast.packedGroup 6 0x1bcc49f8226833300640889079008200240de803904ee3bd414889e727de4224544867509b213c45e540418032002484081bd007209dc7ca8ef5040e080c7038fdd02220a444f393ef27d641e454490890cea0cdc19e84d909e241a40cb818d1751002600c81bd007209dc00480410c22184c32481991fba07ec0fe801b19220cdc19891c921d220e45d04199803206647038009008218c40de8e9900723e5410081ab110258a49d241ab80323bd40de8e9900723e5401d81991c0e080402e80f510aa294c0414199803206ac0cc90888357006477a800927d23f74030811120f2010432589b120e218c40de8e9900723e5401d80f509f613540d5828720d226845d041ab893a028c5f780ef10d6444c5d78bec8333006400480410c9641c40de8e99022241e424e93e91fba26c477a86df051213645f594590d21002600c81bd1d3200e47ca803b04ee3bd405180f504f20a54149908920d203b4703811120f2063426c8009028f21a442f80c1092e12740cc40ed80323bd40de803904ee0a447ee8061052641a414a908904f23e5474c80a301ea030e10081b72791010600c8ef522be3f7403081bd1d32028c07a80411c0e044483c91432112198c14484d901de21ac89f869103de025427e404180323bd48af8fdd00c200e47ca81bd1d32028c07a82012286422414493af112621644368c1b033603aa01cc019038a00e40e58040807300640618f41210250fc00c81c5037606ac77a81471c0e017401c81bd1d32028c07a86590e0241c422694e510a6219c0768ba1031a1fe483441c5803206ac0de8e99028e381c0188ef500ba030c7a080530072028c07a8279054a03bc2838c7710d6193483888572102113404141ab8032030c7a084d5035606ec4f182a4837700640208019211200e477a84d316e6403a0d5c01901863d040d584fb287d06ae00c81471c0e030c7a08053037a3a6477a80f5054a0a5414c8c770a0e403c7ee90710c9a071c8404147803200e477a81bd1d32028c07a811120f2051c7ee8173211206ec0d584d5038a403c0e782a50536341483487752101073e00c814700810716ae682950c2232320ddc0191dea051c7ee827904fa403cb1482508357006477a81471fba018401c81bd1d32028c07a80ef10d621a489f912d03d6181433090810c9a3414ae68217201d05ce0308289225d051e00c811120f206f474c8ef501ea134c0e589e7201e42048448a89063a136463b838720e1030e00c80390186072c0b9811113ce051a0b9c0190186134c807803902e6006477a81bb155d05ce00c8e070186134c0e59081201e3bd40e282a48187006401c8ef5037a3a6405180f51fba018406190790222381c0b38c1b10a6452443393af211205cc13c829b03ce51bc0754173803201060208fdc818700647ee81bd09ea044c00c8ef5037a3a6405180f500820a946828c77210255648384041803200e477a9629155e094449e403980323bd40de8e99014603d40208e07022241e40b9900f01860a940d58f41007202fc42e911110ce233484489e71fba018413e80ef15e6141457841ab803201045ed8e06818700640208e07022241e40de8e9901863bd20b9c0190082381c0889079037a3a6477a82510187341463b90812cd241c2020c0191dea06f474c80a300ba00c402090810c9a030c807825109a6118463b8e6b0a0e3f7484490710026014c0d58663080a3d0487d82fb2116411c32081170e5649044248693116a310c11840c380320104840864d037a3a640188ef500ba028c07a81cb1fba09f4a1f8f4102e614f40e7908b0a8241c48a3928b05f6125c823811718ee06b406141cf862630020b9c0190082420432681cb1fba50fc7a08173039e50941098351234a0d2c9e884db0ec9084e00c81cb1fba1934a1f8f41039e451c83882a51dea09f40de8e990062028c07a908b0c8202fc40b886120f2444ca88916f0826155cae441cf80323bd40de8e9900620b7c17d9047022e073c305884126ae227a0e7c117035a00c402e80a310762174339417380320104840864d287e3d040d681bd1d3200c477a805d014631dc73590fb20e20b7c17d908b080a411c08b883b10e2238ca89807d1421010600c81bd1d3200c477a80a3040a3f74269900f0376071415281cf208e01048a38ae320e2101431b844d02e6104c471911129fe0adc10941738032451c8388405054a3bd4269900f1a92351c12f81cf208e06b40de8e990062017405180f50a7a08ec7a08173098250fa11dc11712e5010600c8ef509a6403c0e282a5039e411c0dd81ad037a3a64018805d014603d418883131e82422c08b804120e208ec29e928b092e030e061886110ba003c88882c0847700648238f41022e0a9477a900f037606b40de8e99006201740518167133e04aa020c5410081073e17d883e838b006463b90fb13c641c48458f410a82010408b904703870bec3b441bd80323bd407a810b021e381c83c805d037a223c13290810386071410296291fba0bec1488c7d0532403c82793df2111071600c810b1c0e06f40e181c500660c447a041c58032043c83c810b1c0e06f44479081089e099477a805d01ea020c4299149118a58a423e8279178e018c54482991fb9070e8798264837b00640858e071f2a00d408790791dea03d40de8279038607147ee81cf201e))) (q (ReplayFast.packedGroup 6 0x261494a423b906e08dc12c823a846f006483b9027046e3eb2131d13102e908ee0ba94bf034a2ce433d8b6882bf06ecb14801902be05040dd840b01c6201c10b823b106e56dc3cd423b8246038c3dd86cd004e0d3c93388370e12187c3d8415f842e08ec09180e30f8a36ac013815f002e0d3c18d870882bf085c04a815e847758a40dd41418246469c07182170246009c00681bb0c4219a43338691028208ec1318477012a161c384826b82c20d3a131c1bb004e048c10b80e30c421a440a0815f8a4e044a0a0c52717ae1b3400680d3019a042c0a0815f1bb905063e280d328921eec07284c51b5604cc608831f106e18248df834f2ae20622072c00d02360392099c00d150604cc072c3ad063d038e10b81230376038c4e289cb01ca00640a087d9104e26fa0a0c4bf098a042c23e89bf104e021428b89ae81cb5124071c019042e048c3638027001a06ec2f482630f2e1f7454a826b0fb2039425f84b3098a0504069810b234602146308a07088209d45eb86dd01c60f3423d913084eb0064042848308fa44c45b7814f16f909ae546802703762b2cb144263842e048c3668027001a06ec00c8231185e17840ed87d901ca12fc26280d3019a042c042814f1812098c2418bd704d60e5454c426b917e33444b88c0b2895098e33c847d16fa3344893900b1575048e0dd85e90246098c1359627106e1bf490386250b024b1a135c019091209dc085810f13be34e449a8889251e1bbc1138a4f0f6644742278911274e063454d42638032048c13b8027037617a441b87910fc2098c903810b021e1c24377862d22621684421922715760c546aa4269915e06f2131c83704b258a412fcd15069d0966adb9628824700640dd85e927f62a340914227891250a2013c227004d050606993790aea2b6a013c15b004e06ea072c14101c9089e1138836847700640728d0d047a3a92113c2270695009e00c839f004d08c600c8026844f06ecb1483eb06a2534c00c87790f2206ec10b835128ce1be45f3893b0bea197411382770f7a270c29c94a10032102c17b8112844f00641f587790f22479c0dd821706a205641a284f70bea1974035934b2c5e44ec07186910f362aec1d687b2842f56b40ddc0190da609dc06b80d5143e481c1f881ba842745fc09a834a83e3035450f41eb8c22187463c41cf83e228b20e6cbb10f32372a0e2c29b0a9506f64e7880283770abc00c95f7172e20dc5e741b78eee479a0d5cead047a40920b9d035047a3af20b6c0191f36080c616414787ce147a080c233139e377a061c0191cde09047e44039957a2b0c55a84e31589002600c803921122e84004911d20d1002600482af0032030c01c908904f20a6414a8ef51fba403c0c68061014e051c075886b10d244fc8968841239a18141dd81ee8187006477a8019018603e474c40c3801256b400c80c31fba05b4703817320f2040477a4173803209947ca80392112036480780091dea06ac79091b120e205ccb3041ab803211d423490812cc641c20b6c01901fa3bd2061c0190072422400490828003233445191170146136407d80bf0002319a01cc019001205b4ad68ef50072094480788cd1146445c0618e99014603e40d58001017d06ae00c816d00123bd401c80c31d3203e4ad68251201e0a1446688a310da028c9ea80ea82db006401c814702da0944807416d803200e477a816d028e381c74c88cd0333228c88b867282db0024094d5ad04c9030e0948264815b19ec0ba4039803200e477a8f951a8e35240618e07028e095480788cd113e44fc0b69079033202b47ee419980324ebc0b9c203287242020b6c0190186381c01c814704aa403c77a88cd114a234c6939081008a00246a38d49055e05b45f493d708c60d220b6c0190dbe00246a38d49054606a4a8a86911cf245e20a3c0092b59030e00c80391dea3e5400495ad0032095480780a7050a233444f88a3221221b468e908101860734838918320f203b626c816c8187006412a900f119a227c8848d1d210200d41008fdd0cd6030c0e88643232e422a061c01904023f74335858f201e351c6a482df06960cfc19b8331209e207422f90788073006477a8f951d3209dc01c80ed1c0e0024157801900ba03dc051827905260a4483480c31fb903b6a1c801904ee3e54004908101da080c8688fdc81db006413b800921a200647ca90811d3200ec0048fdd275e223444095ad2491010622284e0807300640da8ef51d321b7c83c80fb09b200e4703804121022a241c390710096002417a8a548083006401c8e071dea3a6483c80fb09b200ec0518a491fba0184144814701dd00e600c8ef520f2136474c80fb01461b7c01c90810082006477a8e9920f203ec0049071099a310424e90ed14a1010600c90790c9603b4100804081db006477a81730083457c7ee40398c72197c3898207089e24c2004c0190082381c77a8009210206f474c80391f2a028c07a875f0032010470380ed2c51018e02e8287031a565c03140418032044483c8041037a00e413b8ef51d32028c07a81991fba05cc84481ab06e606dc5d041ab803206f401c827701ea3bd474c80a30082044483c81991fba05cc8448295001242047ca81ab0e0a06dc846871d158106de00c81bd007209dc14a80411dea1fe4b149069050e1ed20d5c61d0c2218e40da80a301ea) (q (ReplayFast.packedGroup 6 0x2d0459f82e9167220e4ad593a12a8a2ba459093ad161d1dc659c873d16821e444d78771226222a42f489430aea05fa3b8cb39034a299c8bf8347166e2c3c2ec876f177a3cc239ecb3d1672069c5178b3903421cf43f281db15362cec0aa888b106e552c5908771167e0e5c45d47718b261f941a98caf130624749a18b330bd2037400b87ed0c062e5a39ed0fd16711c46ab886df064b27ec01c42e996722a6c87e8b3905d20c945878b410d0e050a192c2e916821e2c59c85930bba02840a542e9967226bc40f82e9166e167c3888b0f034e130c5178b212b6e0e5c62b83bb15d2056c09e8b4300720acc1924711935e0fb44f781a7145d0ba617484c316410ba659c8593103e52b44bb891d01424e5a0bcc91516de2da44e5912126862d2c0d281a114e62a9c4fc95bd27522d8201ccb8715862b040bc8983123a26044a7897f12462afc2c981a514b6069c5118039155e238c563873d132e1b9c40a83d515722adc4db89f91562374455e417991c62b1c01c8aaf2bca2b0201cc039156634545c34039957e261c55f82e9156a238c563873d240a0684547897f124625f4463877107821e3c4cb81a714462e5c2df81790ba62b0c3888593243a056c39d8acf107e00e2471cabf130e2afc4718aaf034256dc54748e3970e2b0c5608abf11c6296c4758ab30ede069c51184c3156a4eb4562834b15822afc4cb917f11c22af44b18ab691d7238c5fa8a5a91c7069455f48e1ab6e26da46dc0f52b59234e46583a4918b128422685a8917f13a42508328917720e411843b7876e0bbc1768f5c876f3f1c1db82f11e4522d60ac815305b118a69858628915706845b44227844e44d494748a98a22145c599484582c630bc00440a1a262028459d4369957e21141f78b6d03b648ac1b48a1e908b534c50f42d582b60b540a8436982aa2ca43c78b67032e0fa458b8369108a07941c9897f02b6248c8bf8b5d19262da22a8c1b1036a005a00cc0190aa1225600c8936911b00645db471b80321c6a444c0191495220e00c8afe90230064408480b8032202a440c019185909ee00c827a90cb0064441485f803239ea2e0c0190b810fd600c83f485c30064170485580324b7a425c019174d212600c8e16907f00645fd483b803229ea014c019005120d600c8a1c904f00649fd440b8032102a40ec01916151e9e00c87a69033006448747d980321f6240bc0191031202600c8d5e8ddf006437747ff80322be23fdc019189d180e00c86028fe7006447047ed80322e923f0c01917991f7e00c8c3e8fbb00645d6436180320d823edc0191d0d1f5e00c8c0e8f8700643e147d5803226523e9c0191369124e00c84928ecf00643b34211803208423e7c019180d110e00c8442844b006411247cd8032328a158c01905611f2600c8b7a8f7f006461147bd803258c23dac01915b91ece00c88a88f6300644d247af803234323d4c01922311e6e00c892e8f1b0064496477b803244aa083c019020d1dd600c88ba8ed3006477647618032483a3afc0192c111d2e00c957a8e930064a9247378032518a399c0192a451c7600c87ae82a300640a843cf80320f3a389c01911d51bfe00c8c028df300646b146f380323df2378c01912a91b9600c901e8dbb006454846c780322252356c0191e291a7e00c8a888d3b0064a7d469b803243a2349c01924c919d600c944086bf00641af463f80324b82319c019192d18b600c90008c570064545462580324dc230fc01917b1182e00c93348c0b006496445fd80322ee22f8c0191cdd178600c8f608b6f006466a45b5803232222d4c0191d2d168e00c8d448b1f00646a1457f80323f6a2bbc0191f25156600c8e9c8aaf00643ee454b8032419a28fc0191d21144e00c8d3c89fb006474944f980323bba27bc01920c913a600c8e0089c3006480444db803241ba260c0191fad12fe00c8d3a896700643f044ab80321f6a24fc0190fbd120e00c8ef088ef0064839447580323822231c0191d35118600c908e88bf006477b444180324122212c0191fbd101e00c8f808803006478b43f18032334a1dbc0191f350ed600c8f96876700647b843af803239721d6c0191f1d0eae00c8f8c84ef006413b439d803237121cdc0191c990e6600c8f3a87230064744438f803241121c6c0191a150e2e00c9042871300646a04387803236da1c2c01920810e0e00c8df286ef006462e4375803234da1b9c01918bd0dc600c838a86df00641c4436d803237fa1b5c01920ed0d7600c8e04869b006484243498032382a1a2c0191f310d0e00c8fd88677006474a43298032365218ec0191f210c6600c8e02862f006479f430380323b5a180c0191bb50bde00c8ef285eb006476642e7803238f2168c01907190b2600c83848583006480842b780323b7214fc0191f910a3e00c900c8513006480942758032379a131c0191b4d096600c8e9e8477006483f42178032421a0ddc0191fc5057e00c90908283006483541238d760022072c0ab0469038e816823d1d69005e09186cd004e06ec10b80e30f8a1eec0a0815f097e131406980cd01ca08ec6d5847d012a022c00b802c847706ec01381230d9a038c3e287bb02be039410b84bf0282201c11d82590f3608da12cc2591576402c898927716dd0396006853b01ca377212cc9c5139626fc0a78517153508ee25f823b04c6) (ReplayFast.packedGroup 6 0x2d9c4e283cd070a2a9406489b70abd05c65b3855f092a2a941e680c9138a23840b8821081cf039c0564211855208c2073c3f316560e14552837503b627141e6838b16be039c58c876f09c62dc40ba821081cf1de41f695710636039c65d85d303020b1c20883d5802e20e21c5cb6713f2157a1c2c1a116cd0dd65b383cd0192036a1b2c10b04ed0cce44a85c111ca111c22783331c310cb61988be0864f1a4c86142f9a8e2463a162c75b095509163a48865058a09144dd42c590ca1d241bd824917fa364215dc535016e21da153c1db0fbd079690e80ac82ff02540f64179874600220b4d5ad04a104662dd85cf093d02b608c8b57015a2bd44e58b69034e06840ed81a514762a9c53981552a962e5cade8b2d0b7e17342e981ed019205fc5bb8b4b077e245442692c116dd052e035812d106e1f2208cc8ab015a046455384d522da1b7c5b480c9015a272c0d381a52ae228ec53989b706950466553817902962da40568af5139604642938b4b13fe2ddc0b48b2d077a06945398e23136e2fd4092809f22c24d543df8385039f1fe4220417996d22a9c26a80ad16de14140bc81db0e0a27020bccb690a0a052c0bc82f907ca02b44e58e23136e2fd404f916126aa0e2a0bcc32716d105a6aa583e482972da40568af503da032427f859116ee2a341e5814b18d616bc2d2887c829723dc47d891513024e6c2d389fc827f060c1ef82c506dd02b609f8b2d16d202b45ba8825072e052c58d83bb02d225e42044169827e2cb40a58b1b077622ac55380ad16ea0e5c1f788390885052e4558d15154d02b65b483e516d20cb405681db1a2a04fc5968b1b2b6e204c5bb40ad96d202b441b81a109862a9a056cb69065a272c0568ad50d9e30c441340ad815a076c5b4813f02961a3c0aa834722fe10245b0884d0b1205e417c414ba2c208c2056c1db16d202b441b8b7703422a9c0a585d90bb62d845a586d309561d6c0b4414b827e2cb45b781ed0a2e068455383c10f1e16440a58b1b07d200e4348867f213d02b6056832c82d304fc5968b7722c20f0422183e929ce4d543e7414da53e07b209fd22b06c90326056816906a607b40ed80c9107204fc1cb81e514822c245b8814d2a8a2c720a6c67b0a2e069ca6b8a3d0bae17640d28b63159e29d209fc8bb015b04fc0f68169019202b45ae81cf029a396458b414d96ce19ec2cb81db0ede0eec900896b11be2e6ca698a6f0346053451b928316a617bc6978b46839f03240f6813f16ce19ec0568b5d0b2e073c0ed83b907da0fbc3fc8b1715e248044af8967117a2264478894f24a62d4c1538b47252a28dc53f8038854f1dbc33d858b0aca477c01c413f815a03240e78791027e0fb41f787f9029207b40ed82bb1232248c15342bb8a2e069c1df8925146a2d1457792950ab62d42153c1ed0a2e19ec2cb81db24022c5457285d9124a156c48c8a031626483415386bd034e2c4494a8a2a854f07b458a85d90a2e19ec2cb803913ee213c39d85630fae1264228413f815a03240ed81ed027e145c0d282a7124a246448d8923129e1c4433d85972402534c53142a7834a534c536413f8292073a056c1ed03b6032405682bb027e0a9c1ba85170bce1e4420783d50e4e1b7c35895710b5a0d2a207c517129a1e1c2b9819686eb179c1dc83ed06ea145c20181a511b2298c2cf878686eb48644ec42a7827e02b40f680c90b2e076c0b4835306ea0a9c20783ed29022c5a207c16906a607b40ed80c9015a04fc1ba82a70d22152a1bac9bf07de56ac1b489ef16a6345453785ed08662c5c1dd8375181904fe15d80ad0192076c3c8816903da0e541c9815b22fe1d6c2d687d70d62103c5a3850d137e1e442d686b10eb6165c39391fd12a6158c3b788f308a22c5c20683ed045a04fc4f9440f9a26176c50142bb82ea073a056c0c9039e02b40f641cf83b61e440b48353058e0aec2b485b102b603241c98881039e1ef215dc7a505761e441638169177a103a108c9c50f22187c3f986d315aa0844579440f8b6207b42cb81db11020e543b48675215a12649008969123a103c5a38b4929de4512207c40f077e2d722d8c7910c0a51e20e7c2b50b6105a64c781cf019207b43718b2f165205a4adb8ae70ee22c94595855b905619ec2ad92528ee32fd4586876f0f2226ac5958b97109e16fc2e685db02fe2c8a39ec07b00711b8e3718b2903da16442ee81db0dc62cac06491450cf6246448d8923129e480444e8b0c8dc71e944c846e183060f9c91d8a1e8d6f1e941cb81e50a2e2caa064cb690192130eadb83e4819307b415d8af50d6e2da42c881a514e6130c59683bd0192145c5b740c996d21e940649215272d1ade5b48397165a0c9e26183e485772da40f681a5034e076c5ba8a73147656dc57a82bb16ae2dbc01c86e909fe57bc4ac89490b4a23dcaf542bb89862cb4adb8af5077a05543c889cd1392272c5b78b97032e145c2df85cd07da05fc58d8b4b0bb60efc48a89191242246c45e889711be253c5cd80390cfe100c0f195ef298a0c9c105820907261b8437186b7057601dc96781d084231ff410841ed83da2cea1fcc6b900110ba6358827683db07b451781a7167107b659e882903da1cf45a08b3905d22ba4adb90fc85d31cf45a095b905d21dc459c85930e7a2d0458783c3034a299c26183f91c4200e2174c18b0e7a))))) (q (q (q (ReplayFast.packedGroup 6 0x9b408a84c7021e033407785330e8a13144f0859d282a15ec3dd90de819b03340b48708819b09b46a7826d098e58a406688bb237e512441b87bb02f21f8a066c11501a603340878a0b098a09b441c834b0d221f143dd8551026505a61369629141648ac11083d51a9d049e33e80ac822b56b413640f386021304226857e81df11f444a81ec817f33445f1403385de0c2a00ecf011fd200741439096803b3abc7d68f0121763fa401d80a300c202fc42e886701d603bc0c684d5038a425a007c01d2b5a31dc007810f0216282c23e81ed112a00cc0798449215608fc810825b05260fec84a40f3803a31dcad6800f0216043c23e81ed112a282c85b823f204e096c14983fb01e500ce00e8c772b5a003c085810f08fa07b444a8a0b103a096c14983fb1c25003e00e8c772b5a16a4755800f1cfe00cc6ce95cd2cda26c40888cc90cae3adc3e98ebb09361eb475d8eab00b60c44728405b824a15045a6822d168900ce00e85a90066177c72d8e51058e3aea019c2fb00663adc00e8c771d563a2c18883131ca2224475d4033801e39fc00e8c771d56194c65c8b011ca218d49c687a5092e0c4c17d8ebb12a23a2a007c00f113e21ac00e95ad1c8616a410788e52cda367402e8cb9014e03d4b14827901d60634751829b1d720dd46bf400f803a31dc72185a9041e2394b368d9d00ba2c046568e511972029c0d68eab080a003c08b8324803b099413382511cfe3adc34b801d228e3aac7218033054a016c6ce804902220774757861109364fbc73982111081016e12882651cfe390c053801d228e3aac20281ad04ce3adc2d4805d006e016c745835927b6227c450800f1196045c728943d1d761eb417283a480b70994721805d006603d41288e7f014e00741338eb70d2e16a4159811507ce016c739940503ba09f44208ebb0c2a228c178886d17be03ac197818d1d45045600e815a80b7014c72880150b520bc475d8c270e624434197828b0de100ce12882651cfe390c05382671d6e00748a38eab0c7a101434b81ad0b5202dc0b48e73042a09f40308841113e44fc88980331b3a045401b801500a6003c728812705e20b8c2098ebb1d1601ec613832103cd00ce13281691ce6085400e85a9187a3aec178957f1ca100761328e4304ca09bc7398169054a0b7c1288e7f035a099c75b85a9014e0074745835927b6227c45088b111960e943d68ebb287a394408b81af05860c8430693eb03f2367402d8033001d0076132826f1ce605a415281d305be099c75b85a904a239fc6ab8ebb0f5a0074751835707b20f9200ec5a90d820d0430e867103f23ae400e88cd05ba22841a988d284df074c12882651cfe099c75b869704de0c6c139426f84ca094416a8e7e842b09940ad82511cfe099c75b85a9070a0aa20b4d5ad04ca16a40b48e7f04ce3adc1c58ea306ae0f9445088cb04de3a2c1f38215074a074c3d287ad15f61bc475d43e79d1616a416f83e71d760bc47288331287e18545ef43e785be355c19894d084df3adc73f85a91d460d5c159826f05922bec17282e31d7650f4728426f8b520d6416f83e51142232c13743e5a78a390a10ad5ad04ca16a40b48e7f04ce3adc6ab8ebb0f5a0e2c7518357074a2324888821521063ae21c5c297055d0e1618d837586b20c9617d8e8a822b0abcad68265228e3aac01b840503ba18540b48e7f035a099c75b86970b5202dc13c832506a60d5c1ac8ea31d160a5c16d8e431ce6045405386d8864b451c75580370b52501475d87ad03ba18c430a8e7f1c3e227c450911311960e9417882e51ca23a2c5ef8331064239cc02f891f00f6104c29e86068637228446585a905be09be13783a485ab16a41a983591d1649ac6ab8e511d760bec163c2f102b50aa634b82739082390a108c6970b520124452914b042230f40ee8ebb0c624632108c5a9042209be3d683131d75084616f88a1119622948a586970b521b141d2863b06b23aec1838e8a839311340f64179a4ce1e44a3388af14c21b34259413f84ce1332086c43703d902f656c94b2816f02dc51b826f146e06845108a1f016e02f40ad8837029228fc056876d146e164c0bc8797021a1bb4ada8a2b144e291c29f92cb0bc6260c44d8a30817b02b405b8179143e28dc0a48a3f0b2604fc51581a1144256d451380bd007104fe0bc8797146e04fc0e44179816e28fc51b8a2d078205e451885db042107260d08a2082f302b405b817902b628fc516878f0782043451b8593039232bc51a897f12464af439d8dab03da203c0a44179945a02dc51b8179146a162451f878f07820434056829d007219f40a44211815a0d9c734814882f345fc50f40b7a40e02dc3708a2c816f05240ed8a37019205e450f80ad016e01acab88a350dbe084451990f11cd108460a489251236253c19240b7943e05e40a48a37016e28ac0a481db146e02b41a5917f146a00e42ec9594816f03242d081550f220d4c2fa8a331cd2482421b85e904a6005c05b858723a61dcc3fb828b0f6505e61a98a3d04e626b20b8c6bb02f1052606d8a38817302e449940db879a27140b881db16ce036c5b782111656052401581a522aa2a9453887790192438c58c88e105a908465b380db070a2a948f0855e81b72d9c1e6821107ce036a108cb67079a08441f780da84232d9c154866f034a29c40d082108553) (q (ReplayFast.packedGroup 6 0x113446295ad0b5203d417b80a32c5209e414987e1031a03ac4f190fb10d60c5c610834c80c701840c480e9031e002406180ef0462072c07984fd09b606dc07a84f90146018c27b81d9852658a20e5c1cb09fa130426d81b7040a017c01881ed01ea1494146862909f20a1c23b81c509ed072e0f695ad01ea14940e58d2111da216c0ec82f70606081420a41d981461bda0e5c03705ce16a42f8805d040a159c314828708c6071428f41b7816e03dc27c418f818658a4149864d036208c40bad1a5106e46dc13440c38012062403080e90186017c0c78037036e1934ad680f52c5208c40ba85c117a21124476885b0102059441c88372286436c1a7417583b658a4ad6864d001206c40ba86bd0d22469441b80ad236e149c134802b07de2a720dbc0090312030c03081b7040a00e20c7c4fd048213820c4c4d32b5a0624004818f0022141c32681b7038700e409380da836f0a3c12085a8831f134cad681892c52063c30881ff1a2a195cac682970c4a002407481c30592036c45d86bd21b606dc5c78280836f2ed454e418f89a656b40c49629001206c403081d90a0e014c399816703860c4c63e80db05921af445d8761032a063c1fa81ff0f2206da0c7c1f3068e0aa45344189838606220c5c449262e03b20c4c0e90312072c077418989a658a414b82c90ca6141c00a8013002232e400681090372062c36d8d0726c609cc0ff81892271062ead6803901b613d435881e10a4e07b40ed867f0e4e253444b8208831334540c4406186520184444880904ea194c052818b06022c0428383870022563423a86992c5209e414b81c304ea0e0c1b0821b1142211c50c94b70691062ead6806104ea22244048329031e0e0c12d818b16020e1a0c5c3490e5603a427486410ca6101401e811705d6062c2a08497025e4d9443c84750d3244f212dc061101252dc444418f80c2202444482fb1971062e07484e9069203d4052803d275645ba030d5ad0226063c03086a304b61a42030c329031e098c051837306ee0d74ad6962908e603d413c829306020db40308661031a03ac435913f031607bc432832319720bec1c1422f84e6439a0c7c0e90652002445f8247073a134c18080e909d200f4b1495ad04f20a4c07a836d04c6018405180c1831a208c060418b84f24ec413140e981d256b2081c0ff020a0b9a074c0e9019b033411840e98206002406d86bd031603a4255880718ee09dc05688370f220a0425981630b76179c0c787490e1605f4674814f131e2a720c7ce1b0e9a25ec009876708b61f54275818e81d3040c00480db0d761af45a681bd18ee09dc11785270a4620640648b5915520634074881105262e22117c27700121d9c38c870f0e9205f432586650faa0a54646801314fa31d20c5c231107231dc06d8103001209dc0c587970f7233a43e1870d02f9062e32a80db0206002411887c7031605f4387870b0ece1d242338690831709dc1af87d5052a33a4354911d015e3f841b782ff230105f623182470769040e63b8651045e4d8cad6818b02060b0c06d817d083e07b494280ad0cf6102a0bed5ad01b619441179363020614d445d82730586062c63b82e322724d946a992af0b3a08c43e28db9023651640be899b03d218ac22c95a30303574c1a5417d8b3a14d48bf8709030205f430795d3069d08be45d818b020619442118507002d06f641882308317040c1618651036a1a8c50684b7082e07b40c580b72c4e0a241498295037a0f320c5c651141a12dc16e4103858619440818877085a109c00984b703161a8c117829100721a4443242898a360c6416a851b090508e603e8038831707b431580171012113c484868b0815041e14f82390be1040e1618651088a041c25b936508ce1b6c6838d5326c628343ae93e5251609cc4f686a10f5e20240098015005e0b8c2ea8289075e062c08180b683170ebc1d980a51012202c07a88830ef6212402e808110a644444338d7f01d60d4c0c5818885131b6c50688090816111431c820705120e6c16980f50462220c3e2805d10760bcc5ca42898816202436d844510be08e417282890f8a08c2172c239040e543c443885929ca0ada171c5b5071a08e42db41078586041c16ec2c302250b5607f80f706750b4e3ba80b6858f172c2e285d316050b0e32884c50a661d142ce86db1a0e354c13989ed04624efc86f42b388fe07b2154c9ed050317a425942738f9608c2137c5a30a2611341b9426b86ee12fc226858e84b7191c2939362845b17a45dd84b284571e442594221851e1134270421589fa0b4c2d4421186261eda0f3c22b0e39041e08380b683a70bdc22684f88383191c37541af82aa02fa0b4c169062d05e634080ac82d3136c2a0834c81b3098c181820105e9034e1f78836819b033490380cd016e069c1b482ae819b00e40668807016a036c069810b015a053c33e810f001e0bdc34f80ef10ca0364150829900a206cc14789f30a960cb414082c910962e2a069c0d30cf2036c01c80cd100e51248db80ad0e1220dc45d8791026612cc39d8ced0c92273c40183b9185104ce0a78aa30b26175c2f485e7153a137455093451232535c4918a9710a20d1c1ff41158b421c22069c69101a615cc2d088372bb60d3a069c0d302aa09aa069c0d30bee033497591970322316c3b089ac81a715e460a40cd8382) (ReplayFast.packedGroup 6 0x1f64088816883131f2c0a880b503b6179c2f4928b0c5a28343ec417d82a200dc12187cb01c602d40ed85e90b7e05f43ec8dd51f561a8c0038ed51f7a03dc22680b703da149498d8191148a040c89982951ef505f60a880370f9602d40ed85e9031205f4683882083134e340d5417d8ca6054401b823d0fa21f2c05a81db0bce17a42df8a0d0fba40d422681ed26361bcc580850712da58b40c8819c81c7054405a81db0bd205f43e5823b183a4e34071417d82a202d42f385e90f4a17043b3928b02fa3324ae68d0505be00e4ad6875901b658a414a869f0492429485b90bd0cfe19f418887511e9505f62f385e902a202d43b3928b006e20f412490a502fa11f40e490b682fb076c0a88037049242fc05a87670b8206d43269629052605d20a8c1512b5905a6b13852d052a4dfa0b1cea91b363abc23e81c882a3179c2f48151202a3ff468180db021e042c0b181692516223c23e81ed007219fc0074169806e0e7c37783fb0156337401680511f4a58a41498291000a3e7484d86b32131058e0a8810f03b61f2c38d8a0b010a0a4c130415183b617a40a8816302d205f412c8ec3185e552c9d0922b220a370c5f98ec482fb17a43e58845131e20da0b4d64d02a3036c2f3816902a251a20b4c0db0b7e2e5c0ed85e70bd2175c2dd830d0bf6245c47a81a51a2629b435e84a3094a07b4243860082a31c240ed89251236253c48b88f50bd2175c0d089bd0d7a128c252872703da121c33c922d153d00ae0ed802a80df01bc5b540c9a52602b2037c1a5034229d4554954b02fa2bdc5b8806f169a14442ed81a7016e068455481a514ea274459781890192555c4708169012a168458e815b148253d45ac82b50462054437481ce83132de41e980ac82fb2dc40378b4d0a22176c0d08aa9034a29d468a95b72b6a2de459795c106ce02b2037c1a11552069c05b81a514ea01bcadb95b5037a2c14152406f83422aa40d28a7502aa069c05b81db13a205f45ac8169252a552c291876b106203741298cd1044e01bc52b827682fb2bdc5b8817d03da156c056417d96e2141457b81a7016e068455481a514ea076c4e880951c4627e429381250a8a2d8a0b4c0c92b7a0554361416781ea481a0a7c5a103d904ae17d82d0820f0afc4c5825c8207076c06d80ad106e053c1188a9d15462aac54f85db0b260fec3b689f081db036c0ed814f09b903ae33d80ac81d30fec40b40d98b2616345ae40cd806e17e45d540c389b20a1457640c192822d4a051cc87006d01fe23e833303d901866d78eff089a3c2a02fc805106d00de0668061006e01fc06082f501ee02dc08980c1006e030c1d981ad00fe018417a80f7016e028c02e80e9075a101402f962904f2036420581c70c6e11342f081ed05320a5c293880b0f621b6c6b082310d32197c0c687c501d60d1443588692226374c8968a110e5635fc200840706a6389a06cc05f00fe018401b80c105ea03dc0db80b6818701fc030803701820bd407b80b707e216dc02f86b1041e092c453894b01da13d406d80c30462201c393867901b208bc36d40c380fe018401b80c105ea03dc05b805f01da036c358820f0496229c4a586a3052200e443280c3000d03b602f86a300fe018401b80c105ea028c1f885b701d20eb450980ef063a3194224849d04e6439c098827904620ed43e280ed068a21ac32092b28183030401c40d98d4603a425d852703da09bc13590e703ce20c2060c05f01821a8c03f806101d200dc5098201037e56b4b14827905220a5443280d90982109400380a3092e274c0c58342818301fc02f803700c200e410382010f522f5c083407f8eea018c01b83af01d213f402f806100fe111422685a92bfe17c4100803880ff02dc01b83af00be01840f685270072081c6a785a880c7044c05b405f80c203a401b8a130012017c031876708920304081807e8183002413b8819020a2f4488989030892126ca8f817d01070a54b14406381d200dc004805f04ee01845098063010603d440c805d2c52028c12384a104f20a4c06083aa810702dc07b881880c703a401b80611426018c22295ad01ea01fe40c805d2c520ebc13b800904f20a4414a85f102fa08041ed93c880c71a4407480370e920184004805f089a09dc11881cb052258a202fc4fd048e0eb201bc06301d201fc27e95ad006e03bc7358b01073652dc17d85591a9e22ec1c884970f4a254201bc4f50372018c358807f049e229c4a58061031217c402f80e909fa00dc07a82e7036e16a410a844d040a020c42981db22924ebc391407f80c601840c4807f0256353c07480610312018c03f812b0d2239ac00695ad0efe194c08481b1133223e41188175106e0fac1a7412b81d203bc0e9865303da56b407a852709f20bdc1818a0d26ca1e8415b827f08bd01fe030803100c603a407b80a3016e086c077807f03da4c6c2938231106e341c6b080f38ca606c44f1877f0a0e2b7c45c834e80ff02dc074818f00c201740318189044203cc0d6827d00fe136c20289e3296e32e418b816905f608e40958117071d01fe02e844d040a4ec4449885900fe059c58083988437018407b80b700c6044c0dbc9d31a9d063e03186530d6206e41078a0d0496229c4a5803901b6044c061c4f50a4e07b40ed82b880c7062403080e90012030c0c780ef0462072c079805f00c6))) (q (ReplayFast.packedGroup 6 0x1fbc0288d4f08f9020e03f8021000e020c06d8d07007202b48d3867d081502165c486e9153d020e06f852d0c55016e003807f03b61f6430b8084803356b406d803903da234433f81310815001e00380192c520a4c07192070bee4c740ca8c6d0af25812003c08300b658a401c80db00321a8c1498291036a01fc056867d0142001c34891a7087202ac05a84c51746045423d40b58156020c08940abac5201fc148803900b6020c06d80ad0cfa02843488019052602540d640a1814203946e5408383b658a414980190222043c02d80390d460a4404180210156283400385290ca203343dd883721b620143f4834e815758a414980190222043c02d86a30522020c0da86cd0a4e02ac3dd8cb5106d02ae0ed80390d22033202dd6290032020c0718653020e1e5c48294b7107d006602d962902120a4c04180190de60c4c2554019906e038c3c890db100a12cc62885710b0a160432b8019032e1fc42838905015e575a02dd62905260a440da807f01c6016c3b395ad022200e412281db0f8605d441b86490455016e07180ab1776127c25995ad015608d4b148293052206d403f810f0072372c324817480430084b144059806e016c0b1823d1bd50086010805880b704cc1b54021ab5a00e4010807f0216043c027805b0522062c3488dca80b7008402795ad021e00e406d80e700fe1bbc68380e111a207b433f813080b356b401c80db01ce016405a8d0701c22344ad680db0072016405a86b100fe076c07380e103da19fc3938953123a00843d2840b001e447c02480530ca600dc9b1936502e608f462487c5204237b47958e292066112c11c805b268a29ba070c525031902d603f85c10a4a07b433f811c80b3008400980e701c62eec02c938d21f612ca02cc0e70042004cad6829528b21a4406d803903da19fc5dd80e300b21d24a1d87e30aad0166ad6829528b20084073807f0d22036c01c829528b207b433f80130e922834253865100b20444050c0a106d5016602c81390451008607080e7004202d4ad641339d5e08f481340b583da01fc06d80390cfe02d468388d10262443c20541318c2e282c11b40b580fe047405a810f0dde1a44007411d80fe17040c4869111ca00da070c02101ce01fcad6852514fa063407085c08043039c2f9807f01c606d414a829311fa00842e485cf00321fbc08e84b3036e1d9c09980e30fde12cc0989206836f0c1c6c5413183da036c34880391aae19fc3a4411d852a047427881b5052623f409881338a4a481a098c0e7052a0a44149802118c64e340e0811d09e204c40998111007206ae1fd88ac82670a5408e84f1004217442e785c9196104c601b811107f904760738a0d0ca218c401081c128764e3407185f30b9e17243f782930032318c14a829100fe160421f84e5086e201436381ed079a0474725813106d619fc170413180fe03ac050cfad04863aba010c29305220a540da80e70be6038c05084f3055615d421f843703da00849c68a0d0c8e04c43c887bb079a02b4546867b1f7a407410b413182621752010c0e701420aac14a82930042205c099811107f600da099c0e726fd008614a84f3086e10f42b780e70142038c88f921f0042062401b81ed01c6076c29880db0072141c33f8657001e1a6c124884529de5312098ca0707a1039e07385232b59039e24480e30142005cad68c7707c5028614a84ee80ff039c0f6807f016e146c28c8b6680ff01fc07380e901b501fe07384f50262285c03f8cdd09ea028203fc13309ea04c400b8c7709ce26c403f413381ce1a42050d28f014104c609880e30d9a0b1c3cb80e703da036c28b8c2f046104c609880e709ea0284ae384890aea13b2098c5d10b8e173407384f501c604cc00b813109de0282099ca0b0ba213d463b880081cf58a409995ad01ce13d40718039015a19f40d58017037e0a541488539234a1e4c0db88b708fa1c5c5d887150f3213142578fd5019a498ca7641b78526042c04a81b6835731dc0d5966d136106ae27a87ab001a31dc08490f101ce00dc23e899911f208a40d541bfab5a00e4099855101ce13d40718017052a0a440df89c3142e0f5c116810b232e1e645d841bf8266005cad684f501c6186c21c81bf096232440e380950451071e27a847b0b4208a20dfc4f5026656b40738039015a19f400b81bf08720a4c14890f10aa2105c20d939d006e06ac643879714022ab48b89431069d06fe21c829305220a5417c8503021606de3a481ad93721c220d5cc2f0a0a0e54592419da6c6001cafd418f900620da0c6c43701c643b427693650dfa173c327883e83170a548764133826656b20bec1a7168d05a605b8047168e39a45a441518a121454396413381b607a427a8d3921da1744b14829b032a04ca071c5bb0bd2038cad680db03d203a4901813381da02b2074c1ed115214345a340e38bd216ec0a880b501c605f4099827702d2044401b81d901d104ce87d817d031656b4b1480db0c9a19e425581b103b602b441b817507de04cc384418bab5a036c071817d0956062401b85bf0b7a58a40c582fb18e2075c57e8013056233743f1418b8b7e17a42f3815102fa038c0c480370492175c945803913c658a40ed8835108a53140f6931b03221c2408a817683130444ad6417d81c6054405a85e90b761f2c0c4817d0316194c7b7418b83b6) (q (ReplayFast.packedGroup 6 0x2b40d0876f0e822a6497f8f3702aa049435b822881932ca418781e51652076c0d08a9902aa07245918229077e246449180c9007108a60a7817f02ed072659481a115320554117823b164e17640e181db0bd206dc06a82430e76072411a8149015a2b9c3b792dd045214149178b2483932e5c41b81c883cb2ca411d8b270b12076c09281a514ca08fc0d08a9904861cec167890712c20792121c1b70ec22e5a11fc23b164e2ca42ec8b2903b602b401c81491b5a565211dc321165208ec0d2961714c908a60b480b70ab62c9204fc5e702aa4cf48bf859f0a6a1554ac3809f047a1e4403f8df5037e01b41148022847b1d7c5cb423b965208bc52089ab034a06845328a9902aa167c09e8177011e08de04481ae845f08dc59481db029208bc0568593117608c441b8403292e237439d891d00fe4d0c5914239834a2ca211bc3a7165108d61f78196845f0ee459481a529a62992116c10d09e1052673b81488457038c09985528453037c01040f5821a13b204cc0f50131089e07a8d10833b03d40ce409781ea025a112c0f50a59088607a852a825303d415740b7825202da08ec11d016d024604880b68117022c05b417f82fe02da06ac0d5016d086e15280b682d3148c05b410f821e02da088c111016d042e08580b68197032c05b40d181a202da044c089016d023e04780b681db03b40b44101836a04020a3c183028d0856120955c841f281495341eb83d64aaa103c5e91119081639787a283ef189c4064029800e00a20f6c0070579079e00387da83b306dc65941d7800e312a0e9c0070dad073e0038e0c8397001c74141c9800e180a0e3c1b70fe5070e0038b048383001c36d41bf800e08920dbc0070da506b600386ce8133111404c419d888a14ba0c6c445084d062e222842c831311142144185890207b20bac47903d905ce20f81ec82df14840f6416388ce07b209bc46903d904ce20b81ec8263106c0f641298a4e07b208ec52503d9045623581ec812302440f6411388ba07b2084c45b03d9041e22c81ec820710740f640f3883207b2074c46f03d9039e23281ec81cb11b40f6408b811607b2046c08d03d9024e04981ec81c716740f640e1887607b206fc43903d9037666888d681b7154456840cd874600da05ac43d0df502aead1835081430874168409d8d4e230c1038de48137173c2e88a0906e102560038797010f08940a5408383b61c14418846080ff001c2f486d30455016e7538e151df9016602c8d9701f636a202cc0ff020a38fa027cefb1d4203dc7084023800e27b4011404da516015c32c93850422451a011c6c9096500862fa87770b0d00769df932e8033012c00c801d0cb24a2c9c2917f188d007600c804b003a19548ae800722fe19740a5834a803b0064025801d22fe10a43f580950ec2322a00ec019003a1fac0b78554803b197400c938f00961d84011801d0042025404680b7260e00b401c82770a7601342599385012a013c1a5816f0309013e309823305262f0a026c7610b7a17143c8879718760a54148818b079a1a7c0a8815b009a3eb417790b88043008400c4023803211a45fb8536803b006400e802197ee496a00ec01902de001c0258023003215548ae861502b61ab416d82d9065e1e5c36e401986a20064010804b000e0074215925b044a1e5c025842b0c26026c04e8c9106c900760068021009611b422e801d0b72179c9c288550c321d641a7801f063e4ddc0ae95d30b0d00760258019003a457442a875903ee12ca026cc7f04063fac3858fec803f0cd4a36401d803216b43c8883705890066010938f0096001c36787eb2afa4e14234845d06a20d3c8b5859d026e003429a800724ce44dc0568039003e022c06d867d009a29743648a5713aa325433b833901ea00640ed801c809b00e405680db0cfa188402695fd0e11013654680db04da0a9441b8713217643b40f4401f800e25bc04b801f14b900660b4801901b500860258659270a4a2c1089114803303a453e81e8800f01fc003801900b6008400b82ab0ddd008603f80070032013c0108083009a07b402c812900b5020e81390b7047e0daa010c05b009a0084087852e80b7013c02681ed0032001c03f85c1031200dc47295ad00b300e433f80da809f013400c800700fe19e402c811d111e005c155404dab5a0064003807f009e016c2e086ef0216013202dc04f0032043c0038111006e070c4724053824e00e2027c019000e008403f804f00b2043cb14847100a6097c384405384ee19342838053002a06c407190fb078a12cc3c8810280b3170444786ee809f01fc00b8527111e170200cc0070032005c36681092cda013c00680592b5a016c3bf8c770a0e2664ab6808311f21c22041d25901b9016e02c80192b5a149c00380170d9a323c2834059ab5a1a4406d81ed009e0b7c0038019002e59b401b849700722c0463b867f001e08f40ed90211bda3cac81a823911d21f14819404f800e006415680168033038c00c81091aa6341c32989ed009e59b4003802100fe016c02b808303da234429480588107006402d95ad01b6015c329810901c6354c68389ed009e59b401b8d61000e076c04185571a9e4c6c0798836810700e43e29197024e05ca02dd10f0031013e02792e5001a1fba00cc07f0106185c003868500b61eec68380e30032067404385cd0b8e) (ReplayFast.packedGroup 6 0x283c8ee411f8222036e06a826717210316120819927890306430885d221244442ff81d0817b01a404b40ab86da113427b405b83b608c402d83551dd63a3c07b8dfc814308bc609835706aa4012017c149001e00bc0378c87024500be30880d701aa1874007865d025200bc41888af02f61df2017c00f0c220774017814880eb19fc28d90ba805f00e4037815b255602b431f881b0e8619f4865815f1b1a19a433380ab076d003e00781290041003e0db800f004e076408c81ed228e005c14a8b910fc5009e00382588043001c10d865d001e052c0db823504921954245823b228e009c0108a4304260d42010d42b1b4a028200acf051e021c2c781400f801e001c12880750072097c39d84f5029200540568021100e1ee4a3a8967129e515c36f87e3025100860e3879304be003c0db80070042153c017401580ea097c00780150bd206dc00380b701aa01042688029043650ac050c74b106e0f841a5407582b6097c00780150bd2001c13d807502d2076c34e821b0f7220dc1a8834b277e01ac0f581df26263234a41823280eb097c00a84f50292056c01c873b03b61a7441b80ad069651d44b3894f28ae1b7c86d8128805f09545c7401d829e167c0c5400f8bd206dc00b800f0492031400381dd228e09947a1400f805e007400b801509ea17a40db8007092e514c8a384d10052093424488070e6e00dc0ce821b029200e433f815b0cae0774008873b0372290c0568a5303fa2f14007896700060d2c44c894f10c20c8410682090e4a44fc03a866303de0e4c372402f84be1d4c1458016803b005c2f4801d01c604cc115943d2bb1007600e802f00bf01fc41b402f8292076c05b801709ea001c3d284970e76017c01780570072300409480ad28ea19f413c8967001e253ca2b87270d2a08540c9902080bf501400b401d802e06dc0e392e9095500562f481b704be005400e81cb092608ac0eb825f003a1cc4010c1b70232001c3b2862d04aa3d0a00ec015003a053c3c180b6803b097c3dc801502de001c0108027014212b402f801d277e12f4a4888752ba61cc410e8379106e1d9427d88048143097c91e81b70bd2028426885c30b920084013825f002a05bc05b8007017a160441b80c129ce0724a1540c18ba2170c2e4821d06f24c6495240bd8e62161cae982d7043a04a2050c25f002a1cc4099824e8043005412f85e9036e028401084d10266143a010c0a1017a097c32b80150e6217a432e84a90916123431780df106e143c010933b0aa6057418440bd8bd206dc2e482bb09a1028612f87b9002a001c256805f003a143a02fc0d7019e19742e685c70242309c58f95d30359005612f85e9036e00542e88121221a0e0401380c528090056060825f0bd206dc003805f0b961e5c3ca8791040a124ca73910d023e056c00a820701aa076c0a4819d1a02036c0c38657015a19ec4408f5505da3ef200ac05f0f2e097c886801529ce1e5432e8655031604d41a8405f838e017c254801d04be1954962405f838e030412f873109ea17a432e805f0a6a1d5c2a988c1277e218c184932f012a2b5c24280bc80bf071c060825f0e6217a40db80070302051443183092696028418288b52ba6134401385c90b8612241bc931900bd06060ad8149038e097c3988007277e02b49898a430a1e19ec0c38027125207c40c0820e83e332fc2c782ed19c1030612f873109ea17a432e856b0ada07c43dc82610eca167c1318121214607dcae384850c5e02f6056873b03b619740a488370cf61e044af88f7018209bc94680bd29cd09be0a4843309be345c3748be484d722cc0a4426384be02b40f8873b03b613d48868c27029220dc33d94830f021b7c6f1426184be07c43dc85710ada15ac39880070c22184c32b80271252083c09083812219083e2f480072b8e20dc0ce821b18761c0c1bc880283e31cc42f481b7000e072c3e681f10c5a195c1038255004d07c60e381b7000e1d94107854903e2081a12fc1b704bb01fc41b84aa84b717f41a68f5305da3eea127c6550ec9075e28780268143075c05083dd0611024e049824e84b30954132801684a713b427784310dbe1154477871e80e333440aa888b13e600b414b808d01c201c2127c08d0059092e3768036816714ec2e485cd016600b2124c5bb0b9e12ca0e7c1cf006d01663088d08809f0164027424781be0612122c007019a01ba121c4b700d905d62b9858302e908fe57881e3162d08ee11a85cf038d08e614d89a0808b01140ac815d012e032a117c2c9006d07260038255052a089486d88370051070e0ba8019030906b60ae81c88343122407a40379652069401b414b800e03540f64037806e2ca2096c069013100de53281a7006d04960db84aa8193043408e84f0806f03245868347006e290445d40379652032458681a1153200dc5fa8b30806f032458680ad15f604b4593874702b208bc01b8b2903b6049435f8dd1164613d44b080d503da241c2a1412d81922c340568afb045e00dc59489ab0b3e068454c81c316621a1c03785e7025a311c0a588372b9606b431687570cb5070e0359556824b1db42ed944718e6049411440b3843e02ca01bc1c3006d08d600380d503b108be4d58b2901922c341d381590112023c05f41e58caa062a0e4c0e10b0d032659481a704722994064806f165208ec593822f03b6)))) (q (q (ReplayFast.packedGroup 6 0x52403280390022012c00286890cce01ec084811500a2087414980371006013c0c7805b2b821f9c6ba801e80db052410d8011003a00e40258dcb00cb146c28a851d02622d1a00cc1b7003101762fb816680ab19ac1234053872e0fe2026c051277202a4a534011802200e2012c3b9186647849828a9707862a4a008c04d0022058c09b801d00a600940ed809d02520164069805480b30a6c02bd4d30f0501560088163026e0074029802503b6027409481070546438c0da821f00aa089409881d480ab56ac41b4053804a00440d9812905320a5c0268107032a27cc2e8813109e60892026c167004900d60d389be804b0094019c0390063049c0a44025804a004409b8163003a00e410d81db013a052408e80b709ea00c439d9195015a20dc015947512ce253c39286df010a55c41a78155045100c600e801101ce04dc083816300720094087803100ca00cc12d80350c860132018cce1006101361008d9f186e367201acf671db639cc3218c368067004409b8039003a00940b180650066086c08788650292047405b810700aa4bbc9f286190c6213ec5d8803500de1eb41bd82ef009900d63b080ad0056021406e9377221500ce0128011026e058c00e8039021e21940ed809d029202dc08380e70a7a14d4029803100ae019432182ef02b6016409e82fd0e123764395805d0f4a1d3c8a88885006600d401d8d9c80bb376443282ef0c86076c04e806f10621eb437c804d006e51141ac8a1a80b300740088163026e00e401280e702e602dc0ed809d00ae040c6dc93851071015e8ca811f107100c610d88b703b602747688e651ece373402e80310ce6218442b808102ca1c2402095d324410106045816a804b00440208535023a041c073821b004a17dc2fa8ccb184a0f249db8d5c8083004405b804125de184410d81fd03f64dac1a393748083004405b821b008207e402c81fa80830cf419b8229032e1c22012d1372859008e78580f91d79004605780250022036c011822700da06248f786550c26086c11980770f2e06fa011c01101b6008c00e84b900fe02b40a4867b03b60102008c0ad029219ec0ed84f5081a004425b842300ae1cec8a78919011a24940d3816904362d442ad8aee811b00e433d859709ea27dc4b388f108ae11440b4843316a5015e05681490cf6076c12e806f107203c445d40118096004405681490cf602bc01184f5003a089c058821b0072294c02b825b00ee056c255831f106e1e442d6818d011a18441bc81fd0356219202bc0ad029219ec2cb81db081a1cec32a8057229e063448c812100de4e5ca4441218a92012c08fc75b0b6502c612b80af815a165c01281db09ea007420680af00a209dc35881490cf61c9c4a9894d11e6248ca468450815f036c13b810f09724ee2012c02303b6007400980db0292006c0658277016202bc01c867f004a01061188a531d7a3c2c7aa90c71f7a0bb46224025a77e20e441b807f0f224cbc0c4401b804a004c00d80410f0501fe41c883700fa01fa020c1af02cd008e0118a5300aa036c020825d00ed008e08f8023004a006c02a80db008200740c4806d23de14d4308822727ba032c2f9849104ee086c088822303be00e40fe80770f221c0493c84f3115a160c05f83f6823f015425a854d0311008e020805501b6008c34d806f1072052401c867f0082076c11880f194a6506a011c05501b600740118227097209dc0da80f102370a4c4f9816681e3007402a80db0046089c25c8277036a08cc38386130d56062c29a819d23a6046c9fe802c8047043c02a80db0082007413b821b036a08cc309861b0c464e04011807681b71944121408d831206340098ccc80fb19540f2806d0eb6003a02bc67b272a4682026ceb71f6e30dc784401da28e015c32c81b1003a4a2c026806d01c601f4132825100de02b406d817f011a06bc0d3897481b706c491c827102ae0844a2e802c8117078c11f81a514bd01f600e928b04220d3c2df870902c2064203bc14903b620e403e88ba80bf006c05f401d8626007401b805f0462049403b405f80be20e203bc39700dd0076128801d05f61ffa00ec08b09ae01dc00682bb23ea196402b801d036200b40ab8271012603c40c5408b8f0601dc00680570cb20aec04580b7096a12a40c585d50306036c38440f19e3250fc6de40db86264772045c0d500c601dc00680db023e022c06a8077001a015c32c82bb036205fc26b808903161ed401680f10bca02c41be408b801a01dc04580d501b6047c02b865903620484ae680f18ff64f34078412180ae06c400d81470e11036e02b82bb036212d425491f50241022e03b800d00ae0aec0d8808b0bca47d406d84a90243175409d8a0701121c2206dc11f00ae01dc06d411f81aa099c564408b80ee015c32c81b10316022c50380db81aa06c410d825107524f3409d407780ee047c05b80da823f04843cb879d1062052408f86590362271c03b80df02661e7c2e786a509d6488c0ed806f04ce0c9c28e8c5882431e5c3ce883103b605241898039015a19f410b826700f9047e03b87970f3a12dc0b1814903b606f4418831300fb00e403780ad0cfa506a03bc11f0cb2294c3cb879d151a00e40a4867f05f620c401c849705be38b482d807b00ee01f406a8ebd0006218443994fd287e3d5208fc65900ae062c2de811f0442) (q (ReplayFast.packedGroup 6 0x6e00c80110006006c2a881b7001e079c01487f52c0e00343aa81f7106e09a41f78166803700e40a481db000600bc418801b02de122405a867f2702008a00dc02f000606740b3922b19a21e0c01a801b02aa01c40a7809302ee06f409c8a40805f000c010802b87de015a010c1670005007e3a180ac8033236c0014017ab56059a001c0030292076c0b480b709ea00640038021036e17a406a8011171e127c26892a903ce122c39d8759015a20dc33d821b007227dc4b3894f04d627ec015808502020c4c00b40198006006408882450435006600f80030292076c0b480b700321c14612883101d6432200cc01f0072016c017806f07420e5c01b898f02b6000c27a80b702d2052401c867f003203540ed801100de007c384803b04ee1ac425d804d186a17742648b5c807704440ed8257107227945d58fbd188a0182017c06f003e000c0a48169016e13d424b80390cfe006406a803b02b600bc1cb80370f3a000c00880d504ce09443fa812a805f00442d484db0222099c128803d05ee0d74004828f042a0314017878c8077076c1d08839042d00be15387f90156152a00fc00314a602da00cc00703b601bc35d87271292254c47b891d27322bc45a983a308661ba426f85a51c49000e034804f0292007c02a8003003e011401781b700de052424b96290072014412b867f1f5a409c757836b00760a0c05283a1072e0302001c04f0292007c022802f092e13340349629007219fc03687a50042006416f835300aa3abc1b58003119e0e92036c02f003e013c0348045029200e433f962900a2125c0378055216e3abc1b58fad0d6a000c1d0803b0d0501a6529801e809f0114244804f099616fc276858303224a3c36f85d703b608d40378149003e01a401c404f83b6122411a806f0292007c022928f09da1b7c2c18039009e2b2491781910bae01a64ac8a78809f007c0a4804f007219fc244928f09da10c436f8073081a076c358872112a623cc22980ac80cf20e404e40658b5600da02ac5170a022d4a026cca715e22d4c60b8aa2803f0134022802f00720144027817f0122068402a89e72b021c1400f806700ca08ec0378709072e4e8401b4065ab0202440bf806480cf076c02e8065838a27cc384405d82da06ea02dc1db029202b441c867d042d015602781a102fe011402680510072052401780ad0cfa0154074805b0e1255c41a7405b83b6309441b90c880ab076c022802f03da554c037883900aa30947e28ec501063c448598645074230da02ad465069d014600e813e809f0114031401f89f630643328b832396007c266404d805e58a2022c04501a900be056802f03b6086c0a48007007201bc41c867d0746085a017c21b005e191c8db81d2805f086c0178045800e01bc08580cc805f001c03784cd1312033200fc01d04ed00660038235036e0074a158276800b086c0028166802b3ed47f782032175001610d801f000a0054008801903b605240cb80390f060fbc01a8071106e01d200cc06702aa025a00ac5f70c9603a49ce9381044214d40aa90fe800b005410d8011003a00640178005008a03f476c8ecf1e0a3c0c76f82010175011600f821b036a046a017c149043600440264019802a052410d8011003a09b412b80190a361454284851d045a2f246158017005e01140828e37040238e2022c1db107236ba017c1db01f603fc41c8da08033005412b826d008a086c008801d000a391c60f802f00a2080400c8ece808b005410d8011003a01141368257009e00146e58e47183e00bc028c37f014e0294720404f8292013628d85090a3a08b45a94045802a0524008801d039a00e2017ced901ee39c200cca5301d2244a00ac1490436004414b80150a3608b401794d3003100be00881490436005428d822d029214249a44019833e326200ac291052e06cc00f81490436004400c826d002a15f4034812d029e03a4089804d006e18cc1648a0706e2172c0178bc1008a10ba017c1a90761005600c826d05220a5c0a48011002a00dc026864b0cd64e040088149052e0a4400c826d002a00dc026802f0d11013634f94c906ae40a4813870b205500be0f98055029e0d3a00ac011000a00641368291052e06cc00f82c9009e00540798027019e4bdc0378789151a01340fa82cb005d013614b82910592006413680111b4a20e4193401580220064002804f045a0a4414b860b0c6609b40d9801f0436026c00a915d0a6a038c02a89c70d5e013200ac011003209b40a4821b0c96244c00a404f8e7a086a00cc291003e086c008801d04ee0064096804e8033004400e829104ee19440d9801f04360064365804f00d2039408980b300ba02f403481b300a207fc31781592909014603481b30762054c00d802c8033004400e829104ee0064027c04f0071006600f801d052209dc328915d01c614d40088297036600640348113283a07fc0378051006e0e5c1c4913680a319448ae85350c66182c5039426809f052402d821a803f052410d8011003a0144025801f052209dc0328005009e00e2032c51b026208b40a8405b800a013e5eb80ad0cfa3c0407b8eae803f012c02881490436004400e806d0cf2076c01c8065000a01e403d80ad026205cc06c817d003e09dc358872712a6253448e8923268621ec5378b5d162e21440a1401f80da192c00e81db0436) (ReplayFast.packedGroup 6 0x1e2c1e5829c8013001c015821b01f620e401c800103b601bc1cb83bd0012039c201814101ba235446c88bd1246033c07e834707da0032002c00b00ee000600080e904cd000605e801501d201bc00786df006600c400894210ca2001404186a3000215dc1b580a9003e00f2000c0310ca2020c35180e9001e1b7c0029421002200cc05e8015015200ec00082ef007900067bb8e6500023b4201ec1290dbe190c01e8e7f1c8613bc061403d986e4fc405280f0807703a400786df0062001409480a90ca2020c3518011006602f400a8fad204e3abc01d8643007d00c60158033017a0054074806f04ae02a401d8031072e02a40748257002a02f401980430056003c0ed803c8087190c3208fa6807b00f47d38eab007e408201ec0431cca3ddc052803d2c96012a021c04310fe444402588392069012e34c8d7f04320294721403189b615dc147804b0b51003e00a806f003e003c328809b015203a412b80bd002a01bc056873f005600e404690311f7200fc75c400f805603a401c821b017a076c037805b006201940078397008e05d401780ed0159003e074821b04ae02cc07793ef00ba1e6c00782c1079e117a032c0fb00f62bc202dc0e90072086c12b80bd002a02cc0ed806f0222016c03381fb066e0cc40568065011a0e5c425406797620274432809b047206aa018c01500de00c402dc01f02b500c605480e904ae005416f80310136429c7d8902b1d66012e320803e80630b7c07480390152095c05e86310062409c7578fad007f02949f8403b80de007c00a4019823a053200ac039017a002c0ed80ad10720234865400d81d6066c03f400b8e76002c33c806f015a01b43c08967129e2584394895f109a19245299143007200ac003821b001a00541cb809901f60ef405b400d815a01bc006808501ba108407d400d80de02b40368079009613d40064015801646dc3249143289220e402a400d845a3092005c01500de00e4056806d0016003400c87630696167c0ac88390f82027200cc06f015a01b41898066801b1cec03780ad00da00e4046878112be213400a801907720cdc927834b06260bfc006883301ba085c4f28071016607ea006c019066e0d2c17f800d054201bc056806d0072023441c82171af60e5c038886f0075006601f8839003100fe01f806f015a01b41a582ff10725694148808a807f01bc056806d00720234419909f00320d2c17f808b052202e41e44019807202b4046806f00da35f40058015068e0cc419f87630146022c2cf82510031002e01c8351069e0b7c18a831305fe002a00cc2171af6027419e80712a81002e190800a802b00ac00a834f06420d4417f831505be283c01c800b80de02b4036808d1072016c7aa8fbd20b600fc08b8019218e03a432780ab010614f4351812f206a21c41ac800a803301bc04280c4802b00e439d8a0f00de02b4036817f02f21e044b38899011e01cc088820b03c220e400c807d0029022e05086ff045d01c614882970141015e07a80f6808f01c403e8034808b4334577808b16c900ae0d3802a800f001c022806e805700d402380ad00562db402b8af10796027e05f803880af00ac3c1816716da02b401a8057195e19b44be897f02b61ca4491809f00de45fc06c81db1a2a2c5c05dc0bb007100ae094802b02cd014e02981488203094c0a4400380062d3a07fc003038503f60018b1081f7000c57540f9800626f2076c00301d903de0a4800303d103ce0a4800309b903c66e4814881d7000c54e40e980060702073c7350291039600194ee81c71bd40a440df92b2052206ec003177d036ea62814881af213c0a440d5800626ca069ce210291033eaf38148819b0d8c0a440c58006344a060d2f1029102fe4ae8148817b000ca7840bb90f6052205bcc29029102d63c381488167000ca0e40b19ab20522057d475029102ae00194028153000ca0a40a7a3fa052204fc5470291026e001939e813333ec0a44097a582052204ad1450291024e67a8148811b19f40a4408b8dce0522042c6b90291020e00186d48103000c5a2407f800629a203ec50d029101ee288814880f31c840a440758cf60522038c517029101b640d814880b31ba40a440518e4a0522025c727029101160018149038205c201ac003168d009e2c9807302fe0efc285803912321a0490691031e61006e416801b032200862e89314803720b405f4019800626cc68982371379005e52f89ff14ed003e3fc8832800701b4007806f000622ec0108397008a04a2007c0170006001c00785e9036e009c02884cf03da09dc12486550eaa00645c18005025100660a481b7002e17a401384cf049207b400180ad0032146c03e867b00961cf470e4019836e005c2f48027099e09242a8800f09162a5406f81ed0262046424685c9000620dc3bb81670f06053c3074017802e006c00c80d7000600d404c8129033a4ff402c8166806b006c00c806d01ae00d400140178036006401381db00da035c0018017006b04a401a807102cd005e01c81290292067403a8017105d01d652994c280db1e0c0014037931e00da034c095006d01861a9809e80af48ac01b405596b600da027c609006d01363a58036808b56d401b403b8d1a00da017cc5b006d00a6166803680470f7c01b401b8032004400d86d10fea000c3c18b9702cd006e00d81290005))) (q (ReplayFast.packedGroup 5 0x44056401383b600d448c920d003200e40bc803b0ac6035c056400983b600ac00b80f70026002455180ad000245fc55089251232248c1a38015152d0026000802b002e03dc0bf814f03b605541a38843045202b418a8039027208f404695b711ce009400489bf134e0064a6b4009801200b2012c17f01c245c2009c00102b60e4c1188837002601ac1a54017823a0012009c23103b602b441b8017002600649958919124600945508747015e00e2012c01303b60064995892111be2fd4adb80250805005e06c81db15462d745fa95b70e8e0094a4b8b168007005c001403b944a000a01ac3bf000500ce06680028063346400140298aba000a013d2870005008e0588002804343d4001401fa252000a00ed3450005006e24380028033176c001401380f6000a002c02b00090046001807d016900160018039000a018c039801103b600642ed8709034a263400d8049012205e406f85910dbe368c009401980060044002806300e6001c01c821b092a076c5378aa3137e006c024809100fa05e42cc80130b06058427884ed27d601042e8848f1fd23fbc8ac81948027000c03e85f3032e06442df85cd0ba2174c27781011b120ba2008c00500c61254047808903b6004455189bf035d004600185db004e02b2002c003000e00e408580d10026076c00885db000a037c00c86df13522e5a002c10d0192053c36f80048033000c24a89930bb6076c0bc80df077e1b7c48c84f1195648342189239144a2a82008c4950021004e24a801300232a8c00380d1019633444df80108027001c06880cb0e120694668898d002300b4010910a800b000c03d85db03b602b4002932b00de246c07f894f0cf20142007c18500220aca006c1791a35000e07c800301fa003403f803503b62e5c2e880130102003c48c8923015a00562c480ba802703e400180fd001a01fc0aa802f077600d406a800500de076c8bf815b072602b403085930e71000e07c800d00fe0354003800500de076c68a824b01f62fd40018097130624745cb85d10ba6021c007c03503b602040728925012a13d402b400d834a00d2005c4f5008e03dc99680f48013004c0aa805e800b1e94000c00102b6076c037800b10720e8400f815e800320e4003802b0436001400081db00de002c5298009010a014c006804f069e00a4007808b009a10d400c8c252199003e0118708801b02b4867874114a646dca248039068e053c0bf93f50f4e3fec1008fc30c9a00740638bb300aa0112004c0ad1072001c015821b000a00e433c800103b601bc00580fb001200341a393f501fa078c0dd8fff0f5a3fea006c0ad069e01fc014859b0006) (q (ReplayFast.packedGroup 4 0x1c1258007001600145b680390782345457880bf0159002e00181a30012001c005834e800b13d400280f68017000400180ad007202342ca879103b60fb40b0927500161b7c028894912a6253447b891d11e6248c00e87850ac6003400f801716a5001e00487088007002424a802b14b229bc007801714d6001c00195b9001200ac0078017000e345c5378a6b0006297c01881db092a296453180ad078600a400d80190bd64cac48a8921117a23dc46f8027080615942b0832b06b600da003c0070056086a007c0ad0012076c53780351236253c48c89230b22125452c80752402298c0078a772ae21b7c019400f800200240ed8a6f006a24544268031092a29640608caf039e297a004c4950002076c00480111546264c00780350b22246449180ad00ea480454b8069154200840a1400f8012004455180f303b600ac0a7817f000e00ac00b8a9f003202b49958915123623dc4a780131526016402880270cf210c40074013800e086a008c155005d00260048011015a001c000802b02aa004c0cb8b97007205e410d8af10772011c0ed859701822db45fa8b170ede034c05383930d62056c3b0917f0e76008c5ae401383b62e5c00080351232248c00c803901b61ac43b0873b012602b2008c00103b6002455180351232004c55085e70b3e) (ReplayFast.packedGroup 1 0x180090002002c0038005034a1c24056910502d60f1c00681cf013e2bc2006c00301c600e2003c003034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39357 : (runProg 6 (evenMask 217) (s39357,get4 s39357 0) p39357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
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
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h71 h78 h84 h88 h92 h96 h112 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3261,Z7579,(R u1 Z3 1)⟩,⟨Z992,(R Z4636 u120 120),Z992,Z992⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5622 u124 124),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u49 Z2492 49),Z6849,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z163,Z3489,Z7787,Z163⟩,⟨Z1162,Z4936,Z1162,Z1162⟩,⟨Z1888,Z6050,Z1888,Z1888⟩,⟨Z2648,Z6967,Z2648,Z2648⟩⟩,⟨⟨(R u16 Z362 16),Z3690,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1338,(R (R Z5120 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2055,Z6396,Z2055,Z2055⟩,⟨(R Z2835 u120 120),(R Z7158 u71 71),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u109 Z659 109),Z3884,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1509,(R (R Z5203 u84 84) u112 112),Z1509,Z1509⟩,⟨(R u107 Z2238 107),Z6694,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3074 u28 28),Z7435,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3278,Z7613,(R u65 Z27 65)⟩,⟨Z1072,(R (R Z4751 u14 14) u78 78),Z1072,Z1072⟩,⟨Z1774,(R Z5791 u112 112),Z1774,Z1774⟩,⟨(R u113 Z2514 113),Z6871,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3522,Z7814,Z194⟩,⟨Z1192,(R (R Z5067 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1962,(R Z6112 u71 71),Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z7010,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3764,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1360,(R (R Z5139 u14 14) u78 78),Z1360,Z1360⟩,⟨Z2076,Z6446,Z2076,Z2076⟩,⟨(R Z2862 u24 24),Z7200,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (R Z4136 u14 14) u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨(R u32 Z1532 32),(R Z5264 u120 120),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u107 Z2277 107),Z6730,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3151 109),Z7464,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3320,Z7697,(R u1 Z44 1)⟩,⟨Z1105,(R Z4768 u84 84),Z1105,Z1105⟩,⟨(R u107 Z1830 107),(R (R Z5866 u112 112) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2530 49),(R Z6895 u71 71),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3575,Z7841,(R Z269 u14 14)⟩,⟨Z1278,(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),Z1278,Z1278⟩,⟨Z1986,Z6218,Z1986,Z1986⟩,⟨Z2756,Z7032,Z2756,Z2756⟩⟩,⟨⟨(R Z506 u78 78),Z3821,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1397,(R (R Z5164 u14 14) u78 78),Z1397,Z1397⟩,⟨Z2175,Z6580,Z2175,Z2175⟩,⟨Z2958,Z7261,Z2958,Z2958⟩⟩,⟨⟨Z898,(R (R (R Z4171 u14 14) u78 78) u112 112),Z898,Z898⟩,⟨(R u32 Z1576 32),(R Z5372 u84 84),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 Z2318 109),Z6780,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3191,Z7484,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3375,Z7731,(R u1 Z100 1)⟩,⟨Z1131,(R (R Z4908 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1870,Z6000,Z1870,Z1870⟩,⟨(R u49 Z2579 49),Z6939,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3620,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1312,(R (R Z5101 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2018,Z6330,Z2018,Z2018⟩,⟨Z2791,(R Z7102 u71 71),Z2791,Z2791⟩⟩,⟨⟨(R u107 Z557 107),Z3859,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1477,(R (R (R Z5180 u14 14) u78 78) u124 124),Z1477,Z1477⟩,⟨(R u43 Z2216 43),Z6628,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2994 u124 124),Z7402,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z936,Z4392,Z936,Z936⟩,⟨Z1611,Z5530,Z1611,Z1611⟩,⟨(R u45 Z2335 45),Z6802,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z7537,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3265,Z7598,(R u1 Z8 1)⟩,⟨(R (R Z1011 u24 24) u28 28),(R Z4676 u112 112),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5662,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2499 49),Z6853,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z172,Z3496,Z7791,Z172⟩,⟨Z1167,(R (R Z5048 u112 112) u124 124),Z1167,Z1167⟩,⟨(R u109 Z1918 109),Z6068,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6983,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z371 16),Z3716,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1343,(R (R Z5125 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2059,Z6414,Z2059,Z2059⟩,⟨Z2839,(R Z7163 u71 71),Z2839,Z2839⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z3979 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1515,Z5223,Z1515,Z1515⟩,⟨(R u43 Z2243 43),Z6706,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,Z7442,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z3282 32),Z7619,(R u65 Z31 65)⟩,⟨Z1083,(R (R Z4755 u14 14) u78 78),Z1083,Z1083⟩,⟨Z1779,(R Z5802 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2518 113),Z6875,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3536,Z7822,(R u65 Z225 65)⟩,⟨(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R Z5071 u14 14) u78 78),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1249 u84 84) 88) u96 96) u120 120)⟩,⟨Z1970,(R Z6156 u71 71),Z1970,Z1970⟩,⟨(R u113 Z2720 113),Z7016,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z480 u14 14),Z3773,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1382 u28 28),(R (R (R Z5143 u14 14) u78 78) u112 112),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6504,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2893,Z7218,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4144 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1552,(R Z5294 u120 120),Z1552,Z1552⟩,⟨(R u45 Z2301 45),(R Z6740 u71 71),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3171,Z7470,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3325,Z7702,(R u65 Z64 65)⟩,⟨Z1115,Z4831,Z1115,Z1115⟩,⟨Z1850,(R (R Z5870 u120 120) u124 124),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R Z6900 u71 71),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3598,Z7847,(R Z273 u14 14)⟩,⟨Z1284,(R (R Z5088 u14 14) u78 78),Z1284,Z1284⟩,⟨Z1990,Z6296,Z1990,Z1990⟩,⟨Z2769,(R Z7052 u71 71),Z2769,Z2769⟩⟩,⟨⟨(R Z510 u78 78),Z3826,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R (R Z5168 u14 14) u78 78) u120 120),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨Z2195,Z6588,Z2195,Z2195⟩,⟨Z2965,Z7274,Z2965,Z2965⟩⟩,⟨⟨Z904,(R (R (R Z4177 u14 14) u78 78) u124 124),Z904,Z904⟩,⟨(R u32 Z1580 32),(R (R Z5398 u84 84) u112 112),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2322 109),Z6786,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3197,Z7492,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3384,Z7772,(R u65 Z117 65)⟩,⟨(R u88 Z1135 88),(R (R Z4913 u14 14) u78 78),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1876,Z6008,Z1876,Z1876⟩,⟨(R u113 Z2604 113),Z6943,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z3637,Z320,Z320⟩,⟨Z1316,(R (R Z5106 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2034,Z6340,Z2034,Z2034⟩,⟨Z2797,(R Z7124 u71 71),Z2797,Z2797⟩⟩,⟨⟨Z593,Z3863,Z593,Z593⟩,⟨Z1490,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z1490,Z1490⟩,⟨(R u43 Z2225 43),Z6646,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2998 u124 124),Z7407,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z958,Z4492,Z958,Z958⟩,⟨Z1615,Z5541,Z1615,Z1615⟩,⟨(R u109 Z2363 109),Z6811,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3232,Z7552,Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3270,Z7602,(R u65 Z19 65)⟩,⟨Z1044,(R (R Z4700 u112 112) u124 124),Z1044,Z1044⟩,⟨Z1754,(R Z5721 u120 120),Z1754,Z1754⟩,⟨(R u113 Z2506 113),Z6857,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3503,Z7796,Z180⟩,⟨(R u88 Z1175 88),(R (R Z5058 u14 14) u78 78),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1931 109),Z6082,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7001,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u88 Z398 88),Z3735,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u92 Z1347 92),(R (R Z5130 u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2063,Z6422,Z2063,Z2063⟩,⟨Z2845,(R Z7171 u71 71),Z2845,Z2845⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R Z4108 u120 120),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1519,Z5234,Z1519,Z1519⟩,⟨(R u43 Z2247 43),Z6716,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3134 109),Z7455,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z3312 u96 96) u120 120) u124 124),Z7624,(R u1 Z36 1)⟩,⟨Z1093,(R (R Z4760 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1784,(R (R Z5843 u112 112) u120 120),Z1784,Z1784⟩,⟨Z2522,Z6880,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z239 65),Z3557,Z7829,(R u65 Z239 65)⟩,⟨(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),(R (R (R Z5075 u14 14) u78 78) u84 84),(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120)⟩,⟨Z1976,Z6180,Z1976,Z1976⟩,⟨Z2734,Z7023,Z2734,Z2734⟩⟩,⟨⟨(R Z485 u14 14),Z3799,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u92 Z1388 92),(R (R Z5147 u14 14) u78 78),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6526,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u113 Z2928 113),Z7239,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4156 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1567 u96 96),(R Z5306 u112 112),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u45 Z2310 45),Z6749,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3180,Z7476,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3337,Z7711,(R u65 Z68 65)⟩,⟨(R u88 Z1122 88),Z4876,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1858,Z5964,Z1858,Z1858⟩,⟨(R u113 Z2554 113),Z6912,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z285,Z3609,Z7852,Z285⟩,⟨Z1293,(R (R Z5093 u14 14) u78 78),Z1293,Z1293⟩,⟨Z1994,Z6308,Z1994,Z1994⟩,⟨Z2779,(R Z7077 u71 71),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z532 43),Z3830,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R Z5172 u14 14) u78 78),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,⟨Z2202,Z6598,Z2202,Z2202⟩,⟨Z2972,Z7283,Z2972,Z2972⟩⟩,⟨⟨Z908,(R (R Z4182 u14 14) u78 78),Z908,Z908⟩,⟨Z1585,(R (R Z5411 u84 84) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2326 109),Z6790,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3201,Z7517,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3412,Z7778,(R Z139 u71 71)⟩,⟨Z1139,(R (R (R Z4917 u14 14) u78 78) u120 120),Z1139,Z1139⟩,⟨Z1880,Z6020,Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z6953,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z324,Z3656,Z324,Z324⟩,⟨Z1326,(R (R (R Z5110 u14 14) u78 78) u112 112),Z1326,Z1326⟩,⟨(R Z2047 u71 71),Z6348,(R Z2047 u71 71),(R Z2047 u71 71)⟩,⟨Z2813,(R Z7139 u71 71),Z2813,Z2813⟩⟩,⟨⟨Z606,Z3874,Z606,Z606⟩,⟨Z1498,(R (R (R Z5188 u14 14) u78 78) u120 120),Z1498,Z1498⟩,⟨(R u107 Z2229 107),Z6664,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u43 Z3018 43),Z7414,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z979,(R Z4604 u112 112),Z979,Z979⟩,⟨(R Z1619 u96 96),(R Z5567 u112 112),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6817,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3238,Z7557,Z3238,Z3238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u32 Z3274 32),Z7607,(R u65 Z23 65)⟩,⟨Z1067,(R Z4724 u124 124),Z1067,Z1067⟩,⟨Z1769,(R (R Z5743 u112 112) u120 120),Z1769,Z1769⟩,⟨(R u113 Z2510 113),Z6865,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3512,Z7804,(R Z190 u84 84)⟩,⟨(R u88 Z1181 88),(R (R Z5062 u14 14) u78 78),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1949,Z6094,Z1949,Z1949⟩,⟨(R u49 Z2694 49),Z7005,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1351,Z1351⟩,⟨Z2067,Z6434,Z2067,Z2067⟩,⟨Z2852,Z7195,Z2852,Z2852⟩⟩,⟨⟨(R Z776 u71 71),(R (R Z4130 u14 14) u78 78),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1524,Z5247,Z1524,Z1524⟩,⟨(R u43 Z2251 43),Z6724,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3143 109),Z7459,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),Z7628,(R u1 Z40 1)⟩,⟨Z1101,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1101,Z1101⟩,⟨(R u107 Z1818 107),(R Z5859 u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R Z6887 u71 71),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z257,Z3564,Z7835,Z257⟩,⟨Z1266,(R (R (R Z5080 u14 14) u78 78) u84 84),Z1266,Z1266⟩,⟨Z1982,Z6200,Z1982,Z1982⟩,⟨Z2748,Z7028,Z2748,Z2748⟩⟩,⟨⟨Z499,Z3816,Z499,Z499⟩,⟨(R u92 Z1392 92),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6572,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,Z7247,Z2942,Z2942⟩⟩,⟨⟨Z883,(R (R Z4166 u14 14) u78 78),Z883,Z883⟩,⟨Z1572,(R (R Z5324 u84 84) u124 124),Z1572,Z1572⟩,⟨(R u109 Z2314 109),Z6758,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3185,Z7480,Z3185,Z3185⟩⟩⟩,⟨⟨⟨Z87,Z3357,Z7723,Z87⟩,⟨Z1126,(R (R Z4904 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1864,Z5978,Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z6933,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3616,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1304,(R (R (R Z5097 u14 14) u78 78) u112 112),Z1304,Z1304⟩,⟨Z2006,Z6320,Z2006,Z2006⟩,⟨(R Z2783 u120 120),(R Z7089 u71 71),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3848,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1471,(R (R Z5176 u14 14) u78 78),Z1471,Z1471⟩,⟨Z2206,Z6612,Z2206,Z2206⟩,⟨Z2990,Z7289,Z2990,Z2990⟩⟩,⟨⟨(R Z931 u84 84),(R Z4280 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1591,(R Z5477 u120 120),Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z6795,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3205,Z7533,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z158,Z3420,Z7783,Z158⟩,⟨Z1148,Z4926,Z1148,Z1148⟩,⟨Z1884,Z6034,Z1884,Z1884⟩,⟨Z2628,Z6962,Z2628,Z2628⟩⟩,⟨⟨(R u16 Z355 16),Z3683,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u92 Z1334 92),(R (R Z5114 u14 14) u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2051,Z6372,Z2051,Z2051⟩,⟨Z2831,(R Z7144 u71 71),Z2831,Z2831⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1503,(R (R Z5192 u14 14) u78 78),Z1503,Z1503⟩,⟨(R u107 Z2234 107),Z6676,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z7419,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z983 u84 84),Z4624,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1623 u96 96),(R Z5583 u120 120),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u16 Z2455 16),Z6835,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3246,Z7562,Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3262,Z7584,(R u1 Z4 1)⟩,⟨Z993,(R Z4640 u124 124),Z993,Z993⟩,⟨(R u32 (R (R Z1647 u24 24) u28 28) 32),Z5626,(R u32 (R (R Z1647 u24 24) u28 28) 32),(R u32 (R (R Z1647 u24 24) u28 28) 32)⟩,⟨(R u49 Z2493 49),Z6850,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z164,Z3491,Z7788,Z164⟩,⟨Z1163,Z5005,Z1163,Z1163⟩,⟨Z1889,Z6052,Z1889,Z1889⟩,⟨Z2651,Z6968,Z2651,Z2651⟩⟩,⟨⟨(R u16 Z364 16),Z3691,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1340,(R (R (R Z5122 u14 14) u78 78) u112 112),Z1340,Z1340⟩,⟨Z2056,Z6398,Z2056,Z2056⟩,⟨(R Z2836 u120 120),(R Z7159 u71 71),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u109 Z660 109),Z3885,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1510,(R (R Z5204 u84 84) u120 120),Z1510,Z1510⟩,⟨(R u107 Z2239 107),Z6696,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3075 u28 28),Z7438,(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z3279 32),Z7614,(R u65 Z28 65)⟩,⟨Z1076,(R (R (R Z4752 u14 14) u78 78) u84 84),Z1076,Z1076⟩,⟨Z1775,(R Z5792 u120 120),Z1775,Z1775⟩,⟨(R u113 Z2515 113),Z6872,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3524,Z7818,(R u1 Z195 1)⟩,⟨(R Z1200 u71 71),(R (R (R Z5068 u14 14) u78 78) u112 112),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1966,(R Z6118 u71 71),Z1966,Z1966⟩,⟨(R u113 Z2714 113),Z7011,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z3765,Z455,Z455⟩,⟨Z1371,(R (R Z5140 u14 14) u78 78),Z1371,Z1371⟩,⟨Z2079,Z6448,Z2079,Z2079⟩,⟨(R Z2864 u24 24),Z7201,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (R Z4138 u14 14) u78 78),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 Z1534 32),Z5267,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6733 u71 71),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3153,Z7467,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3321,Z7699,(R u1 Z45 1)⟩,⟨Z1112,Z4771,Z1112,Z1112⟩,⟨Z1833,(R (R Z5867 u112 112) u124 124),Z1833,Z1833⟩,⟨(R u49 Z2531 49),(R Z6896 u71 71),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z270,Z3577,Z7842,Z270⟩,⟨Z1279,(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),Z1279,Z1279⟩,⟨Z1987,Z6220,Z1987,Z1987⟩,⟨Z2757,Z7033,Z2757,Z2757⟩⟩,⟨⟨(R Z507 u78 78),Z3823,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1401,(R (R Z5165 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2176,Z6582,Z2176,Z2176⟩,⟨Z2959,Z7263,Z2959,Z2959⟩⟩,⟨⟨Z899,(R (R (R Z4172 u14 14) u78 78) u112 112),Z899,Z899⟩,⟨(R u32 Z1577 32),(R Z5384 u84 84),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 Z2319 109),Z6782,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3193,Z7485,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3378,Z7732,(R u1 Z102 1)⟩,⟨(R u88 Z1132 88),(R (R Z4909 u14 14) u78 78),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1873,Z6005,Z1873,Z1873⟩,⟨(R u49 Z2588 49),Z6940,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3632,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1313,(R (R Z5102 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2021,Z6332,Z2021,Z2021⟩,⟨Z2794,(R Z7103 u71 71),Z2794,Z2794⟩⟩,⟨⟨(R u107 Z558 107),Z3860,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1487,(R (R Z5181 u14 14) u78 78),Z1487,Z1487⟩,⟨(R u43 Z2222 43),Z6630,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2995 u124 124),Z7403,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z941,Z4400,Z941,Z941⟩,⟨Z1612,Z5531,Z1612,Z1612⟩,⟨(R u45 Z2337 45),Z6803,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3210,Z7538,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3266,Z7599,(R u1 Z12 1)⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z4680 u120 120),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5701 u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2500 49),Z6854,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z174,Z3498,Z7792,Z174⟩,⟨Z1168,(R Z5050 u112 112),Z1168,Z1168⟩,⟨(R u109 Z1924 109),Z6070,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6987,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u88 Z391 88),Z3719,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u92 Z1344 92),(R (R Z5126 u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2060,Z6416,Z2060,Z2060⟩,⟨Z2841,(R Z7166 u71 71),Z2841,Z2841⟩⟩,⟨⟨Z724,(R (R Z3980 u14 14) u78 78),Z724,Z724⟩,⟨Z1516,Z5224,Z1516,Z1516⟩,⟨(R u43 Z2244 43),Z6708,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3108 45),Z7443,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z3283 32),Z7620,(R u65 Z32 65)⟩,⟨Z1089,(R (R Z4756 u14 14) u78 78),Z1089,Z1089⟩,⟨Z1780,(R Z5818 u112 112),Z1780,Z1780⟩,⟨(R u113 Z2519 113),Z6876,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3543,Z7823,(R u65 Z226 65)⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R Z5072 u14 14) u78 78),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨Z1972,(R Z6168 u71 71),Z1972,Z1972⟩,⟨(R u113 Z2725 113),Z7017,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z481 u14 14),Z3774,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1383 u28 28),(R (R (R Z5144 u14 14) u78 78) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R Z2098 u120 120),Z6506,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u49 Z2902 49),Z7222,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4146 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1554,(R Z5300 u124 124),Z1554,Z1554⟩,⟨(R u45 Z2307 45),(R Z6742 u71 71),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3173,Z7473,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3326,Z7703,(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),Z4868,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1852,(R Z5872 u124 124),Z1852,Z1852⟩,⟨(R u113 Z2551 113),Z6902,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z276,Z3601,Z7848,Z276⟩,⟨Z1286,(R (R Z5089 u14 14) u78 78),Z1286,Z1286⟩,⟨Z1991,Z6298,Z1991,Z1991⟩,⟨Z2770,(R Z7069 u71 71),Z2770,Z2770⟩⟩,⟨⟨(R Z511 u78 78),Z3827,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R Z5169 u14 14) u78 78) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨Z2196,Z6592,Z2196,Z2196⟩,⟨Z2968,Z7279,Z2968,Z2968⟩⟩,⟨⟨Z905,(R (R (R Z4178 u14 14) u78 78) u124 124),Z905,Z905⟩,⟨(R u32 Z1581 32),(R (R Z5399 u84 84) u120 120),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u109 Z2323 109),Z6787,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3198,Z7496,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3385,Z7775,(R u65 Z118 65)⟩,⟨(R u88 Z1136 88),(R (R Z4914 u14 14) u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1877,Z6012,Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z6944,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z321,Z3639,Z321,Z321⟩,⟨Z1317,(R (R Z5107 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2043,Z6342,Z2043,Z2043⟩,⟨Z2807,(R Z7127 u71 71),Z2807,Z2807⟩⟩,⟨⟨(R u92 Z594 92),Z3864,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1493,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1493,Z1493⟩,⟨(R u107 Z2226 107),Z6652,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2999,Z7408,Z2999,Z2999⟩⟩,⟨⟨Z959,Z4592,Z959,Z959⟩,⟨Z1616,Z5559,Z1616,Z1616⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6812,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3234,Z7553,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u32 Z3271 32),Z7603,(R u65 Z20 65)⟩,⟨Z1063,(R Z4704 u112 112),Z1063,Z1063⟩,⟨Z1755,Z5731,Z1755,Z1755⟩,⟨(R u113 Z2507 113),Z6858,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3505,Z7797,Z182⟩,⟨(R u88 Z1176 88),(R (R Z5059 u14 14) u78 78),(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨(R u109 Z1936 109),Z6086,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,Z7002,Z2681,Z2681⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z3756,(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,⟨(R u92 Z1348 92),(R (R Z5131 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2064,Z6426,Z2064,Z2064⟩,⟨Z2846,Z7189,Z2846,Z2846⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4122 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u32 Z1520 32),Z5241,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u43 Z2248 43),Z6718,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3137 109),Z7456,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z3313 u96 96) u112 112) u124 124),Z7625,(R u1 Z37 1)⟩,⟨Z1094,(R (R Z4761 u14 14) u78 78),Z1094,Z1094⟩,⟨(R u43 Z1789 43),(R Z5846 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),Z6882,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z244 u71 71),Z3559,Z7831,(R Z244 u71 71)⟩,⟨Z1254,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1254,Z1254⟩,⟨Z1979,Z6182,Z1979,Z1979⟩,⟨Z2737,Z7024,Z2737,Z2737⟩⟩,⟨⟨Z488,Z3800,Z488,Z488⟩,⟨(R u92 Z1389 92),(R (R Z5157 u14 14) u78 78),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6530,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2930 113),Z7242,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4158 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1568 u78 78) u96 96),(R (R Z5307 u120 120) u124 124),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u45 Z2311 45),Z6750,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3181,Z7477,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3351,Z7714,(R u65 Z69 65)⟩,⟨(R u88 Z1123 88),(R Z4879 u120 120),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1861,Z5970,Z1861,Z1861⟩,⟨(R u113 Z2555 113),Z6913,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z286,Z3613,Z286,Z286⟩,⟨Z1296,(R (R Z5094 u14 14) u78 78),Z1296,Z1296⟩,⟨Z1995,Z6314,Z1995,Z1995⟩,⟨Z2780,(R Z7078 u71 71),Z2780,Z2780⟩⟩,⟨⟨(R u107 Z542 107),Z3831,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1466,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1466,Z1466⟩,⟨Z2203,Z6600,Z2203,Z2203⟩,⟨Z2978,Z7285,Z2978,Z2978⟩⟩,⟨⟨Z926,(R (R Z4184 u14 14) u78 78),Z926,Z926⟩,⟨Z1587,(R (R Z5414 u84 84) u120 120),Z1587,Z1587⟩,⟨(R u109 Z2327 109),Z6791,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3202,Z7518,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z141,Z3415,Z7779,Z141⟩,⟨Z1140,(R (R (R Z4918 u14 14) u78 78) u124 124),Z1140,Z1140⟩,⟨Z1881,Z6024,Z1881,Z1881⟩,⟨(R u113 Z2616 113),Z6954,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z325,Z3658,Z325,Z325⟩,⟨Z1327,(R (R (R Z5111 u14 14) u78 78) u120 120),Z1327,Z1327⟩,⟨(R Z2048 u71 71),Z6350,(R Z2048 u71 71),(R Z2048 u71 71)⟩,⟨Z2827,(R Z7140 u71 71),Z2827,Z2827⟩⟩,⟨⟨(R u92 Z607 92),Z3875,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1499,(R (R (R Z5189 u14 14) u78 78) u120 120),Z1499,Z1499⟩,⟨(R u107 Z2230 107),Z6670,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),Z7415,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z980,(R Z4608 u120 120),Z980,Z980⟩,⟨(R Z1620 u96 96),(R (R Z5577 u112 112) u120 120),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6830,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3239,Z7558,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3275,Z7608,(R u65 Z24 65)⟩,⟨Z1068,(R (R Z4733 u14 14) u78 78),Z1068,Z1068⟩,⟨Z1770,(R (R Z5747 u120 120) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2511 113),Z6867,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3517,Z7805,(R Z191 u84 84)⟩,⟨(R u88 Z1183 88),(R (R Z5064 u14 14) u78 78),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1955,Z6098,Z1955,Z1955⟩,⟨(R u49 Z2700 49),Z7006,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3761,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1352,(R (R (R Z5135 u14 14) u78 78) u124 124),Z1352,Z1352⟩,⟨Z2068,Z6436,Z2068,Z2068⟩,⟨Z2854,Z7196,Z2854,Z2854⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (R Z4132 u14 14) u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1526,Z5257,Z1526,Z1526⟩,⟨(R u43 Z2252 43),Z6725,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3145 109),Z7460,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3317,Z7629,(R u1 Z41 1)⟩,⟨Z1102,(R (R (R Z4765 u14 14) u78 78) u124 124),Z1102,Z1102⟩,⟨(R u107 Z1819 107),(R (R (R Z5863 u112 112) u120 120) u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z6888 u71 71),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3566,Z7836,Z263⟩,⟨Z1267,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1267,Z1267⟩,⟨Z1983,Z6204,Z1983,Z1983⟩,⟨Z2749,Z7029,Z2749,Z2749⟩⟩,⟨⟨Z500,Z3817,Z500,Z500⟩,⟨(R u92 Z1393 92),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6574,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,Z7258,Z2946,Z2946⟩⟩,⟨⟨Z894,(R (R Z4168 u14 14) u78 78),Z894,Z894⟩,⟨(R u32 Z1573 32),(R Z5343 u84 84),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u109 Z2315 109),Z6760,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3186,Z7481,Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z7726,Z88⟩,⟨Z1127,(R (R (R Z4905 u14 14) u78 78) u84 84),Z1127,Z1127⟩,⟨Z1866,Z5988,Z1866,Z1866⟩,⟨Z2574,Z6935,Z2574,Z2574⟩⟩,⟨⟨(R Z295 u78 78),Z3617,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1305,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1305,Z1305⟩,⟨Z2009,Z6322,Z2009,Z2009⟩,⟨(R Z2784 u120 120),(R Z7090 u71 71),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u107 Z551 107),Z3849,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1472,(R (R Z5177 u14 14) u78 78),Z1472,Z1472⟩,⟨(R u43 Z2212 43),Z6616,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2991,Z7291,Z2991,Z2991⟩⟩,⟨⟨(R Z932 u84 84),(R Z4284 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1598,(R Z5478 u124 124),Z1598,Z1598⟩,⟨(R u45 Z2331 45),Z6797,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3206,Z7534,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z160,Z3460,Z7784,Z160⟩,⟨Z1159,(R Z4932 u112 112),Z1159,Z1159⟩,⟨Z1885,Z6042,Z1885,Z1885⟩,⟨Z2645,Z6963,Z2645,Z2645⟩⟩,⟨⟨Z357,Z3684,Z357,Z357⟩,⟨(R u92 Z1335 92),(R (R Z5116 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2052,Z6384,Z2052,Z2052⟩,⟨Z2832,(R Z7146 u71 71),Z2832,Z2832⟩⟩,⟨⟨(R u45 Z634 45),Z3881,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1504,(R Z5197 u84 84),Z1504,Z1504⟩,⟨(R u107 Z2235 107),Z6686,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z7420,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z984 u84 84),Z4626,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z5584 u124 124),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨Z2456,Z6837,Z2456,Z2456⟩,⟨Z3252,Z7563,Z3252,Z3252⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3263,Z7587,(R u1 Z5 1)⟩,⟨Z999,Z4648,Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5643 u112 112) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2495 49),Z6851,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z166,Z3493,Z7789,Z166⟩,⟨Z1164,Z5023,Z1164,Z1164⟩,⟨Z1890,Z6058,Z1890,Z1890⟩,⟨Z2652,Z6969,Z2652,Z2652⟩⟩,⟨⟨Z366,Z3696,Z366,Z366⟩,⟨Z1341,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1341,Z1341⟩,⟨Z2057,Z6400,Z2057,Z2057⟩,⟨(R Z2837 u120 120),(R Z7160 u71 71),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u109 Z663 109),Z3886,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1513,(R (R Z5205 u84 84) u124 124),Z1513,Z1513⟩,⟨(R u107 Z2240 107),Z6698,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3077 u28 28),Z7439,(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z3280 32),Z7617,(R u65 Z29 65)⟩,⟨Z1077,(R (R Z4753 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1777,(R Z5797 u112 112),Z1777,Z1777⟩,⟨(R u113 Z2516 113),Z6873,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3525,Z7819,(R u1 Z200 1)⟩,⟨(R u88 Z1230 88),(R (R (R Z5069 u14 14) u78 78) u120 120),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1967,(R Z6134 u71 71),Z1967,Z1967⟩,⟨(R u113 Z2718 113),Z7012,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,Z3767,Z459,Z459⟩,⟨Z1375,(R (R Z5141 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2082,Z6498,Z2082,Z2082⟩,⟨(R Z2865 u24 24),Z7210,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (R Z4140 u14 14) u78 78),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R Z1544 u14 14),(R Z5281 u120 120),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u45 Z2299 45),(R Z6734 u71 71),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,Z7468,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3322,Z7700,(R u65 Z62 65)⟩,⟨Z1113,(R Z4779 u112 112),Z1113,Z1113⟩,⟨Z1837,(R Z5868 u112 112),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R Z6897 u71 71),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3589,Z7844,(R Z271 u14 14)⟩,⟨Z1281,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1281,Z1281⟩,⟨Z1988,Z6230,Z1988,Z1988⟩,⟨Z2759,Z7035,Z2759,Z2759⟩⟩,⟨⟨(R Z508 u78 78),Z3824,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1412,(R (R Z5166 u14 14) u78 78),Z1412,Z1412⟩,⟨Z2177,Z6584,Z2177,Z2177⟩,⟨Z2960,Z7264,Z2960,Z2960⟩⟩,⟨⟨Z900,(R (R (R Z4174 u14 14) u78 78) u120 120),Z900,Z900⟩,⟨(R u32 Z1578 32),(R (R Z5385 u84 84) u112 112),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2320 109),Z6784,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z7487,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3380,Z7769,(R u1 Z104 1)⟩,⟨(R u88 Z1133 88),(R (R Z4910 u14 14) u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1874,Z6006,Z1874,Z1874⟩,⟨(R u113 Z2602 113),Z6941,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z3633,Z309,Z309⟩,⟨Z1314,(R (R Z5103 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2023,Z6334,Z2023,Z2023⟩,⟨Z2795,(R Z7104 u71 71),Z2795,Z2795⟩⟩,⟨⟨Z565,Z3861,Z565,Z565⟩,⟨Z1488,(R (R Z5182 u14 14) u78 78),Z1488,Z1488⟩,⟨(R u43 Z2223 43),Z6634,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2996 u124 124),Z7405,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z953,(R Z4456 u120 120),Z953,Z953⟩,⟨Z1613,(R Z5537 u112 112),Z1613,Z1613⟩,⟨(R u109 Z2360 109),Z6805,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,Z7541,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z3268 32),Z7600,(R u1 Z16 1)⟩,⟨(R (R Z1015 u24 24) u28 28),Z4692,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1731,Z5718,Z1731,Z1731⟩,⟨(R u49 Z2502 49),Z6855,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z176,Z3500,Z7793,Z176⟩,⟨(R Z1170 u24 24),(R Z5053 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z1925 109),Z6072,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6988,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z392,Z3722,Z392,Z392⟩,⟨(R u92 Z1345 92),(R (R Z5127 u14 14) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2061,Z6418,Z2061,Z2061⟩,⟨Z2842,(R Z7168 u71 71),Z2842,Z2842⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4050 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1517,Z5227,Z1517,Z1517⟩,⟨(R u43 Z2245 43),Z6710,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3115 45),Z7453,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u32 Z3284 32),Z7622,(R u65 Z34 65)⟩,⟨Z1090,(R (R Z4757 u14 14) u78 78),Z1090,Z1090⟩,⟨Z1781,(R Z5819 u120 120),Z1781,Z1781⟩,⟨(R u113 Z2520 113),Z6877,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3553,Z7826,(R u65 Z227 65)⟩,⟨(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R Z5073 u14 14) u78 78) u84 84),(R (R (R u88 Z1251 88) u96 96) u120 120),(R (R (R u88 Z1251 88) u96 96) u120 120)⟩,⟨Z1973,Z6174,Z1973,Z1973⟩,⟨(R u113 Z2726 113),Z7021,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z483,Z3794,Z483,Z483⟩,⟨(R Z1385 u28 28),(R (R (R Z5145 u14 14) u78 78) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2099 u112 112) u120 120),Z6518,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u113 Z2921 113),Z7223,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4148 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1563,Z5301,Z1563,Z1563⟩,⟨(R u45 Z2308 45),(R Z6743 u71 71),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3176,Z7474,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3327,Z7704,(R u65 Z66 65)⟩,⟨(R Z1119 u24 24),Z4869,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1853,Z5954,Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z6908,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z277,Z3602,Z7850,Z277⟩,⟨Z1290,(R (R Z5090 u14 14) u78 78),Z1290,Z1290⟩,⟨Z1992,Z6300,Z1992,Z1992⟩,⟨Z2777,(R Z7073 u71 71),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z522 43),Z3828,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R Z5170 u14 14) u78 78),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨Z2199,Z6594,Z2199,Z2199⟩,⟨Z2970,Z7281,Z2970,Z2970⟩⟩,⟨⟨Z906,(R (R (R Z4179 u14 14) u78 78) u124 124),Z906,Z906⟩,⟨(R u32 Z1582 32),(R (R (R Z5408 u84 84) u112 112) u120 120),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u109 Z2324 109),Z6788,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3199,Z7497,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3388,Z7776,(R u65 Z128 65)⟩,⟨(R u88 Z1137 88),(R (R Z4915 u14 14) u78 78),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1878,Z6014,Z1878,Z1878⟩,⟨(R u113 Z2612 113),Z6945,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z322,Z3641,Z322,Z322⟩,⟨Z1324,(R (R Z5108 u14 14) u78 78),Z1324,Z1324⟩,⟨(R Z2044 u71 71),Z6344,(R Z2044 u71 71),(R Z2044 u71 71)⟩,⟨Z2809,(R Z7137 u71 71),Z2809,Z2809⟩⟩,⟨⟨(R u92 Z599 92),Z3866,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1494,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1494,Z1494⟩,⟨(R u107 Z2227 107),Z6658,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3005 43),Z7410,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z960,Z4596,Z960,Z960⟩,⟨Z1617,(R Z5561 u112 112),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6813,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3235,Z7554,Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3272,Z7604,(R u65 Z21 65)⟩,⟨Z1064,(R (R Z4712 u120 120) u124 124),Z1064,Z1064⟩,⟨Z1756,(R Z5733 u112 112),Z1756,Z1756⟩,⟨(R u113 Z2508 113),Z6862,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,Z3506,Z7798,Z185⟩,⟨(R u88 Z1178 88),(R (R Z5060 u14 14) u78 78),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1939,Z6088,Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z7003,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z406,Z3758,Z406,Z406⟩,⟨(R u92 Z1349 92),(R (R Z5132 u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2065,Z6428,Z2065,Z2065⟩,⟨Z2848,Z7191,Z2848,Z2848⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R Z4124 u14 14) u78 78),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u32 Z1521 32),(R Z5244 u124 124),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u43 Z2249 43),Z6722,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3139 109),Z7457,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z3314 u96 96) u112 112) u120 120),Z7626,(R u1 Z38 1)⟩,⟨Z1095,(R (R Z4762 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u43 Z1792 43),(R Z5849 u120 120),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2524 49),Z6883,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3560,Z7832,Z247⟩,⟨Z1255,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1255,Z1255⟩,⟨Z1980,Z6190,Z1980,Z1980⟩,⟨Z2745,Z7026,Z2745,Z2745⟩⟩,⟨⟨Z489,Z3810,Z489,Z489⟩,⟨(R u92 Z1390 92),(R (R Z5158 u14 14) u78 78),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6532,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),Z7244,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4160 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5309 u120 120),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u45 Z2312 45),Z6753,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3182,Z7478,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3352,Z7721,(R u65 Z70 65)⟩,⟨(R u88 Z1124 88),(R Z4885 u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1862,Z5972,Z1862,Z1862⟩,⟨(R u113 Z2556 113),Z6916,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3614,Z289,Z289⟩,⟨Z1301,(R (R Z5095 u14 14) u78 78),Z1301,Z1301⟩,⟨Z1996,Z6316,Z1996,Z1996⟩,⟨(R Z2781 u120 120),(R Z7081 u71 71),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3842,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1467,(R (R (R Z5174 u14 14) u78 78) u120 120),Z1467,Z1467⟩,⟨Z2204,Z6604,Z2204,Z2204⟩,⟨Z2979,Z7286,Z2979,Z2979⟩⟩,⟨⟨Z929,(R (R Z4186 u14 14) u78 78),Z929,Z929⟩,⟨Z1589,(R (R Z5416 u84 84) u124 124),Z1589,Z1589⟩,⟨(R u109 Z2328 109),Z6792,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3203,Z7531,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z151,Z3417,Z7781,Z151⟩,⟨Z1141,(R (R Z4919 u14 14) u78 78),Z1141,Z1141⟩,⟨Z1882,Z6026,Z1882,Z1882⟩,⟨(R u113 Z2617 113),Z6958,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z353,Z3672,Z353,Z353⟩,⟨(R Z1329 u28 28),(R (R (R Z5112 u14 14) u78 78) u124 124),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2049,Z6360,Z2049,Z2049⟩,⟨Z2828,(R Z7141 u71 71),Z2828,Z2828⟩⟩,⟨⟨(R u92 Z611 92),Z3876,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1500,(R (R (R Z5190 u14 14) u78 78) u124 124),Z1500,Z1500⟩,⟨(R u107 Z2232 107),Z6672,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7417,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z981,(R Z4612 u124 124),Z981,Z981⟩,⟨(R Z1621 u96 96),(R Z5579 u112 112),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6833,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3241,Z7559,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3276,Z7611,(R u65 Z25 65)⟩,⟨Z1070,Z4734,Z1070,Z1070⟩,⟨Z1771,(R Z5749 u120 120),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6869,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3519,Z7807,(R Z192 u84 84)⟩,⟨Z1187,(R (R Z5065 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1956,Z6100,Z1956,Z1956⟩,⟨(R u113 Z2708 113),Z7007,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5136 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2069,Z6438,Z2069,Z2069⟩,⟨Z2857,Z7197,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4134 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1528,Z5261,Z1528,Z1528⟩,⟨(R u107 Z2270 107),Z6726,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3147 109),Z7462,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3318,Z7631,(R u1 Z42 1)⟩,⟨Z1103,(R (R Z4766 u14 14) u78 78),Z1103,Z1103⟩,⟨(R u107 Z1827 107),(R (R Z5864 u112 112) u120 120),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2528 49),(R Z6892 u71 71),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z266,Z3572,Z7838,Z266⟩,⟨Z1275,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1275,Z1275⟩,⟨Z1984,Z6206,Z1984,Z1984⟩,⟨Z2750,Z7030,Z2750,Z2750⟩⟩,⟨⟨Z501,Z3818,Z501,Z501⟩,⟨(R u92 Z1394 92),(R (R (R Z5162 u14 14) u78 78) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2155,Z6576,Z2155,Z2155⟩,⟨Z2949,Z7259,Z2949,Z2949⟩⟩,⟨⟨Z895,(R (R (R Z4169 u14 14) u78 78) u112 112),Z895,Z895⟩,⟨(R u32 Z1574 32),(R (R Z5348 u84 84) u120 120),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u109 Z2316 109),Z6762,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3188,Z7482,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3372,Z7728,(R u1 Z89 1)⟩,⟨Z1128,(R (R Z4906 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1867,Z5994,Z1867,Z1867⟩,⟨Z2575,Z6937,Z2575,Z2575⟩⟩,⟨⟨Z296,Z3618,Z296,Z296⟩,⟨Z1306,(R (R (R Z5099 u14 14) u78 78) u124 124),Z1306,Z1306⟩,⟨Z2015,Z6326,Z2015,Z2015⟩,⟨(R Z2786 u120 120),(R Z7098 u71 71),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3854,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1473,(R (R (R Z5178 u14 14) u78 78) u112 112),Z1473,Z1473⟩,⟨(R u43 Z2213 43),Z6620,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2992,Z7292,Z2992,Z2992⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4300 u84 84) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1609,Z5482,Z1609,Z1609⟩,⟨(R u45 Z2332 45),Z6798,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3207,Z7535,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z161,Z3465,Z7785,Z161⟩,⟨Z1160,(R Z4934 u124 124),Z1160,Z1160⟩,⟨Z1886,Z6044,Z1886,Z1886⟩,⟨Z2646,Z6965,Z2646,Z2646⟩⟩,⟨⟨(R u16 Z358 16),Z3686,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1336 92),(R (R Z5118 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2053,Z6386,Z2053,Z2053⟩,⟨Z2833,(R Z7151 u71 71),Z2833,Z2833⟩⟩,⟨⟨(R u45 Z637 45),Z3882,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1506,(R Z5199 u84 84),Z1506,Z1506⟩,⟨(R u107 Z2236 107),Z6688,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3047 u124 124),Z7421,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z985 u84 84),Z4628,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u32 Z1629 32),Z5586,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u49 Z2490 49),Z6838,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3258,Z7565,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3264,Z7597,(R u1 Z7 1)⟩,⟨Z1005,(R Z4656 u112 112),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5647 u120 120) u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2496 49),Z6852,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z167,Z3495,Z7790,Z167⟩,⟨Z1165,(R Z5038 u120 120),Z1165,Z1165⟩,⟨(R u45 Z1892 45),Z6066,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2675 u120 120) u124 124),Z6970,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z368 16),Z3708,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1342,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1342,Z1342⟩,⟨Z2058,Z6406,Z2058,Z2058⟩,⟨(R Z2838 u120 120),(R Z7162 u71 71),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z3978 u14 14) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1514,(R Z5207 u84 84),Z1514,Z1514⟩,⟨(R u107 Z2241 107),Z6700,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3078 u28 28),Z7440,(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3281,Z7618,(R u65 Z30 65)⟩,⟨Z1082,(R (R Z4754 u14 14) u78 78),Z1082,Z1082⟩,⟨Z1778,(R Z5798 u120 120),Z1778,Z1778⟩,⟨(R u113 Z2517 113),Z6874,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3528,Z7820,(R u1 Z206 1)⟩,⟨(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R (R Z5070 u14 14) u78 78) u124 124),(R (R u88 (R Z1248 u84 84) 88) u96 96),(R (R u88 (R Z1248 u84 84) 88) u96 96)⟩,⟨Z1969,(R Z6140 u71 71),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z7015,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z469,Z3769,Z469,Z469⟩,⟨(R Z1381 u28 28),(R (R Z5142 u14 14) u78 78),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2088,Z6500,Z2088,Z2088⟩,⟨(R Z2866 u24 24),Z7211,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (R Z4142 u14 14) u78 78),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1550,(R Z5282 u124 124),Z1550,Z1550⟩,⟨(R u45 Z2300 45),(R Z6739 u71 71),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3169,Z7469,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3324,Z7701,(R u65 Z63 65)⟩,⟨Z1114,Z4814,Z1114,Z1114⟩,⟨Z1849,(R (R Z5869 u120 120) u124 124),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R Z6898 u71 71),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3591,Z7845,(R Z272 u14 14)⟩,⟨Z1283,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1283,Z1283⟩,⟨Z1989,Z6232,Z1989,Z1989⟩,⟨Z2768,Z7036,Z2768,Z2768⟩⟩,⟨⟨Z509,Z3825,Z509,Z509⟩,⟨(R u92 Z1442 92),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2178,Z6586,Z2178,Z2178⟩,⟨Z2962,Z7271,Z2962,Z2962⟩⟩,⟨⟨Z901,(R (R (R Z4176 u14 14) u78 78) u120 120),Z901,Z901⟩,⟨(R u32 Z1579 32),(R (R Z5386 u84 84) u120 120),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2321 109),Z6785,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3196,Z7488,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3382,Z7771,(R u65 Z116 65)⟩,⟨(R u88 Z1134 88),(R (R Z4912 u14 14) u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1875,Z6007,Z1875,Z1875⟩,⟨(R u113 Z2603 113),Z6942,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z316,Z3635,Z316,Z316⟩,⟨Z1315,(R (R Z5104 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2028,Z6336,Z2028,Z2028⟩,⟨Z2796,(R Z7106 u71 71),Z2796,Z2796⟩⟩,⟨⟨(R u16 Z576 16),Z3862,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1489,(R (R (R (R Z5183 u14 14) u78 78) u112 112) u120 120),Z1489,Z1489⟩,⟨(R u43 Z2224 43),Z6638,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2997,Z7406,Z2997,Z2997⟩⟩,⟨⟨Z957,Z4484,Z957,Z957⟩,⟨Z1614,(R Z5538 u120 120),Z1614,Z1614⟩,⟨(R u109 Z2361 109),Z6809,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3220,Z7551,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3269,Z7601,(R u1 Z18 1)⟩,⟨Z1042,(R (R Z4696 u112 112) u120 120),Z1042,Z1042⟩,⟨Z1742,(R Z5720 u112 112),Z1742,Z1742⟩,⟨(R u49 Z2505 49),Z6856,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z3501,Z7795,Z178⟩,⟨(R Z1172 u24 24),(R (R (R Z5057 u14 14) u78 78) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1930 109),Z6074,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6991,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u88 Z395 88),Z3733,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u92 Z1346 92),(R (R Z5129 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2062,Z6420,Z2062,Z2062⟩,⟨Z2843,(R Z7169 u71 71),Z2843,Z2843⟩⟩,⟨⟨Z750,(R (R Z4052 u14 14) u78 78),Z750,Z750⟩,⟨Z1518,Z5233,Z1518,Z1518⟩,⟨(R u43 Z2246 43),Z6712,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3121 45),Z7454,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3311 u112 112) u120 120) u124 124),Z7623,Z35⟩,⟨Z1091,(R (R Z4759 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1782,(R Z5833 u120 120),Z1782,Z1782⟩,⟨(R u113 Z2521 113),Z6879,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3555,Z7828,(R u65 Z237 65)⟩,⟨(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120),(R (R (R Z5074 u14 14) u78 78) u84 84),(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1252 u84 84) 88) u96 96) u120 120)⟩,⟨Z1975,Z6176,Z1975,Z1975⟩,⟨Z2731,Z7022,Z2731,Z2731⟩⟩,⟨⟨(R Z484 u14 14),Z3795,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u92 Z1387 92),(R (R Z5146 u14 14) u78 78),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6520,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u113 Z2924 113),Z7226,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4154 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5304 u112 112) u124 124),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2309 45),(R Z6747 u71 71),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3179,Z7475,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3328,Z7708,(R u65 Z67 65)⟩,⟨(R Z1121 u24 24),(R Z4872 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1856,Z5956,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6910,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z3603,Z7851,Z283⟩,⟨Z1292,(R (R Z5091 u14 14) u78 78),Z1292,Z1292⟩,⟨Z1993,Z6306,Z1993,Z1993⟩,⟨Z2778,(R Z7076 u71 71),Z2778,Z2778⟩⟩,⟨⟨(R u43 Z531 43),Z3829,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R Z5171 u14 14) u78 78),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,⟨Z2201,Z6596,Z2201,Z2201⟩,⟨Z2971,Z7282,Z2971,Z2971⟩⟩,⟨⟨Z907,(R (R (R Z4180 u14 14) u78 78) u124 124),Z907,Z907⟩,⟨Z1584,(R (R (R Z5409 u84 84) u112 112) u124 124),Z1584,Z1584⟩,⟨(R u109 Z2325 109),Z6789,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3200,Z7500,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3390,Z7777,(R u65 Z130 65)⟩,⟨Z1138,(R (R (R Z4916 u14 14) u78 78) u112 112),Z1138,Z1138⟩,⟨Z1879,Z6016,Z1879,Z1879⟩,⟨(R u113 Z2613 113),Z6950,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z323,Z3654,Z323,Z323⟩,⟨Z1325,(R (R Z5109 u14 14) u78 78),Z1325,Z1325⟩,⟨(R Z2046 u71 71),Z6346,(R Z2046 u71 71),(R Z2046 u71 71)⟩,⟨Z2810,(R Z7138 u71 71),Z2810,Z2810⟩⟩,⟨⟨(R u92 Z605 92),Z3868,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1497,(R (R (R (R Z5187 u14 14) u78 78) u120 120) u124 124),Z1497,Z1497⟩,⟨(R u107 Z2228 107),Z6660,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u43 Z3009 43),Z7412,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z962,Z4600,Z962,Z962⟩,⟨Z1618,(R Z5562 u120 120),Z1618,Z1618⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6814,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3236,Z7556,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z3273 32),Z7606,(R u65 Z22 65)⟩,⟨Z1065,(R Z4716 u120 120),Z1065,Z1065⟩,⟨Z1768,(R Z5734 u120 120),Z1768,Z1768⟩,⟨(R u113 Z2509 113),Z6863,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3510,Z7803,(R Z188 u84 84)⟩,⟨(R u88 Z1179 88),(R (R Z5061 u14 14) u78 78),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1943,Z6092,Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z7004,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,(R (R (R Z5133 u14 14) u78 78) u112 112),Z1350,Z1350⟩,⟨Z2066,Z6430,Z2066,Z2066⟩,⟨Z2851,Z7193,Z2851,Z2851⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R (R (R Z4126 u14 14) u78 78) u84 84),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u32 Z1523 32),Z5245,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u43 Z2250 43),Z6723,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3141 109),Z7458,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),Z7627,(R u1 Z39 1)⟩,⟨Z1100,(R (R (R Z4763 u14 14) u78 78) u112 112),Z1100,Z1100⟩,⟨(R u107 Z1815 107),Z5852,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R Z6886 u71 71),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z251,Z3561,Z7833,Z251⟩,⟨Z1260,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1260,Z1260⟩,⟨Z1981,Z6198,Z1981,Z1981⟩,⟨Z2746,Z7027,Z2746,Z2746⟩⟩,⟨⟨Z495,Z3813,Z495,Z495⟩,⟨(R u92 Z1391 92),(R (R Z5159 u14 14) u78 78),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6569,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),Z7246,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4164 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5310 u124 124),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2313 109),Z6755,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3184,Z7479,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3353,Z7722,(R u65 Z71 65)⟩,⟨(R u88 Z1125 88),(R Z4900 u120 120),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1863,Z5976,Z1863,Z1863⟩,⟨(R u113 Z2557 113),Z6932,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z292,Z3615,Z292,Z292⟩,⟨Z1302,(R (R Z5096 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2003,Z6318,Z2003,Z2003⟩,⟨(R Z2782 u120 120),(R Z7086 u71 71),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3847,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1468,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1468,Z1468⟩,⟨Z2205,Z6608,Z2205,Z2205⟩,⟨Z2989,Z7288,Z2989,Z2989⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4188 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1590,Z5441,Z1590,Z1590⟩,⟨Z2329,Z6793,Z2329,Z2329⟩,⟨Z3204,Z7532,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z157,Z3418,Z7782,Z157⟩,⟨Z1146,(R (R Z4920 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1883,Z6028,Z1883,Z1883⟩,⟨Z2626,Z6960,Z2626,Z2626⟩⟩,⟨⟨Z354,Z3680,Z354,Z354⟩,⟨(R Z1330 u28 28),(R (R Z5113 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2050,Z6368,Z2050,Z2050⟩,⟨Z2830,(R Z7142 u71 71),Z2830,Z2830⟩⟩,⟨⟨(R Z613 u80 80),Z3878,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1501,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1501,Z1501⟩,⟨(R u107 Z2233 107),Z6674,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z7418,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z982,Z4620,Z982,Z982⟩,⟨(R Z1622 u96 96),(R Z5580 u112 112),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6834,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3242,Z7560,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z3277 32),Z7612,(R u65 Z26 65)⟩,⟨Z1071,(R Z4746 u112 112),Z1071,Z1071⟩,⟨Z1772,Z5789,Z1772,Z1772⟩,⟨(R u113 Z2513 113),Z6870,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3521,Z7811,(R Z193 u84 84)⟩,⟨Z1189,(R (R Z5066 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1959,(R Z6110 u71 71),Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z7008,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R (R Z5137 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2072,Z6442,Z2072,Z2072⟩,⟨Z2861,Z7198,Z2861,Z2861⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (R Z4135 u14 14) u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R u32 Z1530 32),(R Z5263 u112 112),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u107 Z2272 107),Z6727,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3150 109),Z7463,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3319,Z7632,(R u1 Z43 1)⟩,⟨Z1104,(R (R Z4767 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u107 Z1828 107),(R (R Z5865 u112 112) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2529 49),(R Z6893 u71 71),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z268 u14 14),Z3574,Z7839,(R Z268 u14 14)⟩,⟨Z1276,(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),Z1276,Z1276⟩,⟨Z1985,Z6214,Z1985,Z1985⟩,⟨Z2754,Z7031,Z2754,Z2754⟩⟩,⟨⟨Z505,Z3820,Z505,Z505⟩,⟨(R u92 Z1395 92),(R (R Z5163 u14 14) u78 78),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2174,Z6578,Z2174,Z2174⟩,⟨Z2957,Z7260,Z2957,Z2957⟩⟩,⟨⟨Z896,(R (R (R Z4170 u14 14) u78 78) u112 112),Z896,Z896⟩,⟨(R u32 Z1575 32),(R (R Z5349 u84 84) u124 124),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2317 109),Z6763,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3189,Z7483,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3373,Z7729,(R u1 Z91 1)⟩,⟨Z1130,(R (R Z4907 u14 14) u78 78),Z1130,Z1130⟩,⟨Z1869,Z5996,Z1869,Z1869⟩,⟨(R u49 Z2576 49),Z6938,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3619,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1307,(R (R Z5100 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2017,Z6328,Z2017,Z2017⟩,⟨Z2787,(R Z7101 u71 71),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z556 107),Z3858,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1475,(R (R (R Z5179 u14 14) u78 78) u120 120),Z1475,Z1475⟩,⟨(R u43 Z2214 43),Z6624,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2993 u124 124),Z7398,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z934,(R Z4360 u124 124),Z934,Z934⟩,⟨Z1610,(R (R Z5503 u120 120) u124 124),Z1610,Z1610⟩,⟨(R u45 Z2334 45),Z6800,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3208,Z7536,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z162,Z3488,Z7786,Z162⟩,⟨Z1161,Z4935,Z1161,Z1161⟩,⟨Z1887,Z6046,Z1887,Z1887⟩,⟨Z2647,Z6966,Z2647,Z2647⟩⟩,⟨⟨Z360,Z3688,Z360,Z360⟩,⟨(R u92 Z1337 92),(R (R Z5119 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2054,Z6392,Z2054,Z2054⟩,⟨(R Z2834 u120 120),(R Z7157 u71 71),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z657 109),Z3883,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1507,(R Z5201 u84 84),Z1507,Z1507⟩,⟨(R u107 Z2237 107),Z6692,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3073,Z7422,Z3073,Z3073⟩⟩,⟨⟨(R Z986 u84 84),(R Z4632 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u32 (R u16 Z1635 16) 32),(R Z5621 u120 120),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R u49 Z2491 49),Z6848,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3260,Z7566,Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39357 ok39357)
