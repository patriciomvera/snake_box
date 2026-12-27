import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37993 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072817) (lf 882782497342357516) (lf 57349)) (node (lf 10551960982613777399830) (lf 7600815242275805528080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 8855392005370522796062) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 950340894631034892) (lf 794719) (lf 794719))) (node (node (lf 40134926016521) (lf 3424567) (lf 1071938082557001748) (lf 40134926016521)) (node (lf 26940786647049) (lf 6198817661073102192664) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 7822230229749414133804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040927463) (lf 950352990869733412) (lf 16040927463) (lf 16040927463))) (node (node (lf 1140973579) (lf 3178869) (lf 1098971775351898154) (lf 1140973579)) (node (lf 7449600049) (lf 9298167903037351002136) (lf 7449600049) (lf 7449600049)) (node (lf 44535388905489) (lf 9298167918430513791028) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590573) (lf 127558314950704) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840614172431630340) (lf 12080021539) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134152566751380) (lf 1135019264605519900) (lf 134152566751380) (lf 134152566751380)) (node (lf 2023641) (lf 9298086866831360507980) (lf 2023641) (lf 2023641)) (node (lf 68727329300565) (lf 8560027915313891016712) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 1597579) (lf 3227913) (lf 8781713105571002810380) (lf 1597579)) (node (lf 1351843) (lf 98965710602256) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 6715425583125804515368) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843409) (lf 1004410478438940684) (lf 1843409) (lf 1843409))) (node (node (lf 110511187435657) (lf 3547567) (lf 7674611236765148987428) (lf 110511187435657)) (node (lf 1044928033423917192) (lf 92369177608216) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939107644646129676) (lf 9371783753541599313964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 128108608430249) (lf 1004396186532397094) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394321764486) (lf 3473791) (lf 134148203724848) (lf 927828394321764486)) (node (lf 3288670225) (lf 1144001175226662940) (lf 3288670225) (lf 3288670225)) (node (lf 132505178595473) (lf 9298086854736732602422) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523735119) (lf 129756532932664) (lf 8523735119) (lf 8523735119))) (node (node (lf 2080579607) (lf 1080980466318344227) (lf 2080579607) (lf 2080579607)) (node (lf 135252212596886) (lf 1135039055815114780) (lf 135252212596886) (lf 135252212596886)) (node (lf 6510288969) (lf 9298239990318203011150) (lf 6510288969) (lf 6510288969)) (node (lf 1103514964915290292) (lf 1044909887320424456) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 882783596853985294) (lf 10000343173)) (node (lf 99517413499013) (lf 9298059812248247402512) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165191) (lf 7527109343968265453608) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 116008006582286) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3375445) (lf 1044925280483213348) (lf 13624254603)) (node (lf 3288703019) (lf 8855247886883911794712) (lf 3288703019) (lf 3288703019)) (node (lf 8707800064226900869260) (lf 8855446056262632734764) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 1099000915765919782) (lf 16846266603) (lf 16846266603))) (node (node (lf 10035389090457605750792) (lf 107214597963804) (lf 1044949469739221048) (lf 10035389090457605750792)) (node (lf 133603213615283) (lf 954857684640038940) (lf 133603213615283) (lf 133603213615283)) (node (lf 1728707) (lf 112162668904506) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 1044951125180874820) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 17046683683) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 6715389548831227346974) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827037) (lf 138553498501216) (lf 1827037) (lf 1827037)) (node (lf 8523833403) (lf 9002650696090946486284) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 11208302727) (lf 3260709) (lf 6567779561946705330196) (lf 11208302727)) (node (lf 1035927981128999074) (lf 139647641436176) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128107132035269) (lf 8855364989270316662824) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1004396185324437524) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 3539297) (lf 8560226090190170095654) (lf 81000834017453136196747268)) (node (lf 130303739125925) (lf 8855337958876459368472) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125297806) (lf 7822320306140008218676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792233005) (lf 1062972119015325738) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 1008906378532012060) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 7600977402648716738632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175194321) (lf 1099008066416705644) (lf 16175194321) (lf 16175194321))) (node (node (lf 1946378251) (lf 927820693310242832) (lf 1946378251) (lf 1946378251)) (node (lf 8389042221) (lf 8264961087021922041886) (lf 8389042221) (lf 8389042221)) (node (lf 6510321749) (lf 122604673695752) (lf 6510321749) (lf 6510321749)) (node (lf 16980599021) (lf 747674507178983436) (lf 16980599021) (lf 16980599021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 1071933684510490636) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 92368640737296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 123155906297886) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 950350790235832332) (lf 1843423) (lf 1843423))) (node (node (lf 79791760605864921497911300) (lf 3211577) (lf 936830091722686484) (lf 79791760605864921497911300)) (node (lf 57727112224777) (lf 6862900447727854010392) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 9297969755648862617644) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 116009483042852) (lf 16040911047) (lf 16040911047))) (node (node (lf 5301739535) (lf 3342709) (lf 97860293378096) (lf 5301739535)) (node (lf 4228210703) (lf 9372026936926361485336) (lf 4228210703) (lf 4228210703)) (node (lf 62128917192777) (lf 139650057355316) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368016167084) (lf 130856849883184) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772796967) (lf 13825064988) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728663) (lf 123158993305676) (lf 1728663) (lf 1728663)) (node (lf 112434676543674628493180980) (lf 7674593206973476683784) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 1089541) (lf 3244301) (lf 738668407435853838) (lf 1089541)) (node (lf 1351717) (lf 8264961079325340647440) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 98967321215016) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876647) (lf 1062972117002059788) (lf 876647) (lf 876647))) (node (node (lf 7379382255801213173892) (lf 3260741) (lf 90163711967268) (lf 7379382255801213173892)) (node (lf 3959791659) (lf 6715389545532692463640) (lf 3959791659) (lf 3959791659)) (node (lf 112713566560397) (lf 109962706092076) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 116009617260582) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 26939175854093) (lf 107212047613968) (lf 1062963868517138480) (lf 26939175854093)) (node (lf 62125695672361) (lf 900812289282998300) (lf 62125695672361) (lf 62125695672361)) (node (lf 132506252353741) (lf 9371900852629469298742) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452495) (lf 134155384815672) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563207) (lf 1135023662652096579) (lf 2080563207) (lf 2080563207)) (node (lf 31339772813353) (lf 1144052852273938460) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368585) (lf 8855446078252865290324) (lf 14564368585) (lf 14564368585)) (node (lf 8523800691) (lf 8707800026287440527368) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 1098956382188994574) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 112159850332176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 40136939708425) (lf 102265856147496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 116008006696974) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3539285) (lf 1062939679261179940) (lf 11476885643)) (node (lf 3020251149) (lf 7822239225953552613400) (lf 3020251149) (lf 3020251149)) (node (lf 61028197556239) (lf 138550008840236) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040943819) (lf 1004400584847409194) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059469) (lf 123158389325852) (lf 1071971067906097214) (lf 114908697059469)) (node (lf 133603213598867) (lf 819754091852234780) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610133) (lf 8265096210403906191418) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722499121) (lf 1062965524495695952) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560988180) (lf 684626310076760080) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 137451504287914) (lf 8264916051025648255006) (lf 137451504287914) (lf 137451504287914)) (node (lf 1810587) (lf 9372081028500401651824) (lf 1810587) (lf 1810587)) (node (lf 16980598971) (lf 666609714423037964) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355835527) (lf 3522857) (lf 747678905225494548) (lf 13355835527)) (node (lf 1384489) (lf 774702701744455704) (lf 1384489) (lf 1384489)) (node (lf 128106595131529) (lf 116559507521576) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 122605479067668) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 3228009) (lf 93462649503786) (lf 112711552835723)) (node (lf 129753983303844) (lf 112160387203096) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535523156041) (lf 8855355988668131672116) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623227781164) (lf 1099000916034355242) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1220629) (lf 878301994438541356) (lf 1220629) (lf 1220629)) (node (lf 3825639445) (lf 1080966172666970140) (lf 3825639445) (lf 3825639445)) (node (lf 9003002017000365523092) (lf 8855365006862502707272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145169) (lf 630578717843881992) (lf 16175145169) (lf 16175145169))) (node (node (lf 3959676955) (lf 1134986279256293392) (lf 3959676955) (lf 3959676955)) (node (lf 1423205655862738988) (lf 8264979101420431556638) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 6241820749) (lf 122604673810440) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 765688905688498188) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 9002812825677532119052) (lf 1335429)) (node (lf 1253521) (lf 7379472327789397770256) (lf 1253521) (lf 1253521)) (node (lf 46734412128261) (lf 9372026940224896368670) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 116007872364556) (lf 1843297) (lf 1843297))) (node (node (lf 92919001325703) (lf 3326265) (lf 1098959680723943444) (lf 92919001325703)) (node (lf 57728185999369) (lf 86871619387416) (lf 57728185999369) (lf 57728185999369)) (node (lf 42336231399437) (lf 7600878308063751618604) (lf 42336231399437) (lf 42336231399437)) (node (lf 9076870068535266164902) (lf 1004417077119418404) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431687) (lf 3219847) (lf 4161208368) (lf 113809185431687)) (node (lf 7449600039) (lf 756691601501437980) (lf 7449600039) (lf 7449600039)) (node (lf 114912858317001) (lf 9297996782744185028662) (lf 114912858317001) (lf 114912858317001)) (node (lf 9298240007367613317292) (lf 116010422616114) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136283269) (lf 1135014320964337722) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 14227767324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023623) (lf 139651667968076) (lf 2023623) (lf 2023623)) (node (lf 134706483601589) (lf 8707628889501600137224) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 4630585349) (lf 3522833) (lf 747675607227482126) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 8264979093723850162192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 7379517376979811090472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 950340894765252622) (lf 1892581) (lf 1892581))) (node (node (lf 7379454317793767399556) (lf 3260743) (lf 1044925280483147812) (lf 7379454317793767399556)) (node (lf 129205167022219) (lf 8855211858086892765208) (lf 129205167022219) (lf 129205167022219)) (node (lf 114912724033677) (lf 112161729380396) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 950373881725190182) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 44533509398543) (lf 1135014318145765392) (lf 1099005860212703280) (lf 44533509398543)) (node (lf 1466419) (lf 1008898681950502940) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 131953610063926) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1144046262788374734) (lf 127557509644350) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10268893319) (lf 15033983072) (lf 10268893319) (lf 10268893319)) (node (lf 11511025036863824265240) (lf 7379454321087469649950) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761931) (lf 131955623329876) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 6124958620587021942796) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221798021) (lf 3408159) (lf 8707800029585975410702) (lf 13221798021)) (node (lf 3691323431) (lf 113259361976336) (lf 3691323431) (lf 3691323431)) (node (lf 57729796874249) (lf 8265042157312772997160) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 1044951121556996110) (lf 7315726437) (lf 7315726437))) (node (node (lf 15944059559947) (lf 3391835) (lf 8707908128071660404772) (lf 15944059559947)) (node (lf 3288702989) (lf 9371765728147973521432) (lf 3288702989) (lf 3288702989)) (node (lf 100949364644900102929432590) (lf 100067638165556) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224444023324234301610) (lf 122606955511850) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697043081) (lf 1597468) (lf 1099009158747635774) (lf 114908697043081)) (node (lf 8929061900174174208146) (lf 1080962874132037660) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632852) (lf 9371900854828492554298) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 1062977069569114216) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268893321) (lf 9297843639466133225488) (lf 10268893321) (lf 10268893321)) (node (lf 1126002723126591642) (lf 6862999530218191224862) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1728715) (lf 1004380791356112904) (lf 1728715) (lf 1728715)) (node (lf 16846315707) (lf 738667307924226060) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122313) (lf 3211569) (lf 8707628896098669903892) (lf 1122313)) (node (lf 57727112241189) (lf 918817891967795224) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 9298167911833444024360) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 950373880517230612) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3244397) (lf 1062942977795948586) (lf 112711552835717)) (node (lf 3288686631) (lf 113259898847256) (lf 3288686631) (lf 3288686631)) (node (lf 53331750412361) (lf 7822347327737772490804) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639725) (lf 14965735472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 15944596496389) (lf 11544059948) (lf 15944596496389) (lf 15944596496389)) (node (lf 7852171301) (lf 927851479636181020) (lf 7852171301) (lf 7852171301)) (node (lf 778263) (lf 123158724870216) (lf 778263) (lf 778263)) (node (lf 16846332147) (lf 7674485120582419595272) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627475) (lf 6715326490739862650896) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 7600959365160463040542) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241755165) (lf 1044951121154342920) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544365527102) (lf 7231889365801174908940) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1071933684510605324) (lf 1335431)) (node (lf 303139) (lf 6715425569931664982032) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 7822194198753371848744) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457348688) (lf 122604942196748) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110510650499205) (lf 3244349) (lf 747687701855387684) (lf 110510650499205)) (node (lf 128104447402121) (lf 6715371531134182948888) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 7600896322462261133356) (lf 59928551661581) (lf 59928551661581)) (node (lf 108807456308923179341512744) (lf 1062972118612672548) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 711647915559436422) (lf 3506557) (lf 134148203675696) (lf 711647915559436422)) (node (lf 11142328850567661928462) (lf 927828389891653660) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 123709085573321) (lf 9298077847537477845046) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523751535) (lf 14965784632) (lf 8523751535) (lf 8523751535))) (node (node (lf 954862087049461892) (lf 13691805772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 93696104730988573316399126) (lf 15033171996) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 8855446074954330406990) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 1044909887320358920) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 2483200005) (lf 3178773) (lf 8781415869095107444750) (lf 2483200005)) (node (lf 95119098552453) (lf 7527172381168909221904) (lf 95119098552453) (lf 95119098552453)) (node (lf 13893181639) (lf 8264961092519480180776) (lf 13893181639) (lf 13893181639)) (node (lf 1876131) (lf 950350790370050062) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3457357) (lf 801730897383931940) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 7379508360984463310872) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 8265096202707324796972) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1062972118746890278) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 1135014318682636312) (lf 97860696080434) (lf 44533509398537)) (node (lf 102816619602099) (lf 1144006672784883740) (lf 102816619602099) (lf 102816619602099)) (node (lf 8855446076609772716176) (lf 109963645616186) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946281) (lf 130856849883198) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 1135039060579942512) (lf 10671546503) (lf 10671546503)) (node (lf 4228341811) (lf 92369580261406) (lf 4228341811) (lf 4228341811)) (node (lf 1007691) (lf 139652204838996) (lf 1007691) (lf 1007691)) (node (lf 1144050111280365750) (lf 7231763265011608305676) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 8781713106670514438158) (lf 2617319431)) (node (lf 127005875314855) (lf 123154966773776) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 8265060171711282511912) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 1071979316391034894) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3440993) (lf 91263626248230) (lf 42334217707533)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (node (lf 131405532717199) (lf 8855274923874838855732) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727060930637) (lf 1004417077522071594) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3422724115) (lf 10603487262) (lf 8781713156148537688168) (lf 3422724115)) (node (lf 31339638579237) (lf 837769590141796380) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771093) (lf 131953878499386) (lf 134704738771093) (lf 134704738771093)) (node (lf 16175194349) (lf 1099005866588143720) (lf 16175194349) (lf 16175194349))) (node (node (lf 972861642219094152) (lf 774698303697944592) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3959791645) (lf 9297969747952281223198) (lf 3959791645) (lf 3959791645)) (node (lf 1663131) (lf 1004393985495842824) (lf 1663131) (lf 1663131)) (node (lf 8389615733) (lf 8560027917512914272268) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 13745036271621) (lf 3162419) (lf 81368021598228) (lf 13745036271621)) (node (lf 31338833174537) (lf 1080947480969052184) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443753096) (lf 139649252048936) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 1071972719723921428) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891648401546) (lf 3285391) (lf 9002812842170206535722) (lf 918828891648401546)) (node (lf 4228259879) (lf 116558433779736) (lf 4228259879) (lf 4228259879)) (node (lf 53331750412305) (lf 116560312827956) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091597) (lf 122608700391472) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 46732801155093) (lf 1144008871808172067) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 1144024264971190300) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 139651399532616) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9224480056519836713138) (lf 6125057697579801018376) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946329101) (lf 9371657637358869921808) (lf 1946329101) (lf 1946329101)) (node (lf 4228309023) (lf 8265069173412979130398) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 1071972718918615048) (lf 14832804045) (lf 14832804045)) (node (lf 2089213) (lf 9002776796880513089548) (lf 2089213) (lf 2089213)))))) (node (node (node (node (node (lf 90117) (lf 2072801) (lf 936825693676109836) (lf 90117)) (node (lf 10551960982613777399822) (lf 7822176171160722800656) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 116558836432926) (lf 565315) (lf 565315)) (node (lf 778319) (lf 1004384090159480844) (lf 778319) (lf 778319))) (node (node (lf 40134926082057) (lf 3506487) (lf 1098959680723877908) (lf 40134926082057)) (node (lf 57727649128485) (lf 6346391613663047041048) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 8264952087519248678956) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 1004396186398179364) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973575) (lf 3195253) (lf 8707908131370195288106) (lf 1140973575)) (node (lf 7449485327) (lf 9371954879332323426328) (lf 7449485327) (lf 7449485327)) (node (lf 62128917192781) (lf 131953475846196) (lf 62128917192781) (lf 62128917192781)) (node (lf 130307497500845) (lf 129756532932656) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 83418980840616371656237060) (lf 12080930868) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134152566636692) (lf 1144026463994478620) (lf 134152566636692) (lf 134152566636692)) (node (lf 1777815) (lf 116561923440716) (lf 1777815) (lf 1777815)) (node (lf 68727329169461) (lf 8707601867903835865096) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335443) (lf 3293449) (lf 9003074034455920082956) (lf 1335443)) (node (lf 1368227) (lf 9297969740255699828752) (lf 1368227) (lf 1368227)) (node (lf 125908377247941) (lf 6862999535715749363752) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 1004417075508805644) (lf 843877) (lf 843877))) (node (node (lf 110512261177481) (lf 3178821) (lf 8560054952304818077732) (lf 110512261177481)) (node (lf 127554691580040) (lf 9297915701458217795608) (lf 127554691580040) (lf 127554691580040)) (node (lf 100344827939109294114897932) (lf 7527172396562072010796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388489) (lf 116009617195046) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394254614662) (lf 3506559) (lf 1044942872669356080) (lf 927828394254614662)) (node (lf 7583703081) (lf 810740295393411100) (lf 7583703081) (lf 7583703081)) (node (lf 123709085556937) (lf 9371873831031705026614) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192090831) (lf 130856044576824) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1677910023) (lf 1080980466318344259) (lf 1677910023) (lf 1677910023)) (node (lf 1107986125593821334) (lf 1144046255204073500) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288921) (lf 138552290541646) (lf 6510288921) (lf 6510288921)) (node (lf 9298262528114529304756) (lf 936823494652968968) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 936826793187737614) (lf 11074084997)) (node (lf 125906229502117) (lf 7600977371862391160848) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503777927) (lf 7600896320263237877800) (lf 15503777927) (lf 15503777927)) (node (lf 1990891) (lf 122605076348942) (lf 1990891) (lf 1990891))) (node (node (lf 10403045515) (lf 3391829) (lf 1062939679261130788) (lf 10403045515)) (node (lf 26941055131661) (lf 98966247473176) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 123156845821996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 116009885630506) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389090457605734408) (lf 102265520603164) (lf 1062963868517138488) (lf 10035389090457605734408)) (node (lf 102816619585683) (lf 1080958476085461020) (lf 102816619585683) (lf 102816619585683)) (node (lf 1990867) (lf 9371864826031473524794) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 1062965523690389572) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759285257) (lf 17046986878) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816351084699) (lf 6862963501421172195358) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810643) (lf 139653010145376) (lf 1810643) (lf 1810643)) (node (lf 17114833147) (lf 6272559594774731063308) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 738671706507608084) (lf 13355786375)) (node (lf 1035920284480454790) (lf 9372080975723843518480) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455598217) (lf 113260972589096) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 116008409235476) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098436) (lf 3162467) (lf 8781713119864653971494) (lf 81000834017453136398098436)) (node (lf 130303739125901) (lf 109961363914776) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125265038) (lf 8855337974269622157364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 1071972721200316458) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12013723795) (lf 878301994170105896) (lf 12013723795) (lf 12013723795)) (node (lf 7852171315) (lf 12214255644) (lf 7852171315) (lf 7852171315)) (node (lf 8117540287063797563540) (lf 8265060189303468556360) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177961) (lf 1099009165123027054) (lf 16175177961) (lf 16175177961))) (node (node (lf 3959660571) (lf 1008885487810871312) (lf 3959660571) (lf 3959660571)) (node (lf 8389042205) (lf 100066161770526) (lf 8389042205) (lf 8389042205)) (node (lf 6510321741) (lf 116007603994632) (lf 6510321741) (lf 6510321741)) (node (lf 16980549869) (lf 6567788564747913576460) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1098955282677366796) (lf 1106053)) (node (lf 1302681) (lf 9297915697060171284496) (lf 1302681) (lf 1302681)) (node (lf 1663171) (lf 9298167906335885885470) (lf 1663171) (lf 1663171)) (node (lf 1827023) (lf 1004393985764278284) (lf 1827023) (lf 1827023))) (node (node (lf 79791760605869319544422404) (lf 3227961) (lf 1044916484390191124) (lf 79791760605869319544422404)) (node (lf 31339370061833) (lf 7822131139562495524888) (lf 31339370061833) (lf 31339370061833)) (node (lf 13893197963) (lf 9371756731943835041836) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 122606552809508) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789794823) (lf 3252619) (lf 97860696031280) (lf 43432789794823)) (node (lf 7449600043) (lf 138548666662936) (lf 7449600043) (lf 7449600043)) (node (lf 53331750363153) (lf 9372080995515052818484) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855504637150434525356) (lf 134154579509296) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 99516071190661) (lf 1008913531397734458) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930791) (lf 1135020364117164060) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827015) (lf 9298167931624653324364) (lf 1827015) (lf 1827015)) (node (lf 13724936101521842143284) (lf 8560036922513145774088) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 872488965) (lf 3293453) (lf 7674584203072756809742) (lf 872488965)) (node (lf 29140078370853) (lf 100065222246416) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 9297969753449839362088) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942183) (lf 1071979316256817164) (lf 942183) (lf 942183))) (node (node (lf 7379454313395251101828) (lf 3293509) (lf 90164114620452) (lf 7379454313395251101828)) (node (lf 90068884532266470469812234) (lf 7527046284777389129752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130305886871693) (lf 7600977387255553949740) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110461640) (lf 122606687027238) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898509) (lf 756683904920084496) (lf 1071971067906097200) (lf 44531361898509)) (node (lf 62125695672337) (lf 918826688060915740) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178579089) (lf 123157516910646) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017742) (lf 116011630624830) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691241495) (lf 1135023667417153620) (lf 3691241495) (lf 3691241495)) (node (lf 31339772813337) (lf 6641584558137745408030) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 123159530176596) (lf 14564368537) (lf 14564368537)) (node (lf 8523800679) (lf 8781587002582412951560) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 1062927584633274382) (lf 13221601413)) (node (lf 8412526037914533249156) (lf 9298077826646756917264) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874309) (lf 9371783751342576058408) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 122605076463630) (lf 1990819) (lf 1990819))) (node (node (lf 13624500363) (lf 3359063) (lf 1071946878650138660) (lf 13624500363)) (node (lf 7315234859) (lf 8264961083723387158552) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644900102929465414) (lf 139649520484396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943787) (lf 116009885696042) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956873) (lf 286748) (lf 1062977062656868414) (lf 9731956873)) (node (lf 6863008549520194945170) (lf 837768490630152220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135043605) (lf 8855392020763685584954) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 1062972121565462608) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573028832560988168) (lf 6641512492847125954576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 137451504287898) (lf 94568603549726) (lf 137451504287898) (lf 137451504287898)) (node (lf 1827019) (lf 139654889193596) (lf 1827019) (lf 1827019)) (node (lf 17114816755) (lf 8707529812508821061644) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 11208417415) (lf 3162411) (lf 765693303735009300) (lf 11208417415)) (node (lf 26940786663461) (lf 810731499300290584) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668971721) (lf 9298113868637915480104) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 116008409350164) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3342697) (lf 882798990016774186) (lf 95117487743109)) (node (lf 129753983303820) (lf 9298077831044803428376) (lf 129753983303820) (lf 129753983303820)) (node (lf 53331750412365) (lf 112162266251316) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 116010422517808) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 15944596496403) (lf 918841537910636588) (lf 15944596496403) (lf 15944596496403)) (node (lf 7852204085) (lf 12482723868) (lf 7852204085) (lf 7852204085)) (node (lf 729159) (lf 113263120072776) (lf 729159) (lf 729159)) (node (lf 1085498367919587536) (lf 7674476113383164837896) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579283) (lf 1143993478645252112) (lf 10671579283) (lf 10671579283)) (node (lf 1423205655460020252) (lf 102265185058846) (lf 1423205655460020252) (lf 1423205655460020252)) (node (lf 8389369941) (lf 950367282642059272) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 6567806579146423091212) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 1062926485121597452) (lf 1597573)) (node (lf 1843353) (lf 7600833256674315042832) (lf 1843353) (lf 1843353)) (node (lf 97926681079912863791333380) (lf 138549069316126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 122604942131212) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370119) (lf 3359035) (lf 1098959680723992596) (lf 110511187370119)) (node (lf 89464347826477860678582280) (lf 9297870665461944008728) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59928820162629) (lf 7822239236948668891180) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1044951123033391140) (lf 1908841) (lf 1908841))) (node (node (lf 113810124972175) (lf 3375485) (lf 114354578456624) (lf 113810124972175)) (node (lf 7449403407) (lf 774706000279355420) (lf 7449403407) (lf 7449403407)) (node (lf 123709085573325) (lf 9371783759039157452854) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 122607492382770) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 13423370312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 1135023662652096540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 9372081008709192351820) (lf 1630359) (lf 1630359)) (node (lf 139104664461525) (lf 74770549178376) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409392645) (lf 3358995) (lf 8707610878401625505806) (lf 1409392645)) (node (lf 88255274414891845003001860) (lf 102264245534736) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 7527091329569755938856) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1004384090293698574) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3424585) (lf 1062939679261065252) (lf 1138699)) (node (lf 837764100167843978) (lf 94568200896536) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306960662733) (lf 7822347323339725979692) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080992019110232232) (lf 1044951123167608870) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 26939175837705) (lf 878304192119652376) (lf 1071986461069115440) (lf 26939175837705)) (node (lf 92484965266054652776169490) (lf 1080956277062172700) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8265082710607389065360) (lf 138550679928886) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1144046262788341966) (lf 127558314950718) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 12282175639) (lf 1135030264486920288) (lf 12282175639) (lf 12282175639)) (node (lf 1405154423445291048) (lf 7527028273677414498334) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1007709) (lf 9298239993616737894484) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 6272532573176966791180) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7231862348606289805445) (lf 3440927) (lf 8781587005880947834894) (lf 7231862348606289805445)) (node (lf 3691307015) (lf 9298086833846011674640) (lf 3691307015) (lf 3691307015)) (node (lf 99135754527527676485877768) (lf 8855337967672552390696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 1044957718626762766) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559941) (lf 3318163) (lf 9003074047650059616292) (lf 15944059559941)) (node (lf 7315267629) (lf 7527109335172172431384) (lf 7315267629) (lf 7315267629)) (node (lf 131405666967751) (lf 9371765743541136310324) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 950367284923760682) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 138551552344092) (lf 8707908152260916215888) (lf 14026940557)) (node (lf 8929061901273685835922) (lf 12080021532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134705007239381) (lf 123157785346106) (lf 134705007239381) (lf 134705007239381)) (node (lf 13577312605488242360368) (lf 1062977070374420584) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876937) (lf 9371630615761105649680) (lf 10268876937) (lf 10268876937)) (node (lf 3959857197) (lf 7822230222052832739358) (lf 3959857197) (lf 3959857197)) (node (lf 2056403) (lf 950340894362599432) (lf 2056403) (lf 2056403)) (node (lf 16846250171) (lf 738667308461096972) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13745036271623) (lf 3244337) (lf 9002776801278559600660) (lf 13745036271623)) (node (lf 31339370061863) (lf 927825091356753944) (lf 31339370061863) (lf 31339370061863)) (node (lf 8560226109437932765320) (lf 9371954888128416448552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 1044951121959649300) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3260781) (lf 1071950177184907306) (lf 774698310208405636)) (node (lf 4228259883) (lf 9298086838244058185752) (lf 4228259883) (lf 4228259883)) (node (lf 62127843434569) (lf 113261777895476) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307900154029) (lf 14160478256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004497941) (lf 11543273516) (lf 29139004497941) (lf 29139004497941)) (node (lf 7852171285) (lf 1008916274136809500) (lf 7852171285) (lf 7852171285)) (node (lf 974919) (lf 9298167929425630068808) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 8707502788712033533960) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627467) (lf 6862900443329807499280) (lf 12550627467) (lf 12550627467)) (node (lf 4228341791) (lf 109961766567966) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 1044957718224109576) (lf 8389369885) (lf 8389369885)) (node (lf 14093884494345342271550) (lf 8560054939110678544396) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 8707745985290935238668) (lf 1597575)) (node (lf 319523) (lf 6862999522521609830416) (lf 319523) (lf 319523)) (node (lf 125907840344261) (lf 8855211866882985787432) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457315920) (lf 116007872479244) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92919001325701) (lf 3277117) (lf 8560036937906308562980) (lf 92919001325701)) (node (lf 128104447385737) (lf 6862945483724127797272) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 7822257251347178405932) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 1071972720797663268) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7600770206283894702214) (lf 3359103) (lf 127550328651824) (lf 7600770206283894702214)) (node (lf 3288703017) (lf 1008893184392282140) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595529) (lf 9371864823832450269238) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211023) (lf 116011630624824) (lf 7584211023) (lf 7584211023))) (node (node (lf 954862087250813060) (lf 1135019269370642508) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 135801968418983) (lf 1135030259721961500) (lf 135801968418983) (lf 135801968418983)) (node (lf 6510288981) (lf 123159127523406) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513980628) (lf 1062924286098276360) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630683653) (lf 3227925) (lf 9002776797980024717326) (lf 4630683653)) (node (lf 125905692598437) (lf 8265042144118633463824) (lf 125905692598437) (lf 125905692598437)) (node (lf 15503794375) (lf 100066832859176) (lf 15503794375) (lf 15503794375)) (node (lf 1925351) (lf 1004393985898496014) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3359055) (lf 8781451909986754379812) (lf 9597722763)) (node (lf 1053944578863022218) (lf 7527082313574408159256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130306960629901) (lf 8855392013067104190508) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315742763) (lf 1071972720931880998) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035244958226898321416) (lf 1144021517937393688) (lf 1062947375842525234) (lf 10035244958226898321416)) (node (lf 100617462112403) (lf 810742494416699420) (lf 100617462112403) (lf 100617462112403)) (node (lf 696403) (lf 9298059835337991585850) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 134154579509310) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282224791) (lf 16912449571) (lf 12282224791) (lf 12282224791)) (node (lf 4228341803) (lf 9297915704756752678942) (lf 4228341803) (lf 4228341803)) (node (lf 614427) (lf 9372081013107238862932) (lf 614427) (lf 614427)) (node (lf 2056315) (lf 7674485122781442850828) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 9003083042754686468110) (lf 4764803079)) (node (lf 127004935774343) (lf 9298167898639304491024) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035271) (lf 112161460944936) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 950349691261059092) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3473761) (lf 1044926379994775590) (lf 42334217805837)) (node (lf 59926403915789) (lf 9297996766251510611992) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 102266661453876) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727060930605) (lf 1044951123436044330) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82814444134824463330082835) (lf 10940039198) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339638579221) (lf 918834384642424860) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510330671253) (lf 9372026955618059157562) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192107217) (lf 1071986467847127148) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 810727101253779472) (lf 1269787) (lf 1269787)) (node (lf 8389091373) (lf 6863008537417445982238) (lf 8389091373) (lf 8389091373)) (node (lf 2056347) (lf 950352988990685192) (lf 2056347) (lf 2056347)) (node (lf 8389566573) (lf 8707601870102859120652) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 40133852209157) (lf 3227955) (lf 936830091722620948) (lf 40133852209157)) (node (lf 57728185999399) (lf 10200776728) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663051) (lf 9372080988917983051816) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1098994317488193556) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3375473) (lf 1062942977796014122) (lf 918828891447050372)) (node (lf 3288653839) (lf 9298113859841822457880) (lf 3288653839) (lf 3288653839)) (node (lf 62127843434513) (lf 9298113875234985246772) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091565) (lf 116012436029488) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190509573) (lf 918841538447507508) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322458773) (lf 1008918473160097820) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 8265069198701746569292) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 6272631650169745866760) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 6641584550441164013584) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523341879) (lf 113260301500446) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 1071979315988381704) (lf 16980353237) (lf 16980353237)) (node (lf 2089201) (lf 801717702841729036) (lf 2089201) (lf 2089201)))))) (node (node (node (node (node (lf 155653) (lf 1974497) (lf 1044912086343614476) (lf 155653)) (node (lf 10551960982613777367054) (lf 8264898028930557345808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 581699) (lf 9298113863140357341214) (lf 581699) (lf 581699)) (node (lf 1040479) (lf 950349690724188172) (lf 1040479) (lf 1040479))) (node (node (lf 79790579942186610048679940) (lf 3522871) (lf 801722101290909716) (lf 79790579942186610048679940)) (node (lf 31338833158153) (lf 6641539518842936737816) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 8855247897879028072492) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 116009482977316) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080514063) (lf 3228021) (lf 9003074050948594499626) (lf 2080514063)) (node (lf 2886000655) (lf 131951596797976) (lf 2886000655) (lf 2886000655)) (node (lf 53331750395921) (lf 9298239976024551850036) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127393965) (lf 129757338239024) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 1008919572671741980) (lf 1499191) (lf 1499191)) (node (lf 1728711) (lf 9298113888429124780108) (lf 1728711) (lf 1728711)) (node (lf 64328208916533) (lf 747672308155727880) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1597587) (lf 3326217) (lf 6272559595874242691086) (lf 1597587)) (node (lf 1400995) (lf 9371756716550672252944) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 8264952085320225423400) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 1044957718492545036) (lf 876645) (lf 876645))) (node (node (lf 110512261243017) (lf 3195205) (lf 8707628904894762926116) (lf 110512261243017)) (node (lf 127554691563656) (lf 9371702677753190219800) (lf 127554691563656) (lf 127554691563656)) (node (lf 130306155323595) (lf 7600959372857044434988) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388457) (lf 122606686961702) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1187857) (lf 3539327) (lf 1062957271447273520) (lf 1187857)) (node (lf 7583703057) (lf 819747494782369820) (lf 7583703057) (lf 7583703057)) (node (lf 132505178579145) (lf 116560447045686) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 130856849883192) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3691192343) (lf 14228676692) (lf 3691192343) (lf 3691192343)) (node (lf 135252212498582) (lf 16912449564) (lf 135252212498582) (lf 135252212498582)) (node (lf 5973286937) (lf 139651802185806) (lf 5973286937) (lf 5973286937)) (node (lf 1135041811574325428) (lf 7674728314962298044424) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 1062927584633159694) (lf 13221568645)) (node (lf 6641602578041397330052) (lf 8265060158517142978576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486430125394151096454) (lf 8264979106917989695528) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 116008006647822) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3424597) (lf 1071946878650089508) (lf 11476787339)) (node (lf 59926672416811) (lf 9297969744653746339864) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 9371954890327439704108) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 122606955397162) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 107214866432028) (lf 1062977062656868408) (lf 79724190736521)) (node (lf 133603213631667) (lf 11543085084) (lf 133603213631667) (lf 133603213631667)) (node (lf 1728659) (lf 113262180548666) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 1062972120760156228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10330428896601853558792) (lf 17046683715) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 7527046288075924013086) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 138554572243056) (lf 1810635) (lf 1810635)) (node (lf 16980599027) (lf 666609713886167052) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 10134610055) (lf 3326245) (lf 8707601874500905631764) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 711652306021744664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107668906181) (lf 9298086847040151207976) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 122605479002132) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3309923) (lf 801734195516145706) (lf 95117487743115)) (node (lf 130303739076749) (lf 7600977376260437671960) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 109963242962996) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 1071979318270083114) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013756563) (lf 11274616867) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 1135007169977434140) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 8855355999663247949896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856721) (lf 5239505895649074839560) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080595987) (lf 1080943082922541072) (lf 2080595987) (lf 2080595987)) (node (lf 8388976669) (lf 9371765731446508404766) (lf 8388976669) (lf 8388976669)) (node (lf 8389402717) (lf 122604673761288) (lf 8389402717) (lf 8389402717)) (node (lf 16980549853) (lf 8707610877302113878028) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1138821) (lf 3227907) (lf 801717703244398604) (lf 1138821)) (node (lf 1302673) (lf 6641602564839673528336) (lf 1302673) (lf 1302673)) (node (lf 1613893) (lf 9371954882630858309662) (lf 1613893) (lf 1613893)) (node (lf 2089183) (lf 950352989259120652) (lf 2089183) (lf 2089183))) (node (node (lf 92918464454791) (lf 3277113) (lf 1062930883168108564) (lf 92918464454791)) (node (lf 57728186064937) (lf 8264852997332330070040) (lf 57728186064937) (lf 57728186064937)) (node (lf 8634004080183119200394) (lf 6863008545114027376684) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 116009483092004) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301854223) (lf 3449251) (lf 1062947375842476080) (lf 5301854223)) (node (lf 7449436175) (lf 139648178307096) (lf 7449436175) (lf 7449436175)) (node (lf 62127843385361) (lf 8264979114614571089974) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007368015970476) (lf 134155384815664) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117108257235077) (lf 12483584058) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307680295) (lf 1144027563506122780) (lf 34638307680295) (lf 34638307680295)) (node (lf 2023647) (lf 131955086458956) (lf 2023647) (lf 2023647)) (node (lf 139104664576213) (lf 765686706665242632) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1409359877) (lf 3375377) (lf 8781388847497343172622) (lf 1409359877)) (node (lf 88253503491431971867082756) (lf 9297978747454954586128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 9371756729744811786280) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942187) (lf 1098994316951322636) (lf 942187) (lf 942187))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 882795691481890852) (lf 7379454317793297612932)) (node (lf 102815948431499) (lf 7822194189957278826520) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510062301381) (lf 8265060173910305767468) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080992019110461608) (lf 122606687076390) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 26939175854089) (lf 10939924496) (lf 1062977062656868400) (lf 26939175854089)) (node (lf 62125695639569) (lf 927833887449874460) (lf 62125695639569) (lf 62125695639569)) (node (lf 132506252353737) (lf 9298167919530025418806) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 116012436029502) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10268893331) (lf 1144030866671910996) (lf 10268893331) (lf 10268893331)) (node (lf 31339772715033) (lf 6715371534432717832222) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272265) (lf 9298167936022699835476) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 9002947931467330224136) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074183301) (lf 3522845) (lf 1071934784022233102) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 8265069165716397735952) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 7527172394363048755240) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 950373880114577422) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 8707745998485074772004) (lf 7453250302387237781643)) (node (lf 3288703013) (lf 100065759117336) (lf 3288703013) (lf 3288703013)) (node (lf 100948774286038799349235726) (lf 6863008549512073887796) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846250155) (lf 122606955462698) (lf 16846250155) (lf 16846250155))) (node (node (lf 14026940559) (lf 1335324) (lf 1071984262045827134) (lf 14026940559)) (node (lf 8929061901273753084066) (lf 918833285130780700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762974726248130400632900) (lf 116560715481146) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 1071972723750453328) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560971784) (lf 6862873421732043227152) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 137451504222362) (lf 9371720695450234617886) (lf 137451504222362) (lf 137451504222362)) (node (lf 2056415) (lf 1004379691844468744) (lf 2056415) (lf 2056415)) (node (lf 17114816747) (lf 9002677717688710758412) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13356032135) (lf 3244331) (lf 6567806583544469602324) (lf 13356032135)) (node (lf 31338833174565) (lf 819738698689249304) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 8855446054063609479208) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 122605479116820) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 3178861) (lf 936842186350526506) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 8265069170114444247064) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843434573) (lf 9298077846437966217268) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873069) (lf 122607492284464) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 29138736029715) (lf 1080971124496269356) (lf 29138736029715) (lf 29138736029715)) (node (lf 64325255864341) (lf 1135009369000722460) (lf 64325255864341) (lf 64325255864341)) (node (lf 974937) (lf 116561655005256) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 8707493781512778776584) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579275) (lf 6198817656675055681552) (lf 10671579275) (lf 10671579275)) (node (lf 4228341815) (lf 9297996769550045495326) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 950373879711924232) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529118) (lf 765688906225369100) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1098955282677432332) (lf 1138823)) (node (lf 1843345) (lf 8264916043329066860560) (lf 1843345) (lf 1843345)) (node (lf 97926681115941660810297348) (lf 139648580960286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 1004400582834143244) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110512261111943) (lf 3178813) (lf 9002947938064399990804) (lf 110512261111943)) (node (lf 92919941079177) (lf 9371657641756916432920) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388872717) (lf 100067101294636) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 1044957720103157796) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955787) (lf 3391869) (lf 127550328602672) (lf 113810124955787)) (node (lf 7449600015) (lf 810734797835190300) (lf 7449600015) (lf 7449600015)) (node (lf 132505178595533) (lf 109963377180726) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574827) (lf 1062965522482430002) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 954846693886673028) (lf 1135017070347386952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104703966975552176150) (lf 1144030862041055260) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023575) (lf 116562057658446) (lf 2023575) (lf 2023575)) (node (lf 139104664461493) (lf 74770951831560) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483134469) (lf 3391763) (lf 765690005200125966) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 9297996761853464100880) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302198343) (lf 7600878305864728363048) (lf 5302198343) (lf 5302198343)) (node (lf 1990885) (lf 950349690858405902) (lf 1990885) (lf 1990885))) (node (node (lf 1006739467) (lf 3342667) (lf 1071946878650023972) (lf 1006739467)) (node (lf 1053944578930204834) (lf 9371720692151699734552) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306155323533) (lf 8265069181109560524844) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992018976014504) (lf 1044957720237375526) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 44531361882121) (lf 1080971123154092056) (lf 1099008059235991600) (lf 44531361882121)) (node (lf 92487031319406406334308386) (lf 11274616860) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8855446076609906966672) (lf 139650191573046) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1144045712696983758) (lf 129757338239038) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10671546515) (lf 1144037463741677664) (lf 10671546515) (lf 10671546515)) (node (lf 1405154423310975000) (lf 7600815249972386922526) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 761883) (lf 9372026969911710318676) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 639588116121894924) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1105927) (lf 3473695) (lf 9002947934765865107470) (lf 1105927)) (node (lf 88859811120682653817520134) (lf 116557896908816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 109962437656616) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258181) (lf 1062965520066510862) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3375457) (lf 765703199339659302) (lf 24740957921293)) (node (lf 59926672416781) (lf 8264979098121896673304) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967695) (lf 7379535397975390371892) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722712141) (lf 1004410480452206634) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 14026940553) (lf 139651063988252) (lf 8781695128555888640080) (lf 14026940553)) (node (lf 1482805) (lf 1135006070465789980) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 9298167921729048674362) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577312604388730732592) (lf 1071984268823871592) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14563877013) (lf 711647907975233552) (lf 14563877013) (lf 14563877013)) (node (lf 3959857181) (lf 8264952079822667284510) (lf 3959857181) (lf 3959857181)) (node (lf 1728667) (lf 1004392885984198664) (lf 1728667) (lf 1728667)) (node (lf 9372081034555501134010) (lf 738667308863750156) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 22541666164743) (lf 3260721) (lf 801722100888240148) (lf 22541666164743)) (node (lf 26940786663433) (lf 954846689523630104) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262138234951729288) (lf 131952670539816) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 1062965520469164052) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 3309933) (lf 1098971775351783466) (lf 918813498284261508)) (node (lf 3288686607) (lf 8265096191712208519192) (lf 3288686607) (lf 3288686607)) (node (lf 44535523123217) (lf 9298086853637220974644) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823949) (lf 14965784624) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46731190542357) (lf 13087637548) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 13422362652) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 131954818023496) (lf 581655) (lf 581655)) (node (lf 16577880243) (lf 8781289765007005958152) (lf 16577880243) (lf 16577880243))) (node (node (lf 837756402512576650) (lf 86871082516496) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341883) (lf 112160789856286) (lf 8523341883) (lf 8523341883)) (node (lf 15101305045) (lf 1062965519663857672) (lf 15101305045) (lf 15101305045)) (node (lf 17114783983) (lf 8707628891700623392780) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1204363) (lf 3178761) (lf 8707800028486463782924) (lf 1204363)) (node (lf 352291) (lf 8264952072126085890064) (lf 352291) (lf 352291)) (node (lf 112713432342661) (lf 94569274638376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843421) (lf 122604942245900) (lf 1843421) (lf 1843421))) (node (node (lf 110511187370117) (lf 3309885) (lf 765702099828031524) (lf 110511187370117)) (node (lf 92919873962120) (lf 7379454317788934766616) (lf 92919873962120) (lf 92919873962120)) (node (lf 100344827885064449117683724) (lf 8264979109117012951084) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404873) (lf 1071979317867429924) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 927820697673220230) (lf 3383707) (lf 129749620342832) (lf 927820697673220230)) (node (lf 3288702993) (lf 10603446300) (lf 3288702993) (lf 3288702993)) (node (lf 114912858284177) (lf 8265069186607118663734) (lf 114912858284177) (lf 114912858284177)) (node (lf 8523735147) (lf 127557509644344) (lf 8523735147) (lf 8523735147))) (node (node (lf 1237015) (lf 1144026463994478627) (lf 1237015) (lf 1237015)) (node (lf 100617260679318) (lf 1144037459110920220) (lf 100617260679318) (lf 100617260679318)) (node (lf 5973385289) (lf 9371954909019137376334) (lf 5973385289) (lf 5973385289)) (node (lf 1135041812513980596) (lf 7674647250169005228040) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 4630814725) (lf 3293461) (lf 78069084061710) (lf 4630814725)) (node (lf 99517145063557) (lf 8855337954478412857360) (lf 99517145063557) (lf 99517145063557)) (node (lf 13490512007) (lf 9297978760649094119464) (lf 13490512007) (lf 13490512007)) (node (lf 1990887) (lf 950352989393338382) (lf 1990887) (lf 1990887))) (node (node (lf 10403029131) (lf 3457359) (lf 9002812838871671652388) (lf 10403029131)) (node (lf 1417261) (lf 7822230218754297856024) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 116559775957036) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449960523) (lf 1071979318001647654) (lf 7449960523) (lf 7449960523))) (node (node (lf 10035389073414974177288) (lf 107212987154460) (lf 1071954575231483954) (lf 10035389073414974177288)) (node (lf 133602945179827) (lf 837764092583575580) (lf 133602945179827) (lf 133602945179827)) (node (lf 679955) (lf 9371846811632964010042) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 134155384815678) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159239) (lf 16912769148) (lf 12282159239) (lf 12282159239)) (node (lf 8254906427) (lf 9371702681051725103134) (lf 8254906427) (lf 8254906427)) (node (lf 1007643) (lf 131956428636256) (lf 1007643) (lf 1007643)) (node (lf 8523849851) (lf 8707502790911056789516) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 9597689991) (lf 3195173) (lf 6272631656766815633428) (lf 9597689991)) (node (lf 127005875298439) (lf 131951059927056) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614601) (lf 9298077839840896450600) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 950350790772703252) (lf 7315693605) (lf 7315693605))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 1062940778772693030) (lf 80999653353768227677749252)) (node (lf 7315234829) (lf 9371783742546483036184) (lf 7315234829) (lf 7315234829)) (node (lf 8781650092566125297862) (lf 9297996781644673400884) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129722466349) (lf 1044957720505810986) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864371) (lf 927841584031383580) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206549) (lf 138550948364346) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194345) (lf 1071986468652433516) (lf 16175194345) (lf 16175194345))) (node (node (lf 2080612379) (lf 819734300642738192) (lf 2080612379) (lf 2080612379)) (node (lf 8389091357) (lf 7600878300367170224158) (lf 8389091357) (lf 8389091357)) (node (lf 9224371956932425629850) (lf 1004396184519131144) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050675347548) (lf 8781388846397831544844) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 22541666230281) (lf 3309875) (lf 1044916484390125588) (lf 22541666230281)) (node (lf 57727112241161) (lf 1134990677302804504) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 6862999537914772619308) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 950350791846445092) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648401540) (lf 3457393) (lf 1098971775351849002) (lf 918828891648401540)) (node (lf 7449485351) (lf 9371900836136794882072) (lf 7449485351) (lf 7449485351)) (node (lf 53331750395977) (lf 9371900851529957670964) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057627309) (lf 122609505796144) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 46732801187861) (lf 1008913530995081268) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517749035156) (lf 1080976068271767580) (lf 99517749035156) (lf 99517749035156)) (node (lf 1827033) (lf 8855365009061525962828) (lf 1827033) (lf 1827033)) (node (lf 68727329415253) (lf 738665108900970504) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302559) (lf 6862945479326081286160) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 9298086841542593069086) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353229) (lf 950337596096102412) (lf 16980353229) (lf 16980353229)) (node (lf 2089185) (lf 76969572433932) (lf 2089185) (lf 2089185)))))) (node (node (node (node (node (lf 155655) (lf 139654890127584) (lf 1062926485121531916) (lf 155655)) (node (lf 10671579279) (lf 8855193839290336739344) (lf 10671579279) (lf 10671579279)) (node (lf 1614019) (lf 9371900839435329765406) (lf 1614019) (lf 1614019)) (node (lf 778271) (lf 1004392886252634124) (lf 778271) (lf 778271))) (node (node (lf 79791760533807327459983364) (lf 3178809) (lf 882786895388934164) (lf 79791760533807327459983364)) (node (lf 57728185999397) (lf 6715326495137909162008) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 98967589650476) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 122606552743972) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 3277173) (lf 9003083058147849257002) (lf 43432789811215)) (node (lf 7449436199) (lf 9298239960631389061144) (lf 7449436199) (lf 7449436199)) (node (lf 62127843418129) (lf 138550545711156) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167116) (lf 130856044576816) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117108257235091) (lf 13087703092) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638441930803) (lf 1080977167783411740) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023635) (lf 8855446073854818779212) (lf 2023635) (lf 2023635)) (node (lf 13724936101522781798452) (lf 747672308692598792) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 7158066364012550996100) (lf 3195149) (lf 666610813397794830) (lf 7158066364012550996100)) (node (lf 1466531) (lf 6863008529720864587792) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 8855247895680004816936) (lf 125908377182341) (lf 125908377182341)) (node (lf 942181) (lf 1062965519932293132) (lf 942181) (lf 942181))) (node (node (lf 6198790635083801870468) (lf 3227973) (lf 8781415881189735350308) (lf 6198790635083801870468)) (node (lf 1400875) (lf 6641602569237720039448) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 8265042159511796252716) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 950357389050527782) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9346855575561) (lf 1597475) (lf 1044949469739221040) (lf 9346855575561)) (node (lf 26941055115281) (lf 837761893560287260) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724066449) (lf 9298113876334496874550) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485263) (lf 134154579509304) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080563219) (lf 1135023662652096547) (lf 2080563219) (lf 2080563219)) (node (lf 1107986125593821334) (lf 17046683676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272277) (lf 9372081009808703979598) (lf 15101272277) (lf 15101272277)) (node (lf 2023543) (lf 8560226073697495678984) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 1071934784022118414) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 8855355968876922372112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646665) (lf 8855274917277769089064) (lf 1646665) (lf 1646665)) (node (lf 1925283) (lf 122605076414478) (lf 1925283) (lf 1925283))) (node (node (lf 13624270987) (lf 3490133) (lf 1098968476816965668) (lf 13624270987)) (node (lf 3020251173) (lf 9371756720948718764056) (lf 3020251173) (lf 3020251173)) (node (lf 8707854109071898083468) (lf 131952938975276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 950357389318963242) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956877) (lf 112163272884252) (lf 1062963868517138494) (lf 9731956877)) (node (lf 133602945163411) (lf 1144008871808172060) (lf 133602945163411) (lf 133602945163411)) (node (lf 1744981) (lf 9298086856935755857978) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 1071972722945146948) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330573011789929414664) (lf 17047249022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 102816283967642) (lf 7600833264370896437278) (lf 102816283967642) (lf 102816283967642)) (node (lf 2056413) (lf 139654083887216) (lf 2056413) (lf 2056413)) (node (lf 16980599019) (lf 6567707499954620760076) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208351879) (lf 3211559) (lf 9002749779680795328532) (lf 11208351879)) (node (lf 1035927981061849222) (lf 756688302966538264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119310502109321) (lf 9371873823335123632168) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443580645) (lf 116008409301012) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3211625) (lf 93462246850602) (lf 112709673787531)) (node (lf 95119165653132) (lf 8855355973274968883224) (lf 95119165653132) (lf 95119165653132)) (node (lf 1712209) (lf 9298059832039456702516) (lf 1712209) (lf 1712209)) (node (lf 110016824868412175078228012) (lf 1098994318964588586) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7748434236364146507923) (lf 11274838056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639461) (lf 1144014369366392860) (lf 3825639461) (lf 3825639461)) (node (lf 9002984002601856041108) (lf 8265069196502723313736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175177937) (lf 6272523563778688778248) (lf 16175177937) (lf 16175177937))) (node (node (lf 2080595979) (lf 9663905808) (lf 2080595979) (lf 2080595979)) (node (lf 1423169371576303644) (lf 7822257243650597011486) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 6510321693) (lf 116007604043784) (lf 6510321693) (lf 6510321693)) (node (lf 16980484317) (lf 8781397853597086302220) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8707664920497642422284) (lf 1204357)) (node (lf 1843359) (lf 6862963493724590800912) (lf 1843359) (lf 1843359)) (node (lf 46734412161093) (lf 131951999451166) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 1004396184787566604) (lf 1826975) (lf 1826975))) (node (node (lf 110510650499207) (lf 3309881) (lf 1071938082557067284) (lf 110510650499207)) (node (lf 57727649128457) (lf 8855148807692109463576) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 7527091331768779194412) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 122606552858660) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431691) (lf 3187075) (lf 1098976173398310960) (lf 113809185431691)) (node (lf 4228177935) (lf 9372080980121890029592) (lf 4228177935) (lf 4228177935)) (node (lf 62128917192721) (lf 102266795671606) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298226494919463764140) (lf 116010422566962) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 13087752250) (lf 117110136316053) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 1080980466318344220) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826967) (lf 138552156323916) (lf 1826967) (lf 1826967)) (node (lf 139104664576181) (lf 7674611221371986198536) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 747675606690611214) (lf 2483101701)) (node (lf 88255274414894044227608610) (lf 9371765723749927010320) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670170696942895236) (lf 6863008542915004121128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1099000914021089292) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379454317793767399558) (lf 3162439) (lf 936838887815643172) (lf 7379454317793767399558)) (node (lf 129205167038635) (lf 8264916047727113371672) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 8855355984270085161004) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 950367284655325222) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361898505) (lf 13087408144) (lf 1071984262045827120) (lf 44531361898505)) (node (lf 11216124826914660876304) (lf 954855485616750620) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178546321) (lf 9371954895824997842998) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317913796814) (lf 122609505796158) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10671562903) (lf 15033720928) (lf 10671562903) (lf 10671562903)) (node (lf 31339638497305) (lf 6862945487022662680606) (lf 31339638497305) (lf 31339638497305)) (node (lf 14564270233) (lf 9371954912317672259668) (lf 14564270233) (lf 14564270233)) (node (lf 17114783987) (lf 5460875833932270125068) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 9002893891570336563214) (lf 13221666949)) (node (lf 1368103) (lf 8855364976076177129488) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 7600959370658021179432) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 1004417075643023374) (lf 1876069) (lf 1876069))) (node (node (lf 1155085) (lf 3359067) (lf 8707800041680603316260) (lf 1155085)) (node (lf 26941055082509) (lf 9297978751853001097240) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929465358) (lf 7527091336166825705524) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 116009885745194) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940489) (lf 548892) (lf 1071986461069115454) (lf 9731940489)) (node (lf 8929043885775664726162) (lf 1008905279020367900) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 9298113878533520130106) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992432) (lf 1071979320820219984) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268893333) (lf 83572547584016) (lf 10268893333) (lf 10268893333)) (node (lf 1126002723126591642) (lf 6715425577628246376478) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826971) (lf 950337595827666952) (lf 1826971) (lf 1826971)) (node (lf 17114816699) (lf 6272631652368769122316) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 765693304271880212) (lf 7305658333200028598407)) (node (lf 22542605918217) (lf 900803493189877784) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 123156577386536) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 950367283447365652) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3195245) (lf 1044928579018031146) (lf 112711552868493)) (node (lf 129753983254668) (lf 8855364980474223640600) (lf 129753983254668) (lf 129753983254668)) (node (lf 44535523155985) (lf 9371864822732938641460) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104127639757) (lf 14160429104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46731190509587) (lf 11543085091) (lf 46731190509587) (lf 46731190509587)) (node (lf 3557072917) (lf 1144016568389681180) (lf 3557072917) (lf 3557072917)) (node (lf 729111) (lf 8855446071655795523656) (lf 729111) (lf 729111)) (node (lf 16577896691) (lf 639585917098639368) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550660251) (lf 6641539514444890226704) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 9371783745845017919518) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 1004417075240370184) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 765688906628022284) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 1062926485121646604) (lf 1204359)) (node (lf 123155906756752) (lf 94567664025616) (lf 123155906756752) (lf 123155906756752)) (node (lf 97926681115943859833552900) (lf 9372080983420424912926) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348696) (lf 116007872430092) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 92918464454789) (lf 3195197) (lf 747687701318516772) (lf 92918464454789)) (node (lf 128104447402149) (lf 6641584554839210524696) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 9371765739143089799212) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282160193960349040680) (lf 1062965521542905892) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 113810124955783) (lf 3416479) (lf 129749620293680) (lf 113810124955783)) (node (lf 11142328842870677880846) (lf 819741997224149020) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 114912858316945) (lf 112162400469046) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826572574799) (lf 14160478264) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087250813074) (lf 1080976073842098252) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407757334) (lf 1080987063388209180) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 9371900865823608832078) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664330421) (lf 936823494652854280) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630618117) (lf 3424531) (lf 7231889366900686536718) (lf 4630618117)) (node (lf 99517413531813) (lf 9371783738148436525072) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217785703672605851654) (lf 7822239234749645635624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 1004392886386851854) (lf 1876163) (lf 1876163))) (node (node (lf 2885787659) (lf 3391821) (lf 1098968476816900132) (lf 2885787659)) (node (lf 1053936882281627786) (lf 6715425574329711493144) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629957) (lf 113261241024556) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 1062965521677123622) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398541) (lf 13087473688) (lf 1099009158747635760) (lf 44533509398541)) (node (lf 92487031319405306755432466) (lf 1134999473395925020) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8855446076609906933904) (lf 9372080996614564446262) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1974385) (lf 130856044576830) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 16107724912) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 8264898036627138740254) (lf 1531963) (lf 1531963)) (node (lf 1007699) (lf 138552693194836) (lf 1007699) (lf 1007699)) (node (lf 16577781943) (lf 639588117061419020) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 9003056021156922195982) (lf 1006706695)) (node (lf 100616656707719) (lf 8855446040869469945872) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 7600977385056530694184) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258149) (lf 1062972117136277518) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3408225) (lf 91263223595046) (lf 42333143965709)) (node (lf 3020201997) (lf 8855274908481676066840) (lf 3020201997) (lf 3020201997)) (node (lf 113813078204559) (lf 8264979113515059462196) (lf 113813078204559) (lf 113813078204559)) (node (lf 68726792478797) (lf 950373881993625642) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 936828446616682632) (lf 954870333990141982) (lf 8781713142954398154832) (lf 936828446616682632)) (node (lf 3825639475) (lf 1144013269854748700) (lf 3825639475) (lf 3825639475)) (node (lf 134704738771141) (lf 9371954898024021098554) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 1071984269629177960) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14563877001) (lf 756683904920027152) (lf 14563877001) (lf 14563877001)) (node (lf 8389091381) (lf 98966650126366) (lf 8389091381) (lf 8389091381)) (node (lf 2056395) (lf 950350789967396872) (lf 2056395) (lf 2056395)) (node (lf 2072701) (lf 7674584201973245181964) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852209159) (lf 3309873) (lf 81367618945044) (lf 40133852209159)) (node (lf 57727649128487) (lf 1008889885857382424) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262142083443769480) (lf 138549740404776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 1062972117538930708) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3342701) (lf 801734195918815274) (lf 7527046280383705464964)) (node (lf 7449485355) (lf 8855392002071987912728) (lf 7449485355) (lf 7449485355)) (node (lf 62128917192783) (lf 8855392017465150701620) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823917) (lf 116011630624816) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 29138736029701) (lf 1135014320024813612) (lf 29138736029701) (lf 29138736029701)) (node (lf 134702322573477) (lf 1135017065582231580) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 138551887888456) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 7674512142180183867400) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946378253) (lf 9297870661063897497616) (lf 1946378253) (lf 1946378253)) (node (lf 69823216705567) (lf 9298077834343338311710) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305037) (lf 1062972116733624328) (lf 15101305037) (lf 15101305037)) (node (lf 1148555360443678942) (lf 8781415867995595816972) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1335435) (lf 3211529) (lf 8781587004781436207116) (lf 1335435)) (node (lf 417827) (lf 8855247882485865283600) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 9297933724652820332584) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843417) (lf 950367282910494732) (lf 1843417) (lf 1843417))) (node (node (lf 110512261111941) (lf 3350935) (lf 765702100364902436) (lf 110512261111941)) (node (lf 127554691580068) (lf 8264898033328603856920) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947084) (lf 102266124582956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404841) (lf 950352991003951142) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 927828394321764490) (lf 3441023) (lf 130849266188336) (lf 927828394321764490)) (node (lf 7583703085) (lf 1134993975837704220) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573265) (lf 113261912113206) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735143) (lf 127558314950712) (lf 8523735143) (lf 8523735143))) (node (node (lf 1677910035) (lf 13826023502) (lf 1677910035) (lf 1677910035)) (node (lf 135252212596902) (lf 16107044892) (lf 135252212596902) (lf 135252212596902)) (node (lf 5973385241) (lf 131955220676686) (lf 5973385241) (lf 5973385241)) (node (lf 1135041812513849524) (lf 936823494652919816) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 78069486714894) (lf 9463472261)) (node (lf 125906229469349) (lf 109960827043856) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503843527) (lf 9371765736944066543656) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 1004396184921784334) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3539279) (lf 90164114685988) (lf 11476770955)) (node (lf 26941055131685) (lf 8264952076524132401176) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 9298113870836938735660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1098994318696153126) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389090457605750796) (lf 107214463729692) (lf 1098976173398360114) (lf 10035389090457605750796)) (node (lf 102816485367955) (lf 918828887084204060) (lf 102816485367955) (lf 102816485367955)) (node (lf 1745107) (lf 8265060181606887161914) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 950373883738456132) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6715326495144419672198) (lf 16913031292) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3959840811) (lf 6641602572536254922782) (lf 3959840811) (lf 3959840811)) (node (lf 104576584825608356753915930) (lf 9298240000213807661152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389615675) (lf 8781289767206029213708) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134560903) (lf 3227941) (lf 738671705970737172) (lf 10134560903)) (node (lf 819747502366670982) (lf 138548129792016) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147913) (lf 8265069178910537269288) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 950352989795991572) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 1044926379994841126) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 7600959361861928157208) (lf 95119232770189) (lf 95119232770189)) (node (lf 8191291231262545068174) (lf 9371783757939645825076) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792429645) (lf 1062965521945559082) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (node (lf 3557187621) (lf 954863182198259740) (lf 3557187621) (lf 3557187621)) (node (lf 134704470204565) (lf 139650460008506) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074449) (lf 1099008065611399276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946378259) (lf 900799095143366672) (lf 1946378259) (lf 1946378259)) (node (lf 3557138461) (lf 7822239229252087496734) (lf 3557138461) (lf 3557138461)) (node (lf 1810525) (lf 116007603929096) (lf 1810525) (lf 1810525)) (node (lf 16980599029) (lf 6272640659568023879692) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 40133852274697) (lf 3359031) (lf 1062930883168043028) (lf 40133852274697)) (node (lf 31339370061861) (lf 1143997876691763224) (lf 31339370061861) (lf 31339370061861)) (node (lf 7181295691) (lf 7527082324569524437036) (lf 7181295691) (lf 7181295691)) (node (lf 7047274535) (lf 1004393987374891044) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3482023) (lf 1062942977796063274) (lf 1171471)) (node (lf 4228259855) (lf 123155503644696) (lf 4228259855) (lf 4228259855)) (node (lf 62127843418185) (lf 123157382692916) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590605) (lf 127557509644336) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83417800140907063963435012) (lf 1080971125033140276) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152566751396) (lf 13690830876) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777863) (lf 113263388508236) (lf 1777863) (lf 1777863)) (node (lf 64329148440629) (lf 7674584199774221926408) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10551960965571011592206) (lf 7527028265980833103888) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 8265096195010743402526) (lf 8523341855) (lf 8523341855)) (node (lf 1135030266232471756) (lf 1004380791624548364) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980517089) (lf 76969975087116) (lf 16980517089) (lf 16980517089)))))))
set_option maxRecDepth 524288 in
private def p37993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c625c8430908b100c32f854b082d206e25b84a70bb9189e7cb82210c4e0af440d824900920b447b5481b8c4e3e5c33882d31f51203e48788788f13072c40d88448d5f0fa490488788c4f3e7c3138fad0d5e203c32f8fa50f12474a407c6af1bde3e5c4828c1b1f4e1d8c6f68f971bde189c7d68905009a3ddc0288fa50a96306c7d3920b1ed607e440787d70d5e19c460c8273120e3e2260cc04d00a230641208b229833306438685f90ad1306e1468c2904823072482c9050d5d241e34386ac901f1abc40789058f12306a408c4070861203e9058f6b0c4e3eb46f78051009a3e947bb81f90a96241a3c4c2e123551abe9058f6b0c4e3eb46f78fa90cb21f6c8ee8c1f0d5e101c02891f91022123c218854722d60dd47ce876d0f122414407889907d20ee47d151e980da165a8b5c5471f5a1f6c32c8f7703f2241e8f483ea90231abc8fc8f970c4e3eb47d487db23ba307c32c920b1ed637bc4838f9d06ea3ddc0fc83eb113620444799206920f189c7d68fa90fb6477460f86591bde1db448388f1101e24143c349078c4e3eb47d487db0cb2481c7cb46af9f2e189c7d68fa90fb6477460f865924163dac7d28403006e12649078413088e241c40888f30dd21cdc3a3916b1f4e1a0435749079f4a482c7b58fa90c4e3eb432c87db23ba307c6f7920d1eee0884026824b06ea3e743b689070f0d483e3138fad1f521f6c32c8f97114e203c4789207a40e1ba2454c8a911f2241a906c499006e100c3ed865903f2152c1f5841723ae22628eed20b23a6306c02691dca417012460d82df235548264878894a3df123c07a4c1f9f5237bc7cb866b04863e9c3a3828d184e20046154c1b9f2e189c7d68221049219ac3388fa71f521d1c14687db1836200460f489780ce098a405c827101324444384627a3563e5c1108627076e202c7c4880904c6005403387331ee20c0c7d5480b9f2e088417e82fb1f563dc4062873290133e5c110863b0d160aec7d580c506063dc2313d1ab23de0b7c7b5867505c248246f782212416092c1bd83771eee3e7c7ce81f90066087c0ac83e7112a225c44c88091016203c43c88e71076479419b817f070a0e24313862b075a3e2434b82610d0e3e9a905cf6b1f5237bc0288241009a3e942608f77093207e45a651efa35619d46f78221048e09241bd8377001a01247bb8f9f1f3a3dac0fc821f23de0f9c44a880923d621e47c4838923c947be11083b7056546ae7c78f9723560bd48f780671ee147be7c78f97044246ac17b82630d163eaa8e5c22123950d36110834c91ef206447b4def9bde47ba8fcc22100a219dc12551efa3f20d541108675049601348f78f76a4133ea47cb92078e6e1d1c8b58fa722c31a043564def9bde45847ce51fb881201a426d8689088945861ab8f9e9bdf0d547cb822123de3ddc6f7916123f60adc902c0c524073e8c900c2ff1ee137be6f791faa3ff1c1c8fec6c10d8617728fdcf8f23da3e5a6f7d1ef1eee05841aa82211bde47548fc4def84760f141e182ad055e37bc3b991f89bdf0d546f791f99f5a0dac7cf4def8442457c0b0804d1bda37bc8fb840b0bba15740cc51f78c9a009c12e864d004e1edc8fac1bd074947ce11086750ee60934007834ea3e31dcc3ce51ef86d23e7a8f6c2f31f4547ae005800d04c618ec15b51e99132203c482878aa3cf1b1415b51e582b20cca8f1c879121e221a8f0c40700a219dc216483d880e014433b842e8303060440ac815107947767b58f7703f247747d2486b921e21aa8efc6c50e1547767d484c109320b7459f51db802a0ada263c5830749130626385c5098147662d784769057234c41551d79216229a8eac77306a103860fc80e0a3a7088402886770491474647891cf9216217a8e6c6cf01960ae28e5c6750ee60d44007824ca3930314388c6cb056d0d361a5834d001e18d4126470d8e1a18cc38851c7905a471648e884ea3871a048bb51c18d021aaa090c6690d55047e08f8015024146fe3b983770f4146f65108a550f06297a8ddca21158601fc67251b9983a1a5465451b785460a7433586aaa36b032c2ee51b38ee6199c3cd51b1818e17728d7c0c50d8a0aea8d6c68b0d7e1cd235ac6b517e546ae7c48f9705e23e3a35acbb90d2a303a359c6b50c621aca8d4c6090a7e169c2cb51a784ee09ac7c051898c164622232c46508ae165a8d2c6cb0e5d386e70d8e1d0b2d468e36682b6a28b468c3a587492289468e88a8745222d4686364872aa33f1f4c3e8864ca33b45e410481ed004d11e621d843d04cd11ce23c857f08e51b2636486c70bb9466e2d781d8a333235c8cbc91711854656462890d1095464e2f381fb0c2a4646424891711ad463e24584e4a31b063c0ec45718aee15c43f7518b8c1610e4241851109bd462621c84e2a30f1f243f45185890612f28c1cf851f2609ec7cc47338d960aea398c7330c761cc28c0c84f123a20fa8bfc60703d21f04101917d8fde45ee42b88df12450f2636785dc878f0f242ed83c6a2f306d40f58208a2ef199c35551758dde1bfc32647018de21c043265173814a11d28b8c987130619328b7c6010b36178430b516d835608028b5cfab1f521cf47cb51698c02143c2d1861aa2cf178c300850522cb168c3095163817a03042ee51618c8e18cc026824ca2bf05841a7515d843208c28adc04701e9) (ReplayFast.packedGroup 6 0x49827b8c2251ee1473611291cca2f3183c8bc52d3815e4b4a104c60f04114c1e21d8596a60b10e428e8476a60706948b2c5a30c02072c9369164a603120c26147898f12238297fc03f014d4ac629f879325614bf630584390b2d4bee1fd839ea5f3103423852f783760e8295ac54b1e15306630083ad2569229e60c88a6a5eb077493548c7918e246291cc60124714bce36c80d7200d213e48e884f11bd185e3008616a5e3077446f48b1916210da977c48325db17dc28984bca5d7176436852e98c0e06841004cbb956205d465d5279844249e2973c7c70f8a1932972c5c90bb61fa2459c90d11654b8e93681c4909b228442652e189d232b243dc90b10f54b7e30092391237235448e891b246f1f041fa8605246d4b763e0860507e21eb43f752db8bce1f0496cc1e307ee48b6916856f0ada45f296bc15309794a1e2d59286a5431f0430292a0a5ab03b4013454f8a76153a2b0c56124b2107c38552d38d2a3e62968c08102854aae66386b3195246e42868621224d2206429890d11024aaa967d07d03f2401294dc5f125354b36110837ea59701340ca528b86fe4a2c1c048138012234c40952c98bce0774939c60724e54a1e3cb9286a58f07cc388c2250e214b16332864ca58706840e445658a7e17ec2b252c186720dfa8b6c60707fa45b295fc53b02d21542945c04d0491237e303928a918f237c4634831914220c245dc91d11754af63e49248a3cf00fc07941cd844a479a0e2c1cd0ade071295dc3fb25550e5e2b7856d072d496629f9258a573035c277813ea44714fc91152b7809603ca47ec8ff11f94ad60d2926ea5670ce491352b1883e15828e4c7b52392497a946c59f25194a1e29f85fb250d4abe1fd92aea307436c1489182a55f0944956c32121b14aae1288396a55314fc94351c98f9e07bc8e492a2a54f0fdc8bec60522f94a960c88189004d4a8e30781bb03de0822950c3f50fdd4a7e2c9859107414a762fd87e8a537035c0fd5289890617721cfc6010bca1ef4944439d873a16541cf517da2fa080294cc5c70b920f2a94bc4d5023d21fe48e887ea52b10d4465c91d119615e2949c7af0f661932948c5bd247515962d58564917b23fc45e528f8db2035c24f528d82ea0722935c60707fa49aa945c3f922d94a263f792430c2d47268e483cca50f063c2b252858c0a0ffc91b528386720e02309c5a10a12184a940c5430bb949fe29084e2a4fb15d40e3527b80fe071a93cc66b048d49ae3de926b22d949de2d0850b0c2948e62f39238a4eb1c643a9520f8a7e483a939d23903422384100885991422162938c90d110149be2f385a324720724936c8d910872434421526ba2f648ea922c60103d2185446a891d03420fcc9225247a48e213a934c4d50e5d499e3e687cb0c994996023819324c7007407d52618a861f2c3bc525f8c1a1f3c3fb525d8a7e17e42b2525b8a7e159292cc4190ac1495e3328708a4ab01c40e552538a7e158246ec8df11b949460b0834aa30346040e440b1887a165a057c0af001602c2927c607020a0812926c7130ea5492e19c83c6a4930ce41e5522d8c0a48b2923c91d11a949164278200a45b185c46a891d109e246c916488591422212921c8d52483247448d523f86720e8291ec12703f548ce0be9232a47718143d683fd0fdd48e62d18616a46f1c643f85235887211da48ac9171229231648688c4a46717b4918c53b0b361544917d19922dd230e4618917108148b610085770fdd48ae461891710a1215e46f88569093245c424522980e20502913c1b3244b1ed41d04231807a08c2911c5f90832158a910c0bf0e21487e347868d0b2d4876365872c9213088c3478908a437190c323816506a14866323863b00c2098a7d5c04701f53e7e05f80f29f1319943564f7f8cce1ab27b8c6c5017e0b8c15c480990122172218cf9f0c4e3dfc7cb827f044e3e8c1b382cd08622174488888905f20c0417f8f891f563dc4345806704ce0e141d94def8d0e37ba218cf9f0c4e3dfc7cb827f06ce10c26f6c68b0e5903f606485dc81f303e400680fc90bf37b442f5217832a07041da51db8d161b2c8ed82669f5b1b1415a4fa98ce61e72218c6271efe08641179203045a19747d684311f5148561f4889b91f2226a909c6810e59484642e89111111483e2fa8564a41b031415b44178806126420b44a98bba458c25480fa9157234c455520b895612ec2ee520982c2481e02381928dc71ce43715205887a009a7d2c4030a9610527bbc2270c76190c133801706a53dae0fc9200886319b43138f7f005200f401c80351f4a3ddc7b584070abe10c2901c2190cc20dc411746e38d721b8a900c0b5025203728f6c5a90b2d4776027855f0331242603682649033206448448e9921623a28b5c6bf0e113e3e0f981f1004d189e7cb862723da3e3a6f7c06704cd209e4888826983f190c39646278c4e3e8a4bdc067056e18ec13346278c4e3e5c06292008c4f3e5c31386cb06023eaa313cc1f1f2e48147cb9203044245ac7c48def0c4e08dc7cb82e1047608e416f897b23ba3eac1808fa2a3bb019c34586cb0e66099c326834523b925ee7b58fa9080e3e94260849912f5477632487d1004e46ae0f883caa2d73e5c17c8fa29f3b19c43844ded9216226260fc221056d306e3a086969833242c4784905920624444734879880e)) (q (ReplayFast.packedGroup 6 0x27c01353eb8d421a9c32653e98392069464a53e78cda4f9635f864ca7c70ce49f0c7cf07954f7e460924123b54e5e0839397099d4e7e03881c3273d4f760fe8216a7b7041c0ff53d983d20fcc974538d83d24e32557caaf155a168c65c4aaf8b3e166c55753d780fa464a9eac7290e4e19329e9c66f08594f460ee916ca79f077410053cd888a165a98cc1ab26314d160839344a7434e840ff52b9a5721cf424f53cb8cce45dc9e4c63d0f394f1e24384c4a323464430b53c58ee21e729e1c0bb01e54f0621c84dca77f16e424f53bd91ba18629ddc5d909854ee6339842ea76f10d493f53b58bc2166c27e840f26454ece0888026a64b4c942a853b1885e19bc26153af80ce099a9c3d3870fd1461628a9184a75b491c30a53ab868a1de29d4c57f0b2607629d3c7ad263d12062408008a49b03fc096924d09c94e9633b8810a7470df48d98382a73f4e7c2a753a18aea13329cfc40d08e94e762fe85dd0a864e6e8ba87e8a7330fbc0f4930ca72f16ec0ff5395887214d29c9c6bf0e154e46030829e8937035c24d538f824e24329c6c3f725d14e2e025842ca4fb1ddc8af48c7918e1f72461c8c30aa1115622a84530a9649f29c4c5eb02f21e0c2a85225837648929c3c5d709894e1612c87b70d214e0e02280a8a7031ed43fb4877902621da98cc1e926314dfe02e80a8a6fb005c0c9537b917a2152058c06501614de63de9336a6ef4b9c2ee5375896a03da95fc77b257d4dce022803f09814ade25e80bb256d126e2f88849113e07ec2dd849aa6e3011c079536f890a19329b6c7b1067a1de29b5c5b90fd94da604f842108e14d9e8e2924125234a448b653658c9a4d8e244872309b94d860f7833925460f2c1e387d324194d7e35c86510d321b9445bc8b711cd4d7608283ff040a45ec3f7535b83de08229acc04101514d5e00e8192a6ab18f43cd5353818a1c4299bc3fd266e48ea9a8c03f01ee0054054534f8da61d429a6c40d09814d2e36484d909194d2621c84dea68f121c25f5345886a13329a1c04508554d062c18208a67f0c940a0533d8cda1c2299dc4850bb94ce605d80fa922f06f448b533792464cd642b8204a6670ffc9645331834207740ff532fa38a235430b532d8f7a1f728ccd1990a994cae2f3861703ba4ca646a91c503fd4c9e9218616a64b465c46b8616a647153c8cb88d70c294c860da8026a63f1ef43f7531d8db21d4298dc67308591e9624184dc8f3f1e9431a879ea6331f041f7917c90134574404832ea62f16ec26653158ad247841c14837902620da989d2e92623215c491930f8e321fca461c8c3038d4c2e0a58097121d47d612b91f4a6074a7c238474d8db21d3295dc0510cee0932953d1c511aa186a93fc47d099549de1ba8297074549be2f3930aa48b0ce41ce5231809e10b28f5d1a701bd479638c83fb0fe5129625285dca3b71ef494251a7901a20a28cec43908dd464e1d69302a31b01040228562a2ff06f47d6c0630b2d25ee0268566923b1dec36987dc922f06dc01345618a7e1582488c60124dd243e307919c921b18048c9490b8f5a4aea481c5a3248923fe2f0923091f30fdc8bf48ef8c1649fa475c60124ed08c6331823091cb08944bd46e38ca21b8a471c2251f59105e32d841691a708948ed48d184ea469a467c21f23c9233611291ea914316ac8c642038c0e080a30dc6010c350cd610f8334866f087c19b4333843e0cca155c21d0555104e2018412882b100c20a422f843208ba11ac2190469133630184cc8aa314ec2a8454d8a76153230cc6010c311fbe30287ee83ff181c0ff42058c0e08123f8c6050fe11fb630287ec89a3180c26844cb8c06132a267c603099d08ce10c8232845b08641164869914221a2406c90b101920ee485883a9043242c410488b9216222a45cc9111205229648888a490bb244442e48b7922223ba45ac8ff117120be47f882e8af324342bc415b921a056a41ac9171069205e48b8816913f245c45b45bf923a16fa419c91d1065224e48e889290df24744374481913e1202457c89f11d522b644f88ac9047234c411488d91f22232317c90f0c5d10de48784368c5f238c317483791ca18ba2dfc8cf0b7d20d646885be8af323342bc4481916a120221bc8af086d056e41b815a906720cc0ad4817906a056a004c8170011203640680088cff1f040f492a684ab19fc10dc21b04a9184e3008612a61b06ac100c60704014c2e2d186158c02185292cc5a90bf249623f9c6050fe54ac62fd92b0a4a3089c9284845807621126f7c2231bdd4836112920c912f088c44b5221844a48828d7c225235d46fe33a91bea3ab089c8ea51cb86ee472a8f9c37723e511e61118478a6131a2c8d251a3844a468a8c7c60b231d1cce1128732849b0884126424b8442092a214c407085110be203842e8ef3150c3bc41678a8a059a123c221048d09261108248848b0884122426584460992133c22304cd0ace11282b284c7088c13142618446098212fc22304bd15a629f85688ac714fc2b145678a7e159a246c40b091910ae203842a885b101c21644df8c16137a222c40908890aee11282ba856b089415a42b9844a0ae215bc225056d138630584e089bb182c26e44e38c16138a272c60b09c91fde30687f686a3089c1a84353844e0d4a1a7c227069d0d2e113834aa2bf089c8af52618f5e) (q (ReplayFast.packedGroup 6 0x45962859164a8df168c30b546d8d3222bc432546b909e45baa34c1ef0795519e8e292f0a827160c2c98474a61b504c9865465834225c2a31c4410222137aa30c6430f41510e0519442a8bf1eb41cf545d8f0623fa992c5e12649516e0d0923c8d7b034c35e5459834a2442a2bc03f01e9515623e84cea8a71f241e55451820a0c9409f544f83e20d3a989c1a5262551360bc8a7aa8971ddc1a7532183724c8294ac1a503422c5a301c60325295126321870a9107215c44154478f9a1fdaa22c2e7235e0bbaa21c6a90a5e11ca37dc6fb05dd5106a2082cd058e0b5c7f45441a8823f44164909ca8830b041688fcea87f402c16490f4a87b0134a1dc67504992f6ea1b83ff07ea2f6aa1cd4371a1e0fd469a543787f20fb41fd8beea30306848c092e8a86b013c408516580fe4592a19c7ad1599116e235845b0b2d1a1634286830b2d50c657c85a31b5550be44f849ea85b217c1f554058ce20b9412653e9a4da185a9efc40f0a9d4e7e1929120a73b0f2c8d183c6a713003415b531383422f8a955c2e303994a46157864c910b2214492528f8872146c23b52758a1e1862240c481197948f60b98910839305cc0e44c8186724a62302c1ab280912063028481038b2014663419b80fa07120cbc19b001e065a557c50501ae24324b8c1751221228e34382668c0b12043028801198d18165578b450902320455989710fd6201c0ba86050bda14ec6618cc922de1ef446a88d711b2471442491971146210c2a781fd03ba068410b85bf03fe07ec0e3849101fe033c0388cb1245714ac0ab4c81955e12044b88cc3192a4bec6644971998e1fec6654481890232f2464c3ff2625230e00680a8890312044018ab3168a1204107896f12e22f2a426c1a103ba167c0ba85ed1186154446088c9238a213491e81fe92e3085464081750b3e285c2f686210c3e33241ee83e3193e321c9ef8339253e0e744b889750c121cdc1bf8381009a065400b854502be06dc90f83cb233e08fc3358c1d014e11dc19692aaa3d74f4442b892307fa1eb49874c8190063202649c20124561542640c20f12de33245e592f5192925be3fe8cca8903120465e471582e60eac48844819566120466146bd81ae034420988ad001112065a28175155e17b48b788d7232e153c201855119021af43fc8c93041a332c50b871509020dac643448192de17b40ba916f11ae465c2a8854f0cbe2364421884911aa18041c2835526c2327c0f181fb01a6035c8f581c70aee067c0d18480a3d701f403f83b3082622944444715841a285c3fc8ccb12de45bc46c884311ae212446a860102ea24440e28577033e068c03c8715193e1f240f792a326c20f341e58c87018a0d0c0cb837120ee418c0998fc9197f01240794c93968a1af46408aaf198605d43fc85ed22de235c8cb8c930aa1120620192410bda14ec0f187c103f616fc3f68037017212442404c938ef62f2c66581a127e224441b58c9f27e6321a640c6bd155e2d146408c93156532e61929274996703140134c93998632cc10687f9199632548b788d91086285c0ba85ed11ae465c2a8877b11aa4904300860f0a76069460c83ab25ba1eb40e388cb12ea25c460e8c87193e01fc21987c903de0f2c1e68ca90682324c35086a70c9a1b3c9ce80f919620c941fd80d71ffd324e038939f0546160c6494cb3a2de2364421817527d11c5692085ed0a76078c3e081fb0b7e1fb406b80d109031c5c38a848099271f240f783cd0412239606288e49903330c64087f9199532068b788d5192a49048e29291179525ce06b8fc48d7b2abc5a28c81197a1af4661916f11ae332455988a3a32e4e241ee8bcb190e4d8464f46bd99863324559916f11b623f446c884311ae465c44f88d50c0217b429d81750aa2153c5e5896f12e632543be8781041a069450b81c70a1e01e403f80731926243406b81330fb61f6420987510eaa16fc45186bd0cfa18ba649c5bb03be078400488ad251e104a640caaf168a07f410b91eb155a32e49648c8107e6326a640ccbf03ba32e491c83e31902213c64981a111aa47140ff873706720f1c403810d0f6a4f8c3e78cb30fee07cc39382b6909f213c46a51eb824a2acc8f5942d19854b1e19c87cf27c61ed41e392c70fed50b60d081750bda077430387372472244446a88d71092465c2a8854f06d63324206877b02ea17b40fd80cf0a760f743ec8c9f190e16fc19c847b09220f1c94c837f196213147cec6c51f3947ae66181a102ea17b40ee8607259248e448888d511ae23648e28849232e210c0ff81fb0aa2153c0e380b50062015c664840302ea17b429d87d912de32542df8387092220cc8f553df8ef64f7c2a8542b83ba237c8e288d5247150a69bd84d083930eac0e45427a2de50969b388d4907f21fc41f54238a2a1382a10c40b0bb9507e33a879aa83b04340ff541b81020502a0cc8e110620502927c3ff249d505e2f08614a82b471446a88eaa827491c8b75411a2f61fcaa07c7bd0f5a4d72a06c325020a050297dc7ad25f5502e3498752a813165410454078d02199c326540587f2493aa01c3ef03d223548e2930ca8031b3c9ffc0cb056d4ff62c18581247d4fee1f98202a7f3220c9388857123e4a429fbc1ef25794fd61ff92e8a7e70ce495e838106fe057c96553f183d20fdc3e0922ca7df012412653ed812a) (ReplayFast.packedGroup 6 0x173c2e68609079e319470a410b846e173c2e6860905ca042c43b8a0b18ba23e41e78eed18cb0efc6224c5d8c1e18245db860b18be053c50281071c8602eca7d4a0b85ca21dc782810b046e182c2e6860f0b823174764837711f21fa4786814f0fb62eec505810718c93b2630585cf0b9a0f3c77683bf1042310c4fe815301de3bf4620c4eb188123e66f08f050b9a163c2e0857d06ea0ddc73287e91e1a3bc40ec87db11f1317643b860b0c1e30de7218a03828e047a47cc1c3154521de62e88f9140608dc43b8ec9186e2822727c11f1c9d3b260778a08986f054c0a38e4f09d6316a501c2370c1231ba47ccc5d021608dc3048a03186e3b7463781e907ee080c8e288d50c1623e47648c629dbb183463c4ed98b36505a61bc2370b9e17343068c37079a312a61bc2e5046e173c2e686090b8230dc62283cf06720ddc61c87e903564de46384c3785ca08dc179860b0b9e173461b85770f5a08148e288d51d92310c61a8339079d3b262b684f90c3530de624860b0b9e17342e0857d079e0ce41ba83770fd2496c61b8c65187a31ac27c81ab0b36505c9238204986f1ef41cf856f0b364cdc61b4a03821608dc2e785cd0c1e280c1e68bae9407183c11b860d177a1f043048bb70c162ed427c8b110bce186446a82f305ee280a62ec2f50215280e92087f093db4b6c59648218c16183c5d78107188505be345873482170b9411b94f71042042c6ee816f1c7e04b477085cd0b1e17042be821103b20dec77487e90fb6282a0b7cee10c1617342c6858f0c1e17042be81470176046c0338ea11d9a07641bd83751dd21fa476483a30fb60e2461e410b90420b94770823704820af4305860f029e074c08580e902de53ec71f416f82de02ac030892b85f63a820b7c60b0c1e05bc4f6810d140105be30581311db214942368edd0e8e0424630410b829e03d4a4e80b31c7e042c76c813129f1042e304860f1cc2182c2e0857d0a6a539439b8ed50ac6100c01d8877021227b44eb892b065e280c085816e90ef182c631416f82de21da410cc5d10423982a7dc05d023553e63058609140a280427589fe90430b9477082bd0c12183c10b8125029e054c07781471bba3b6471f8057005a1d24197887310420224223844d23c23b5262ec2e51dc208dc30585cd0c12183c2e0837b042e3ba43f4815301de1f6c76c8c7118ca13ac62e54f79d8a53d616f8e12a9e71f6c59b54f18eb21cc2a77c68b112d53b601a822ca26f182c3079136a2a3182c30782f305fe3b9472c9137818a019c0915107a20e3c7c77882831d1544860d583fd27f20e62883d1071e020a1c743510784fe0a3474a43918722448487a830b226d44061fa83ff17850e461c8915105ee44021c8c2f30602441a1c7c3910aee0e3a162cc95058a327aa75c37f0abe0df2a74c06d00ce137a8e8c67105c25344400870ea2bb19748ae91d10dc949a635f868b0eb649a28aec03522b9539e8f0842d008a0a92a72c46323c118a631186290dc94216a72908506de42e2a72c36106be418a488c173075e2442953c10709f24a9c10154e38e421fc2a70c71b09ee133aa6fc5a11ae953763b9834ea93b00fc0a2949c9ad335a46b284f11af935862818d6089e713b42798d629ac313dc2848d609ad313ac27e8d68a9b71afc38354d98e4a10fc26e54d78bf2120c28a86f5084612f29bbc5fd26ed10ce219871309c911a62348669008a10baa6ac5a10c35534e03394249243248449188bd11ba132c2b58614a2870ad415d80bf05dd444e8a191130e8e4502a68c6c50ce20b8438554cf85be012407d54cda99a0ea41d58aa0a99b2b0c1d68c28a99705d460c54c985760b9aa63c8fd11b553162fd85fd1021530e008801f01e552c60aa85349ef352c41418277051e3de2a58d4b1051209c47c254b1a9623df2851d4c305820b3485154c3a1620b1c8774fd9a98640141668fd8a9870b5c16890b0a37346e466354c1870605841a954bfa97e0b2416b90a4a97f3fd41638fdaa97b003400e8194a193002c00b8194912b081c06181188c5b12d429a462583a6029a00cc01900364a4a19bc337059a0b4c8644337a1560b6488e40058ce20922001c3bf07d2001444c8895239e21ac11a8003055500163168625077e0fa444c91cf10f608d40028336a97720c447054b981ae050a89dc675048d40360248244858b0fbc5e542bf857e0b1416190b92276501480654b7a2c64dc2a5ac6cb056952ce0488026a96309f484b54af803a0662a56d16328ee03caa55c671048d4ebe34593aea953035451854a78d061ee2a52c4cf0b621852947c6a9251d528e2f18614a943178c2818614a93f1fec5124117822e0454013549d817603d2a4dc0bf01e952660268568a92f01340288562a92b18fc322872ea92718cc397542584ce1ecc34587f699db04341024c89a84a185a63fcc890db61b6463f4c8999da1b74644542fa85e235aa48c3f919a1523e336879ca913494ca44925aa91b07bc10b548ba4b6494c0b09489809e064aa43c5c70b920f32a08c3fd28224f42a42d21f04cd520e06b8501027952068bc94810412243c2ec844109bd52062c981b909be51fe2458026a8fb138c27085930bb20822a3dc5a9244551e631d86aaa8ef011c0258562a8eb4fac355527d879a49f41e35473812e0234013540580925012a38c0bb0239)))) (q (q (ReplayFast.packedGroup 6 0x27b45da8bbd0e423ce477a88f9125527b608689ec8e67031439986b71e7130be3068c2f07fe0fcc6254c2f8c1a183c5de83f5175d08c608580cf05d630bc63382311da1319e305860d05e60be41808ea1235a3b92617c60b0c1a30bc77a4c6187122c9262fc7ad2631310e2e0857d06ea0ddc92d49ed8c161834304860f18be2ed462189ed18cd193e305860f226e193c14e4c5d8c12183c5eec125042d280e35b8a029417310463046b78d6e0c0462e46b78d6e3bd2501ce591e720bfc78449fd8bca4fc2495c2fb1d5921de131801b0c991b9e3de922c84bb09741d145f38be61efc96c46b786060bf472591371d590b8e345826284630bdc305860d1e720bc48d68eac821721dc08582bd06aa182c3068bdd0462282c017822d10ca22bc49582e305de38ac3628c411c4a195c39887350e6e1d6c33d86b71c450b8e5ee82311416182c306860f05c604940968e1b023e27f472c42e3857a2f74505835510ee00bc116885d10e2182c30682e30e621cdc19746b788a21a62171c2bd17ba08c4505835510ee00bc116885d10e2042c49582e310ca23dc430889b1eba197419787370e923d3c7ae83550c16183430488070fae0fa41db91430d6e1b9c24781530a6924ae17482e70c16183c501892a941708c45ee810b0c16183c50582e905ce24ac05d8c590246377403382f11bb124ae305860d18f646b44958e3f05e238ea495c2f5125531ee77282f51cb13166305860f18b1282e1188bdd14160b8c7158dcd0c16183430791ad1c160bec6ff80c50c9d282e1188bdd10ee042c15e835505de02fc10c8865115e282c6fd86611cb20bfc79c4a0b817e182c30788f91416376417d8a031ba1282e365860b0c1a1cd433d87310e6e23e4410866114163ae475a865d0d2d282e17d82f91c951986305860f0c9f0174091423197ba21dc15e835518f6193c33082e31c3238a210cc219046208b411792030072195c32e8a0a9c5302fc1aa82fd060638a46e88e57007e1cf432e86b9065e08bc092886511ee47bc3724e298c16183c08f9137028a376270cc2e306aa193c15e860b0c1e0c0c714811f024a052470c832e9c5300bc116886511ee182c3048e570e7a197435c832f0dca049470d848f0a6614d422387691c2a394a70dc60b0c1e049409c8e4e9c331d0c39e8f4a8cc32f743308c7a9c2b195c3a0867d28da08ba330c60b0c1e0bdc17e83031d4238fc03380bb0245193e10c82bd10e6473c118822d045e00bc01c864f0cae198432e8a0b05c60bdc76a8e611dd212e42af94349417282c7a94c7b97ba042c17382fd0606382c89b8dfe98cb1834304880698b3051408f4bdd97ba3bd261bc061004d2f7608585cf0b9a31641e683cb0672384c5ee8ef107163a9489b88f91c860c547844bdd8c1618343078c37175a2f745f287211e122084630c8f9053d30de305860d0c1e0ffc691810d186d316662c8e13017e1ccc7848c5d86223a9489b83151c853166085860b0c1a0ba4617cec5061653c47844a0b9bee39dc7b08f450abe11a243bc10b10ee282c7418e87185e315e305860d0eba1cc2620c60b0c1a1d5c3984c2f85ee3a72505c10b10ee3a0c703860b0c1e282c108811f1c6e0bd47434bdb8c1a183c5ed4a0b8c12183c50582171767053c1524a9b8de61932505ce950c16162c304860f0afa085c0778153029e3a4423b8dd508a2314462784eb1899280605d811a90ef042c7038e8710ee44dc71b88f906063a7247cc60b0c1a05ba43bc60b0c1e21dc5018e3690ef39fc17d8e8682df1b2c0b748218c16183436586810e69042e11b810b05be53d441083b710ee18343058c670c1e2ef40868dff018a44dc3998e0b05fa38aa43bc23702160b7c170882111f2162c2c6858f0afa21dc1fb8e1a90ef182c306860f176a21dc3908e2b13fb1d8439848778c16183c5da85cb0b8221da47cc3b70c1e18245db860b18be18346398721021a38ac6ff8841818a1cca410c10b05be08dc305858b0c1a1824307857d104231cc62f8bb7188a0abc390810d1c5637fc39a811f0d02052c0a68e251b9a11dc711845118a1208608594f505be0b8411b8841104121de71184c309d62eca420c5cd0b9e0f2c71485cd0c1a183c2e08377067238bc3f48e1d0fb631ec5dd83fd1879208642088211b9a182c621860f175e21dc0a6810d1bfd21de307860b13fa04b408f8dfe9043182c307815513fa20846ff80c529f521063058c430b96170471184c31881042e11b85cf0b9a183c0858e0f11f201c4500816906ea074c1e78e1510ee0efc5d78a9b0342168c0e3884110922c9c503c1dd0bce07ea500c10b11f2383c304860f1402085c0a58e1305ea37fa500c237021623e412082111402388c17587670c16183430485350e0a201a500ce0f0c16282c70982eb1402281c61784f90a0a315a617c60b0c12317c2778c58940f139c30585cb0c1217042be86fd244612fc2348e250e9631b427c8c609403182c3048a01140a53e427b86fd140d282e055805d00c237fc1828e0a91f3042c70782370b9e173447c8375079e38541df8c4891f338646e686090b1e15f470181d90386299c54f85e71c32383c2e785cd0b1a18342c7860f11f20dd41e78e1510ee0efc5d78c4b1536168c64483a1185d23e62e785cd0c1a18243078e0303862a045528a9f079a4fc454d48779c1e) (q (ReplayFast.packedGroup 6 0x2d12509cc5d11f128463068cca91f3042c72b860d0c1e28445e688f9168e2ad43048cc517824b22508c0031cae2ef45e083550c16183477a8e8f1c3a53b442e8871065e1cdc38c87311e7123e60858e570422285a316c60b0c1218b447c8cb509ea329a47cc4f90a163292316c60b0c12285450984f11421172e2f382c583ba1b9a10cc619248e080a042c5b30b7a49ca001cbbd1cae18b4001804711f22f0408583550c12183c77a8de91d1e3cd4017822d10c62174411887104324f0c10b8e4b038204b40424219824a054c19787491e5d000e001862d02162ef472b8c1d0b9a172c30686090b8215f41be8383044e1dcc10c814f0422051c152829d0902199c3438563100e101c3ae864d14061b4210cc38306fa1dcc316810b177a395c1aa85cf0b9a18242c7860f0afa085c0e081d900e200fc079801d017e0f341a9838517823c6474783b124220862001c62d02162ef472b8c1d0c1617342e586090b1e17042be88010fd21e5c3ca8481042203e400181d9014a00fc29b842f0979000e0858e570b9a170431687e90f2e1204108858d0fae0d542e7858f008e0de407983a1079602fc1628e8f1e6a3c4c768865d00050b1630782c490f30ff41fb8c8c8c5b042c5de8e57183a17042be8e7710021f8c1c1837f008e23e40b082a5053a199462086870d5618b40ca8e590ac118b62c5857d04224a1c316887908e139de0858bbd1cae307473b88f9054a31043b186650e1239663628e5891f3074c47c4e77977a395c1aa860d0c1217042be83830cda39b42b19477100e12e43b18759085a111c5e08ef51d1e3ce470a8f329cdb0e0c3368e6186fa1dcc3cd4e5997823bd479c82f71da1395e7298ddd017e4aac6f04e539ca60b041668e829ca73a1c1638ec49bc3378416682d91e09378674382d31d310c166f083049c9f012c33788789c8f191415b4de59bca387271fcdf31de928de51b83ef145d18b630586090c592f96038814297b718343078bdb17ca50dc1f98d128247002c0068122996f32dc3908cca9783042c306860f1c7e2f345e08c67220138fe085860d07fe0fcc1fc8ca118ce325a5f2c60d0c1e50dc5ed8be49c770fcc5e64e3786ea0f2a5e0c60d0c1e2f341fd8bc09c570acc15a800d1c3138a6082810917f9389605f92aa9c471eb489046e380c2029a182c6e30609386e00880fa800b01240024e198c6609226f9c2d3058237ca705cc590465381e05f82b29bf719ac6fbc049049137ce79a8f711da137961688ef49bc31a1c1304ddd9bb2384c1668e069bb30b5c1688e869bab0a0c1678c1c9b93005415b4da18cce1ac263dc66b05363196021824898b3208c4314c578c761c2a505c1f90a962d02371c6e31be60a0474a46e385061b8a47cc6090c1e053c10b482180663daa182ce871bc20a24780410b91f20c14085826914160c0417c82f318ae3aac75e8ea1051a208475a4c5786020fac8a848f9860a042c62c8de504d20c0c17a8c5711f21a2c7668263051601846ee4c5784d23c9462b828b18f5315e7ab828d1e491b8e1478dd48cc337243908da087d71a2c130430598ca19840858269057a0d542c6858f060a390c5de8ef118ae3c246ec8f0105223784030825f061a3b14a7b82e11e0a1b8c479889b1bee0faa6eccc571e12042c5de8c651c860c143308269057a0d542c6858f0d0e098413180611bc20c34a7b80b50056049c6ec8df783f239941ba83a09bb30fac06e8dcd9056227262bcef1060a042c134868b04c601846f0829118ae3c0263dc7331bf50c16632810b1c863bc4752827b1e020c4c1828f0910423b12632c10b0c16183c07f811f1de2379475282791c31198633087d718c931662c6858f074930be033825e8cc337340858de518b2198471d82731c8d198662c810b0cc231ec307860b0296047a330c66118b2042c6e68de518ae1d8c6ec8e1b185e1f6c13a8df69bb3042c6ec8e0b05f20c0475e4e1b9e5209cc7604c59821637346f28ea51c3631646f082791de131666e68e430cc3316433080c50ec60baa70dcea51e0209ec7784de584d2182c3078de51c86047c44b86871e023bc41488e19829637826f2c2691bca3864729868704c60184723828b1ba138661468e469bcb09a4305860f023e225c343814b18f7379463d8df29bcb0a3c1458f1e9bb3376413582751ba937666ec82811cfd37366e68de49c1716342c783770742282a6f2cde505fe0bd47684de59dea0c247624dcd81fe280c47c8dcd1d5a0bfc7524dcd861e0bec77a4c7b851a0a3c6f24a0b84d23bd478c827305160a345058eac98cf173c2e69248985f3ae43ed8ec0977b441c6338c2f1de209b41428bbc98cf441c1348e871d1609cc1458e7f0e663752617c26904d609fc1408eab0e6637925dec269220e3a943998de0976b01841314a0b84c2097c34380611be524ae030825e8e67018434382628d6f04a4197423180ae0222085c10b019e08c411b82ef05ce282c501864f818a193a118c5cd0b9e08c41e583390e66042c49581f91cda0dd41e680cf0c16183435b82ef29e23ce2495c5cd0b9e08c41e583390e660f341db810b057a0d542e083e71132473ca768e8f05c20ddc79a87e929e63cf2042c05701091cce30787330c1a183c49549ed8e6624ae5de83f9187d1cce1ff83fb175908c61188c2f0c16183430787331c96) (ReplayFast.packedGroup 6 0x11f49a2520f8b4e483aa94cf0b05a63d7aa93c57324fd48162049204aa4b14040a142a18d260a828e3d1c7027d548e354876aaa43028ca8fc6650d55547611b9416aa335464013551b8f661fda8c4c79324b53cf628e918889db13b40868f3caa33245c12b808d022211040375517814611daa8ac04923314f2631893c886df0dbc86355138c6e19243ce55118c921e6aa87c267087e1a2c272550d8c6e18fc355550b8d0a1aaaa84c29d1bde0a92a83c63f04c5234631f84090c8a102c468550589ca1d8426f550387f234baa80c05d023153fe2318461054a4e9602893a4885710ac21491e1008a19a415254fd8c6618ec35654fb809a092a9fcc331054e0f021c9d3f907fa0e4aa7cc46d0d6553de05182a2a9eb01348e854f3846e0e0aa60d4c106fd53c631986350fa953960b08350a99f18e4323870aa947451404a82a4a8ff11042cb546d84be0984035921ea8c3098c03583a0a8ab1b7419580d9200d51269208eb8a88f032c15d543d887a3a42a1bc635289150d636282b8a82f023412b829ca7bf088411282e6a77f0a949f593788947089c1a191f6893b12742d884a2a7674ecc1fb83ef1a5d4ece6ab83fd1a194e563cb8f6aa7230d848845379854a0a743439176a6d308dc177534b820a0c9481f534982c20f2a99bc66f0d861c1a991c67104954c763628706a6331994355863b0e0d4c5636282baa5db16042c183a0a5b31dc43ea52b1887a025423a52ab8c66190c3ce44cd820e133251bd1ef291d289e51b83f707fa289a953c05d014d492631986430f35490e11b8480a47f10e42724f61853e3d84152522da3de4572514c32b1451488e2be85dca4231dcc89052038cda19bc2b451ef8c6a190c3834ad587b62b52490c47d09d61c8449087f2a3db10f423b5153855a454a8f2c4eb29454746338824ca36b02fc07b410f821e4eca8d6c2ad0799466633a824aa2e70ffc1f98d56a2bb19b43cd51558c1610e4748515384ae009a8a2d14505491bb6376864c898f16042635151978608dc8a2d3910151450e082831d027d450623a939508e544f607f84e4942710e4509513789fa103c8cc8614a24319d43ce511389c2139421c8538a20f19b4870d4db288e1c1a862c58124bd42ee9f582a2a15b18343e791b507993dae7b5925a9ef319b46e84f6b8b524c527b0c06104cd3d769e2879d068a0f2a7abc63328c13d4e110837c947b13f451e45618b5215827a7c23f07053d2e961926d28dd3d162de82029e7b1c6ca2a4f358016003408c4f338c4244a2797c5b3277d3ca685982c721e13c967818f510e823d6a78fc23705393c6636e87509e133c242758b709e27039407580269e1313a427e8b849e0b11042984f01867e3ba277ed00b0a963f12776c6330c761ac2774c1ad02cd3b9685682d922493b8621e806e949b141c28184ed14993b761c1837d0ee60d4a76ac51d26913b363da87af069d17a62f493de90ef088c43b4e158506385216dc2db22b93b262f38c889d83451488941c9834a07226b4cd611ad113ce27b84f29d7b199c8b046258082189275cc7ad23c920ce36291d08a7b16a49b4415b8a7a056a40bc53d102d10de29e8832880b101421b48b1880a22c243cc67310f13ad605f94ce9d5b03141594417806e105a755c7750c8618f439787770fed3a962cd85e1264523e62d388f89d430deca1e4e9d8b524ac274cc34124c13a5627184e1088251fa55ac339047e08f455a4e918a7e47b2747c4f1086a132a745c5dd018e4d2a743c7b5247d39fe0d980a51141398603184590889265e7308382916b141425188b51db125de03f933e92db101c204863f0c6e16a473f496b92d625dc4cd86dd137125ae4b586d90dc225b24b5c9970db625aa741c40708164bb2719c5a70bea494a28fc40b0c8a102431f851f1c6539fe237847101461ab273bc40f0dc2406a72cd141224e09cc8704e57880e192431b85ab0ac6494c0c7879c9c87454c893873d22a938ce39684dc91a31cb4272426f9ef209bc468909b05023e2a70ec3f70fde37fe2bb82009bd308a416c94be9ba3450c1744cc58b5e101c20486a922e531062f68c40993318342a0840918bb1ed462e48b5916a236a649c5af08e109be7bc8f99216209bc86d4c5d8366165a620c17d03ba324a5e4c1bb07492f0e11b82a497832f041ab835f21892f0685d836722792ad61ce825704b23e3c8cf83ca942b08dc1bf4a13821e122c26f48c78bd6231c2a84a118a0e4c724b4c51b233923e62fa856290f3157c217464f8d021b1c326462d8db61d422e0d23924864b72001c10b0c161834304860f1cae23e42e08bcd17922f1c58985e709f2186446a924100061f045e094e28007395c509810b0c1e170458988f90c162f1c0018bbd183a173c2e68bc3079a193c0848e431bfe04cc0fc8dd103a638ca2e0c8f9024a000c0858e57142a07742e0862d10f2179c30c88d5238a2f0477a8e1d0252080a43cc8f9024a042c72b860b0c12183c55a8cb48b83042c72b86091986042c72b8a110c1218340858bbd1cae307450980a5054a1aa4403829d0446093c2c788a10afa076450a81dd11f2182c2e785cd0b824b6c6208879079a0f2c19883790682388c3f489690d8a4faa43ccc9b193221e42cd92a6988323e4092810b1cae182c3078c6719322ad65e0811f020e392a50ac10b1cae))) (q (ReplayFast.packedGroup 6 0x5094a6981b904114aa62d592a8aaa716a4aa9513f956a0ce41e3839d06fa0dfc12c8257254a1e643c882b10c99431e36682b8a17b431c85e8367227d431e1ab835f218d585645d9241099d122e9a986cb0d161c4439a921d09165412a93d24111761c84a9387ecac271b1436083ccac23137427084410231583e388960d802a098a6d0d3551b41037601981f901b9582e05a80deac1342a486082772131581e16682d905ae401ab00d60105a60b747e85601a1660b447ed53cda43e4f32ad2c6cd05694e8645d91c527414676288919caadb178c2828618a6d7057c0c949778a1a25da95cc50b2b49133e26884cf0ae64daa45fc4f9272e2354b00956c90a311f427781070be2035c0ee81ff117e214442a889f105e4ae29dec2e123a142469de8eb8a0c742441b89062ac0b1b14906541fa83e0e02b01c5e70c2d51861ce863d0f625182ad1c1bd07414e5e45d91c5272d15ae42a95a3117a15ac268556d8c32186c2d896028aeb179430c44cd89f215d446a84cc9dd307c4774454d8b3615329d5c52f2ad94cde3d893aa8bd3129c99b459d8b3a17a275ec75d1d79511e367944688ab169422a524d825e493255ac221156952b629f94ac8f470ddc3b987a2abf723542b8c3ff0ae1578e2f285a311b2210c46b89150fba578c1b992c29c3b07a492091c50f823872afbc3ff0e3257daad3c60d2b4d3d16067934e8b6b1a2c90e4571a38a3d142b844cd820e13e4afd861b0b6a16c42b5820326f61332aabc0c52aad580e2b788be9e8b04147a256018b6a186245fc107117e133aaffd3672be157f60b488fea9ab142ca6a55fb89f218642ba88d4abf31da43b184c0abef23546ffd1c524821fc43f985bd1bfd57d633a87a2abe70bac99182e68ae349048e283ff0ae2493aaf8c8d50c3157be30295eda48e1862af5c04d049949b693681c6abd33a84a7a87e8abcf0d0c1d055e58816101c26255e386d61f72251c34509453eee7dd813320854cd61ff9334abc3372c8be8d32abbf282403f8c54abbb15142a1834e8c5f18bc3c353358f7a538c99a89230ade2374aa35335a9c6248c0869334abb710fc26f490b875a242aae9c07d2ba54ba628793d6810b0ffc38c80850fe2248c46e885728de16d4974517d8b4606841fe87ad191202142da917cabb31eb48be4f4b8b463d2a9ded3bd1245575e38995a8abab020c8c955d3875a072a98bc01b0042102408c84de8aeb22ec8e28107040a080c2ba9316aa4f13aca934a13814a5742351c51d14251a76351869ca36b01248da55d18b5e504c0ec55cf846e0df2ae6d3a305491b5e36b86df8dbe20da997d32f27f5572e19081408d3b1a7432655c9890e0332780cf010f1e19343ca8f00a8431504a1055c78f4e0e92ae2c1d30545570e8e986772a6a10baa0fd41f06f95706287861a97cb033c5f24537898a13042418536ab7f0244a9b4ee986863ba27a9c2271ea556f6049919aab77120c27055b98e0a1fa22a6c5e10a9956de2a2854306a5553e241954f09c91e9628a94d708121e92adac6a908dd508e2419422a9af14fc30584830a2a5364a6b52898c164a22212c4250ac556ce3028d1294a7182c241851529b2461437a86eb2501239e0868a528d331a6420988a511cd56c624282b6a72f041c9cb4f1986563c629a7c4830a2256a42618713269d56be082871b272f4e5c2ba84d0ab5b1b6c1958754ab570fcc93953fb83d24feaad4c4830a224f02ad3c4830e524a02ad2c07f028154b630594d92501535ea6b952ca6c7145424194d90c1610e49b192810dea106c8c252818c9a467c94053a1820e4e82ad1c855238a22f446a94a4a7f704149fd41678686059a427c84f0c2946462f39191140d568621f8596ab3f1a1435649218bc62482acec1750aa1566e94987f6ab330fcc9645597a2c603eaacad25b0ad216a48f048118cde2042ac9c1612b2301340cc558f8cba08ba43cc04f10f1563612b806eab0f17f4ac3531b8ac64c6c92d558b8bfa03bc382955cab13013412255878df2461a780d36d273506160c28f00ab0b16bc0c69552ab07531c3a95581859a3852abfc78d275555f612082e6aaf74f543fb5579844e08941e3529d8f2e4a729cac5fb272955de37e82eeaaeb518c7c7557387fe080aab8c66f0cda494a440c1ab07f2220446f556f808e065245fc8bf10b207faab6c5910b021aa4a8b556b8bf21772ab4c3ef24e5559e31d87088c8f191c38455658a4e106425f55638f224db2939c5e524e53d2e2f28f4aa76301740134f0183e23c02480d3b1097d18be31789009c33012405f82df1c320ada8e3d1c7040506064678159030155862858142aabf1e642118568aabb120c28b84c2aab7195c11a487d855a0f3a0c0c18110f95566534823714cd555e0338118aaab51dc07a555388424634a3b949700a54ede27493b6aaa3203c467554f8b0a1772aa6c4190b5248140478470aa97108c71955498f3e175c2e393c5084619b425e55478bca185aaa2c60d0f6a06cc92f84d30b2d3ea62b18fa924b5550e9e492ab0e5d55063ac925eaa7f06c4a1e528f814a4a3a983c7b7260d46d616f91b4a5f3139c97c513d88f644f2a9ed18d03b154ee3da925eaa7319bc214553783660762a9ac1b32a6702948cd5531a40a11d2a97c0cf05cd12361e686cf091954b68cf85dcaa570ce450a53458a02) (q (ReplayFast.packedGroup 6 0x2544265871303562624a9d8721138d132e2f381dd09f2041c2b593972d7111fe2918992835f10044c781af03de008400d91368803267cb7896eb136e5bd44af96f313625be44978401041624da200c4f70ff2271c38b87c10fae249c20085a322d2235446b88bb248249fcb0a919725ba1fb44cc80ff131215cc3d587a90bfa06ec2658951041216c423f83d507b2176c317898712ea26943cb95b8adf35bd4b7bc20d12bd5bd64a896f12de626c496d87f9138d5bce40196f0add72004b7850a7a1e60b3485355b5a1da0b34850452d880e004c204801b0b5a56d429696eaade326fc1ee8950ab97101c009840b0042572ab1ec52b01de58f2b77c5f91cad5bb62a084090b563172b75c0a708e15ba629286fd2ce55b9e47c8ea11c65572e2fb8529097a572c25f55b5880e10242d6852d2b69572e37e80f2a3cb0424ae55137823a082285ec59b226d3f3e46a91e49bd337a47e74371a17a0dc41b590bca75b4eb49e756e58f925082b71c5ab0ac5508630781ef28414f6e2d593daac370a6cb0d42c587fe0b1230ad61f0c294ae6a5d92b8adc31b8480356df8bf6494ab6ec15301f11bb637b86ecadb747f492b47a38cea1e8ab6cc749026e0cbab6bd5470ada4c7ab6acfe11ffa09b47e856d38b46517a945d2cd25155b469ce82b70c860d3ab67ceab069d228e14e88a305495b3613391b68e2b069438a56cbad8a330ab64c185004d24863d683fb12415b1e0ce935aa38f141c8e3441d88ee11cc20e92048f8b09b488a478f8f1e1f128bdd17b2ae518beace96930cbe18bab62c80319915b0e3d89429868a0e829edc18f0acd49ee082932aa4c7011c9318194886b10d438b810728524f6a2d2c5a524f54f36a4b943a909b1dec42651e9a3d24f328e3c1dd020a471a1e4c3c907a15b0614c8732ac631dccb18490b834a242a9ffc60f03de17749ff83ccad7f08444ec56bd881e2cfa427c5e703ba213a8e3c32501ae471ab5dd0df0506435ab5cc1ff11aa5ade2b78614ad6b149c26156b38b460722b58c5a32ba70694ae954d78bf2535a441c1a51216220c9274a83955206ac5414da18cce3682b57c50527ad529689d949904894b862d1807d064213e40848141105a20bc45d88db294946060ee9180994f065c8404ca3994613c49704ca3994e13ac65156118cca1d5c38444a9ac22047a249c04b0951021e02b80310cb61134249812f010d5ab62d592529f4b00ec7d256ab8bf25262b54c0a92d4f005407956a5948e036c4f256a3ad46035406c8b7ead47292406d89e6ad43190c387569f857a03e2b4ed1d30acd5a6eab99285a2f64a12a4cc05129315a66990859689eb1ed41d244d1886a13d426856978bc2179467d56959dde3bac1c48ea2a6db1cf43a38f548f8b1f149b6567f863a59fab49c1750a9d5a4602b81a3038d5a3e0f785dcab3b17b4ace568d8322554ab45c78d0f92457c1e545138bee144c25f56898bda05d40fd568782c20f1aa93c7bd2a4d5a162fd85dcaa9f17f4aa752d1864e4b42b41c09b03b155ce0829572ad03587c30c565b846e596ab3fc0d50285558603f9560aacb03fc09d554d83d249ca050d67f0bb21724293947b2aca02840af936b01ce5534952567f8bb21724293841d01da12fa9c3c5fd0e0a4e1ab3ec675078e0ddc8f8559f8cd6567aa7dc67529f549461ba9250acf7089c111839cacf307bc3e783ccacef18ac10d551b84c20faca8d56758cca1c1ab39c5f9083212f2b38c3ff250a45ec9e752e3a5c6185a960cab5258159be8e686c501fa0ae2b36c127038d59ae05e80f4acd3089c11283d0accf150c1a85665acc62f5a063c0c70239598e60987831805598688d911f0e724472abdd2672af5021e4568825010d31763068c5cacbf06c47d655678c62559ab2ed249267957664d289870f0626fa85ccdc51a061e0c6d84c418b3e06840ee817d23020dac620506383560774aec436fa0c60dcc1b7437186e242e21b1c3632179596e5e1829f013b0184a12409381260274b2cc0271f1e46b29e0c7232781595e26d811eacab17f43829186a4ff22ec920927f0ae61fb2ae6c09b031608f4ae65653855a009aad5c1e92b555126a2488d4a6774cec32656518a2656eab27c06d04c5593638c8dfea81350243fb564b8b1215ec0ec56498dea1932b23c0e901e2009ab22d5790f9e1ed41e691f51f1d590e901856924b612e42d4938aac831a1c44b478b8cbe1e2a249c493089a104ab1fc461085122a615e870a8f17152c7d288a90f150aae35d82aaac7b1bf4260563b85c231eaa5fc015001a029a7e7d4bf05ba0b2c7e742338cae08cab1cc26d046558de0dd93810bb60822b1ac5af240a009c0498470a8e30174a38468d867249141d0868d112d028605085af0bf21064a3d85272b0a11c40c3920501ce4d1a1c9c7ad072505fe0ac817eac67450429c40f78042004c07b563186f2457ab17c6670f3958b624484e4ac57005c00e811ca85f0034a17562987ae2daab13c15f03e958963fc8ba6abe707749948618a85f0314af94a078bce281c42488d70c3111f62f7847c860b0c14a36421983ba086223ec47d09d61b64a178618ac47141406c9621aada587ea5d813eac3b0c8c86c561b808619ac1255269897e131493487670fee201aa7dc37b29f5586606282baac0f0174054800d02395806b039600ac2f) (ReplayFast.packedGroup 6 0x30741458eca8c47052c95343338ba617541e685430a8a161c2c483511d8e3b3c1dc8ecb07420d5c1c38ccc84db14fc2c2857b08ea11dc25893a484ab0bec74f422f8a7e1514ac8422980023a040268ddb0b0a15ec8e982491da63b2c3358edb08ea0a4412a40e187b23322059c681045d00060008eca807b0f3c64f402f85fa3b8a000c22900023a7c1b38ec3059a09fc017803d10c2223407080b31c7908be2a185410cca4f92070c6870a7e37bc44b838505320ec46ed81c10386397caf882e7090100f6761827f059a0d9c116822f007a197476f402f9d8609fc166836700023a7c11182290a7e3b6c32b822f10ba21c40178edf05d21d1c60e832f054a04940598e3d27623834b6c8ed70902082c767929706023b8a059c2ff1d9d00be017803d8a7e00f401a8ed31c9e3832017c0011d3e00bc6ed80611d8609fc1b382cd1db6195c1178865115e23dc431882b0446150429f854501c2011413684631022393c0138ed7091e3834059813701bd03860008e9f005e376c0308ec304fe0d9c1668edb0cae08bc431882b044608a42a0853f0a8a3b4c3118e0d05ce3754240809b03a6284c0138e5f066602cc070462380023a7c11193b1007e053cb048e5f0c46111c2258ed7096a08ca311cec304fe0d9c1668657045e218c45580011d3e088c2a185412b023e947718ee70d164f9a017cedb1d8609fc16682290a7e01c41528c1d005e0b9c2278e4f1da50d668648262805f00bc1b3827f045a218c41180011d3e38541ac8ee329de38f21acc057025a0222199c48f092a126476b8edf02aa18843b3853884db011429f9343085e123c3378edf0e8e18a434b4255889e3152119c5d10b0a188429995050a71086e02094fe807314fc2a280412be5001e3ed8cc8800309b4127853f0b0e16241d283330002219c42e80070cc619747698edf1c9e383416b94ec800f0004433885d0b0e162412783a5066658e4014802f0072376cb048e5e8003161c2c4824f074a0ccc767838b04da14fc003880f10b6000412a821b1db6188cb1c803d005e3b4c02cc4691bb50006136853f00020164b1c82331bb6198c76d84691da50cce1aa83592bba3b1a003cecf0716161c2c4824f074a09b42ea85d30a8615141b383cd06a63b1c1dc8333066a001cb3b53b1807e15042a280bb2761582629f85452be7074c0ca55f18a7e1514ab755cb9cd6070c6f355c39cc6070c6ef52238af6488a878d0f105ba0b2c7f450f1a00e0b2487855af859e0b5474b55a784860dfaacec1dd0f7a5a6aabfc6310c661cb2abbc4971e853596285850f1ac9549e12182eca48f006c0108118a0cf57ec8b74d63a48e4fea26bc4d70a0e140c51d44d79472143c6b143718c16161426b85dc86c70d8c1b8436f86de0da41b3836b20cd3166017822d18b2022aa7fc16103293bf677e9000a7c307bc9f048e7820a239a4bac32b12e950b6a1682348f1700ec3c5542f817650baa51c5e72be51cae2cd872a8bc7178cb575495836613d2a0ec59f2d2542f62f190bc9f3b0b847ce53c18d7e58429dbc59f2b394eb624493c09f4b197c7d253978ede58ba86dc40b21b5426e3e8909a91a32344083451f8a3e041a002c2e500093a0e7418106a68b225c31d920ca66f1c9cad34f018bfa3c028fbd67b23ed1af620186bca62f13ecad747a58bf21e928c1c00b294522d62f188b4a1c70144ae14f198a0e3c621c9c1ab072510aea7f842aa15b07cc8564f098c223c2286fc0ef2aed436e98b8106a1371ec4abf50998ea6531c76c4fa18bce4eb27c5c5052c413e1e01f93c2914f1f4499b44178caa126420b8747114e1ba2212c5f908491f1639d8d3084eb09d43e29183051a0a2c7c547c584ea3e1c86b828f21bd09d63e2909904ea09dc7d050998f8a3e4c13e91148f8b09cc13d82791f3109c63e282712c1209cc13d90b08f8b1f14b5d827f050e436a3e2d099212e0a3484d427184d609c43e24a4f89d6293a82cc247048a18cc00682b89f9b3f247e6835d1f8d40ce82c90e3060640ca82cc2fd05f641627f3c2d51fce0bf417d8fbe9fcf3f9c1818fb0a6533f8480483131f69086686e9133062641120bdc5e70431034e2f680d302f607ea992c6450c92008431f8637248a320419c8e57078e1e6c43b927f8672285415b5137846e4e8a826c7bd1f9f0684b38499f859a400a4bac0d5027d249e929837b0ac522f61ba83770ad121560c9856890a316a439ac407002600940c995130acd1cae0ba93248c5f17ecb7245b18672507a2b9c0d9203915aeb0a95f08a5b0a341438f7c899716849db88bb1f9d11fea9388d48803491c2ba4107820e1004b7b443587f65b4a200c401126e041c4cf8951042a26c42f381af238a2354a3744018422041a0d7c1a103ba5072083c01b004204744cf892f0802041c0d7893712a2083c4af81a103ba07fc42a88bd08fe10d43fe89c688ff24bcae5852d13324d144c944358fd625440ee81af126e06844978401133e191431f89b70e5613ec4288717086a414c23f8998820f041c107895e880324bc4cf81090042006c08e8401131e132c4af899f0ad6191431f94950ff61cd22b5d2a3131207bc104859524be271c39083fb2099132e49781af126e26c44cf84f9020e06844a881dd265249ba0d7c401131e267c0d7821312be26c44a885e7125e13e408395f3125e))))) (q (q (q (ReplayFast.packedGroup 6 0x501a003c65905e21d8405380cf054e0b9c00382c3168607e405b40a78cb208a4345800705e2029c11382a7019e150c2a086af05e508a606780070c520bc405382270cb20a9c11482f3046e0bac3ad80b304ee0eec75981f904e62cca1ddc28d18e909de72e8e7304ee31d2179c7610586331a114c0cf000e0bc432c82c3054e14fc2c4838305ce0374340875f168602dc75e8cbb2a6645da06ec29f04e23072003c737014e089c32c82c3054e033c2a1854101ba02dc1bb80070d7e08a2003ce7b0ba6170c73a87e905d6001a05bc6290cb20b0c05b82a7019e0d5472d838305ce060c42d886b10220eec73a40dd8c520b0c1aa82f30d76060c431882b01b9204635f866d0fc61c2206ec2c3016e0c9406e42f3819e18a417880a7044e196415385430a8214fc1bb82f3046e090c17586bf0166193434581f914263d647598273165e152c7a084af27490bce053837705860a9c29f82f303f22d042ea85d30a8614fc2a283cd1e760d4c2a5848121c63caa35dc2f31d1918a61798f16806b00d40198e5a85e3029c1138659019e17442a185410b860bc435d86bf102212fc33786290c99204605382270cb20bc435d80b31ce20b0c15380cf0a7e16142bd8815092a39bc4089539008a11da40ace71044e02cc739874b0a7e16142bd881505ce08dc9d28e671cde11bc146844b189920563ac8cae8d7739c406785c3058602dc15385d105d639d426186bb092e1d24657875d1ce6194437288ed10d60eee15583bb1cd50bc60fc82f08f171254abb42f18586033c15382f105d62d12178c2f105e63cb2178c0a70cb207e416180cf05e60bc43c5874b0eb22d0a3c5c22701663cc2178c22701661afc15385430a820b9c11b82430c9a1a2c3c582f11d651e2e3a5878b04ee0a34754478b8eb22cca053c0a705e63c42399cf270a963c6a32cc2f305ee3cda053c2a70baa174c19883bf079e196405383bf0baa033c2e982a706620f3c32c8f5307020b0c39986298d1618a2399c77b0a7e0ed41758c9b090223fc1098c9c8d5f090c9f282ea8cb30b0c05b82a7019e0d540fc8b3d05ce08dc593832101ba37341f3462985e239721dac5430a824f9a199c2951769095613b8e9284530bc43388e5d0d1619320c1c03504fe08b2053c2f71cf101660e08622807b1d94a7c402f824a04a4055805d1c6100060008e810baa174c2e183330c5201641bd83751dce0f3c01782e51dbe1fa43ed8732805f00f401780011d020ccc02c8375115e3b1a01ec0011d02016476586291d8600141148edf05a6283a017c03d00023a04199805906f60dd47638ecb0ba617541e78ec30442161c2c485c3014e0a5c93b8e9f071234443f480b3005d029e13480011d020ccc02c8ecb06f63b9c1ba8ec70eda18a402483550a7e151476d86530f0e20644489216807b00f41f280011d020ccc02c85d30baa0dd41e78b6a807b0004740833300b2174c2ea83750079016672f80011d0218a41998ec30a7e16242bd8ecb0d5e0ddc7738183014e0164769854b076a0b94002825503b22bec5568801063e2bda12ac6291d860004740822104a90ed672f80011d020ccc35783771dce3b2c0c180a700b23b4c2a586290442174c29f85890b8615ec3f48afb03b2082c10893b1180a29540828e3c80b30004740833306ee3b9c31483551d86150c29f8545274a393c24784b11dbe3b5c16986590e921ba447888f31116226c1f483b706a60e141d8828d0516016476d40a79d9618a476180011d0208842e9853f0b86070c6ed93b1029e38f40538ed3107a393c23187e91dae04c452f40a78c52070c6ed814f03823b9c0008e8100920ccc76185d30a7e170c2a583b51dbe1fa41698cc9046e029c635806104e63a7a1dacec300023a0411086290386376c9d88e3d029e14fc2a58a5502623b5c0e0833306aa0b9425a9351088e1e2a0c1cee71d9618a40008e810baa174c29f87db1dbe0b947278ed30a96060c0e0848107b60f346a641838c52000474087db1dbe0b9429f8e4f1da6152c411803b000a09a419983550306205444783b4904717542e9853f07ca0f741e68c9a84ab4ec414a82551c791abe19985430a7e1abc3eb941e8d5f0ccc1c085d30baa0f3c0008e810d5e08dc39985d30baa0f3c7638ecb1d86161c2c48ecf07420e1c1dc87e3191a0b4c76f46af80023a0472f8333070219d47638ecb0c5201241aa8249057a3b3c1c383b90d5e233a399cec71d96161c2c48ecf07420e1c1dc8d108c53208c3148ec31d96333463082730e663a7a630c6290a7e33342348ed31d96208c706833300023a042c385891baa397c0fc8b2f0a963b9c1bb8c611d8d37560008e810c52010cb044c61ad823a7c1d18c60999b00047408629008614fc2a295f31046383472f81f91d863b2c76d8a13851a2cd2507cec300023a0463d8c1d051a3b6a411c6291d863834168833300023a0411b82951046397c446c1f91689208e74f8ecb00023a042c3858906ea3b1c1d18389192918a67618e0d05a20ccc0008e810baa174c6ed81330c5208dc11e882306ea3b1c1e7888d0422283c457c3b91d9d223629f8545032918a67068ddb1d8604cc168833300023a0429f85450c520904765828b10462824433c2110329208e6ed8ec31d960a2c70682d10666000474085890af6397c0ec81f90caf070caac46299d86) (ReplayFast.packedGroup 6 0xe0c15280610902026ca9980272772031426282331c9909ae41083031cf108d629f848f09323d1c10fc6692c7d04a601580a702523a6a0acc2cf0056001c00095af057a029c74d960502b100ae1688235046e00ac0538007000214fc2c28587043e060c34882952c96120210fc02b014e087c9b68f24843f08d411b803d014e09ac10f8b4484d708d411b802b111a39ca11ac02b007a08d473981f9166908d6053803d0056001c00082d1183a0b8411a8b35043f07e473c8e7504d619f4328821f116e306a135c53f1cf239d4737867d274a20f4247844726bd08d63a38f2481bf3d6c3ed8f6280b31f8c3cd402f9cea3d7c2a58f428057033c02c8255007a029c13582d1005608a43c581f9005e08d47a182730536037a139cdf52c96195c790423589321cf47a3402f966608dc5a1402b807a016416880cf0b86174412a84c5046a00bc0fc802b1ba509ae135829b019e016412a803d005e08a43c581f904e6037e29f8b2f0932103c7a4846d165100be63d82bd0536010c06785c300b2174412a84c5007a029c11a81f91cf239d4737865b043e00dc47888f523ae20ac2098447005e27fc06f814b016a38c2135c0cf0b8601642e88255098a00f4168826b1ba637ac6fa81f9093208d2135c0cf00b20954015878b04d609ce3b48f3e84d7033c12a878b09321da47a4402b85a2033c2e180590ba20954262803d014e08d40fc8e791cea00ac737865b043d00ae015813311ea20ac17e80df1cba02d414b8687112e38c211acb2b046e2cfa05bc3891a610166003800103061a1c17086c505a2223472e920d0c5100f601e8273014e0bf4791403d85a200f405b80cf0ba214fc2e1823500b24e9441e825509863acc231828f1bad016605b82351d6e00f472e8033014e3aec13480cf06aa17442e18eaf098a196c24c821f11e223d48eb883b1056211475f81f906ee48040718b3f1d4e38e4099824102fe01646eb4235807a02dc72e8269014e001c000853f0b0a161c170818323a61a4475787631f3a1f8c5058ebe807b02dc72e8033014e3aec13483550a7e39f4167828305023acc6eb84691d5e198c11a886511ee087c75b826b092a00f4758426b86aa39f472e80330cc608d443188ab019e14fc2098845088e3afc6d086b303f21bec37c8b3e843f1cf435c84990dc905661818e3482530c0474640b7816e04a434381591d260a34744415984fe0a0c78e4129816e09a40538bb5025205641808e9a82b30a041808df882533a341408de6816f001c0008129016e09a40538159044a583410f8df9112e0c0c6e7421f8a8215140218c3682b3060c134828b051e09ac0fc82d10066033c1bb8f0f1e3a087c0ac964104aa391413b8f1a84d709ac7934277816a015c9008403234d09ae2e185d30fd2033c2e8853f1e3a09542628f1b1e421ccc3ed84991b0909562e8853f0b864e9441e84610985060e11285430a821b14338864c82531a1c094828b051e3c72094c687025237c41468de28253001c00080430a8215141128061004e031434381291ca20a3472241298d0e029c09483031ea904a6053828d06063c8a05bc0a7000e000411283550a82151473c80b703061a1c739828f1ba6010c0308027018a04a20c1c355000e000405b80a71cf209a41998dd3051e39ccb208129860638c205bc269044a150c2a0853f006a396c1678283050239cc6e996410d0e11a47188e6f016a04a4331823510c620ac06f82290d8a4b12053c0b7014e399a05bc007000208940c180b726a6210406782ef05e202cc1db82bd006a07e413b82f90306001c000822526a6033c42082ef016600d415e83b705e209dc12a835507ce22648e794ed1d190956135825484ef0d5413b8e7d045a218444d83e685e31a2c1da838284ef09a4a7782f2816f07e413b82f10306001c00080cf065e0bbc05b432f844a02cc1c183b50d160bce73e82831d650bc61688183006a029c1aa8e45240220a48e794ed1d1109de05382fb1c89060e0538f171cce001c000853f05a207e40c193531c8a04a4b5f84808307089436585430a82090c326868b05f23aa2053c2d1014e001c00086cb044a150c2a081830d16193411f82430cea0fac94194b48307029c00380010d9608942a185410306193411f82430cd609dc60e4183814e001c000822506aa15042a2868104ee0eec1db81831cba3acc17981f90066227444d882b10ea480471c80c526a60b841208eb7004e1d1c02e832f0266375a0c1c3bb0d0219ec05380070002060c9a982f905f639220c1c277000e000411283550a821514170823704820ab4013818300ba0bc40fc8e731cea374c3a3865102660cbc43988e90d2d0bc62bd858903b2299c17c95ca83070edc31482f1113a20ac17c818287771a04053800700022104a5a82e1046e0eec31481f905f6284c728462985f638c21ddc2771cba3acc71c8eb7006607e43a3920110161ada13bc273051a3aca0c1ce6b10423922053c00700021b2c11280cf016e0af41c182ef014e0ed4345829f04e209dc1be8355076e0ce41dd81831cb639f474681f907162c921ddc86111360bcc17c82f11cd50bce72e82f183f20f9a13bc007000208941c180b7019e0bbc1da868b0a8a161c2c483a51db908a673a84991cdd02de00380010d9608941be8383296a0ce446980a705a20372053c5430a82)) (q (ReplayFast.packedGroup 6 0x2e3c5af8e5ba892570272acd252472235492088011d7236c253ac80114ea2b2457b85e7041a2954728c50f212139263fc8e491c7634a45ca942b180d39264008af917223924726d33317bd392691c88d5248245f475c8c009c8b504c9ad4e3d8ff236e271dc7f915f9246e48d91689c73143cafd86189c6b0ffcb264e31a6c2492c156915b0672226c63393fd248a07bc0dd92a30796487c44b919f258219b49b4478b91c220c43c54e1baa761fec92593e30672491436582ad0bb207c440c930928e649fc55a8ed526f1385605282a49c270bbc17395712639383eb0080dc9b4f381cb0043718e321c6c6d340c780d216142ee8371018d0d2e307834f069657743bb968e921309c413a804326450fae1f5890911dd3836a3184831bd537e62d192e29be314fca3b95969baf56d41638dd69bdf1dbc3dc4deb8016005407d4de7858e3e326f1cfc51ed2070c7fe4cbb881632ea066c5c50b9203326edd001059243aa6ebd5b5058242ba6eac409081613740834dd39ba6375416082d32149375685982cb2139374e16682d91e51373e6e78ffd05a6404a6e7c2dd05a2445a6e6cb1b021a2e126d0c33f23553616204840b020e14846974be1a7662f845f483f1181930de05f8c369ac702fc15c4d2f89ba4d4ca0084de99db2c746768b88999b4e24124499f933e3f5a65acfff059a3f52652cca521ce0b3484f4ca5858e0b048544ca3994632d465584fd194932ee2048b41020d32be11a801d001a17eca448b270b524f4a64ed2652c85008e0088023032a3d4a64dc01f1c352cfe59f917307ea3032646d43f05a20b047fc4c83991a320c83b4c8da722320e1b4835720e931f617e8fde98d7318470982c91d89318616082d11c1d315e87882c105a60b447fa4c4d803a003c07d4c37807e03ea3bcc53f2d090d1e32587b1004e0d1c3bc4c1f9906322c59d8c7d25b62efa60dc3f5176b0fb46974b418a42137a59fd17317d108ae115832921512cbe2d58b2a893b13fc207849c965717ec95d93cd2dbd2c9e2fd856886bb0b0c83a908306ba41da556c1b303b216041d04a13942641bc87e836521ed284e509907306b643e2509c36d06ba41b2507c3ff17d5282e9e692528eaf1afc3ab921293ff0c5482248f7a38a55ca47ad23915b123ce90f868504e123c600e800f01e523b60d0891091d317ecaa948b7801a52ba457c1d30082064a455c0a3042d227633a93ee913716242c383a09123010c122412d827204b47dd488f8c624d52446c6ad22c21ecc92f488b8342168c7d04875a7f61006287840090e7143ca0c916890e3143cb0f916890d719ec90e481990320e72432d2452a760ce440cc68b1031218628787548f971f2c3b787f690bb487c5da485b83de0f32422c1050356528a420c7ad10131ef40d5935c8de717e430781ed01d2121c40485dd0e0a1bcc96c483b8c7a307a417c3c728960f32415c5fd2b71208e5db83ff18e520862ec81f123ba131240cc26104c61ed4ad148158c6a092a405c1b12b7914de38285fd0a6d0a061408285051642c2140d115050243022a8c17d0aa120262fc93c68f87002c11e88a28f170354968474d8a061d323afc54b0fb91cde416882f238a236cb5b81fe8e671f3c1e846fba4822374b6b46e9832e53fc1bf46e5856e500415a81f30bb91aee8b18faa8d730ad485682b68d6f17ec8c446af9c6648c4907469786ee46621c4c38b0712442a32ec0c5023919663188c568caf17f426146518bf24a220b3cf8f122e059a314c5fd097d15063cc925a893316647d48497a862166c2cf8afe88db169ca44442980164df21f3c6fd01de130a1ddcd630c310cbe12c83a4846b00349ab40df846a037c1ee832e874f487c1d343b5a60e1932197c7cf19b6037c1f1823485e71424aea42f182f2517216dc1e92ad108d65a980df0f9e58a206fc23501bd0b3e334866724a50a6e8e288d52c0508d611a87c30f9e0a361ea8d5c8507166c6db427fa57209aa13bcd6304d509ce1f991c684d7179c47542358f86341a119c5a71f5108a62d58fa8843f02fcb00415980ce5212094c2e728823322071c23b05ce0ba438180f481bf1f0c5d240a78a8a599a02cc36b06d223fa01ed1011c763282015c02b0e7a1d247a6402b9eb61d0c7a44007800e00ac29f803c808b150c29f8058807b0e0c3f18e6c806b150c29f879a800f0d5401e802b006a0564094822d10ca23dc431882b014e033c2e885c305de3074003804501c6087c2628229195e1a9406f4229892e12641148f3f03f21da45a1421f983a14fc33480df091e125c10f84291ce21aa40fc8b4281bf19742a1853f05b61ba435c87d70f36037a071c0cf0b86174429f873d0e9239e47a681f9046a2cfc07184c5026611a46fc4045819e0bbc01a853f1cea3d6c0fc804516861d0c7a4823308d2087c6fa848f0266038a119c53f1682150c7a1802f0cc6199c3cd87d72859011606785d10a7e170c3b486a50d523d2426184290f162cfa003c03d02b200ac06782ef183a170c1aa8035025208b4431882b014e001c00082250ba2150429f8545046639d47ad8f51104207e470a8e5516820314152805d004e011426296bd1e8508ce01e81590056033c1778c1d0b860d5401a8129045a217443888631056029c0038001044a17442a0853f0a8a162432e936d04d65b64404812501ba) (q (ReplayFast.packedGroup 6 0x1cdc1098d488337066c1ee8db28337360c1ee819a8e2b0844004cb9100122014004820f0012200c57c80090ffa36e46d88c03209a36da21ac7c11f9d09ce0ee81e317cd066e1398c04801300245c84023875e066a004c0231002008c57e80091c762bd41418d830be22bdc28184350e2a42445644715a546083407f8a550cb70c9429ac0d71f1510d60048af500462a2c71d40098046200457e8023086a1f240f783cb06621fe41418d831b5648e446a887f248200241068a5501ae14d46da8d31034a1eb41fd87f307320bf41898f8a8a6b0a0c6c18a550a0a17c46dc90911a49002691c88e11062235c44f85a30be24a8c9fb820d01fe295406b85051f1604f403c807f00e60c944d089a3001233da24dd1130a6910d66d580230ff2399c6dc44158f5a2322011c023082a2bec1f18abc882b008c20a84351b5a349c38a8cfa886b2d04011caf91b6e36ac2d1841500461fec69292fb1b71008e57e8023082a36ac403923907ca32f446c884303de1f3c9f096171caa08346348a54882b2be41418afd004610d46c1820d14aa035c95180ff0be236ac282956d0b46235c470889f106204f403c807f00e62d044d389a919f600260b98aaf093616ec0ef81e1093e002432d88ad082910d610681bb25464d8419c868d2af24bdc50a82370f621e6c1be86371c61008e57c883b004636ac91c88d5238a2e545c984351c992e4e60392f11a5120ee0118dab1076300c57e8339135a2e4c94f8dab2472008c46a91c50b46068499580ff2a0a4ccc0d78d96935b175c2ec83ca907726b441d4b93900e008e57e82830bfe36ac0118b950ff62e4a5cad23911aa471472e8d2697272bf414185ff1b56008c91c88d5238a360c72f923911b623f42d18bdf172634c2011cce12472236c47e85a30506360c3fd802319f62f4c67b8b93a59206845c7932a8047492c9638023055a0abc4328b9324fe18dca884b938672226c92587fb0f6a54ec9638e87215a1b2c40c891724fe2ad4883837d008e0bba5c7c5030db23a7a41fd5d3107e242a57ecd4d15fa3a9c4008db695fb36ac75384970506360c57e8b93171e528446a92410ff248dc5ca4afd9b563a9c24b82831b0639e457b8afb2942235492087f9246e2bf273ccdab1d4e39ec73c4ea797220f746a64e9f85fe0c543a84e89ab3a2952141c283100a0a0c4018b911b620a0c1078c03050636dc10a8a552b3a3a2274dc1dd11913a4e8bd930e9d1b1ef4b384e898ffa36e2740c7fd1b550a0e2478dab05062e4273ed4032b8119fe28795ee8adf387446a95c10ade15b433f4e6f8bce49d21ddc5c70bae12fa141ce6f041639f452a82831d021fec2f38db10776300a740c2831cde082c7394e7d842239ba739cdb925b6300a738d5ed27310eee28783ba98d33494b588c689cdf0a0c7378e711ce539ee3fc8db69ce739cc73cd23911aa49046dc92371b6139ce2f3861115ee2bf491b892311ba125c30b4e6f850620047374e718ff239be1ee8db685072e441418d4c9c735054ab94d958dd65922678c09b0539133eb1e91f921bd0a0e6c184cf0416300c141967b036633c4959833927fa491444d8c67243e08446ca8e391b71365652a8339078e1f2440092bd112a234478082af1cdd2256033889499e336546784e6f8bce36c465e8e3d820a143c19280d52d01365671e8d951c730b146db4d958bce20046d88845842238e452a4283850621146b6c20b180521166928db9042229543fd8db10a1e2112141c20b0506300a38bc5252a450a0e2f381dd0e2e0a0c1628d268507322493582828e2f200469285e70f5a3224a0885a11b621c4c38b8d6d2b52365253ac0f12af9133e2678b9092af1c8427b9614899f35342678a750c22360c4ab81bb25460834678833919024d8491292f7078e0e74157868d0f620314033927f023a1e6c339866d230a201a67cc325062d2d061f18cf892af29d42678af90c22360c91c88d5238a39bc19c8c81073a226cb3d8e671682255c60387cf0f6a4b1c85688651d0e4f8c11b89170bb20df4078804f24d2386c10b4b41a66203fc19c929f11360e741e38c811682201ca9d92c7215a219474386cb261249fc11b81b723160df40ca804126f12d0607f87fb035e04146cb8a5509062d02737c4cf19e333e4670c3e31b6d26b667c933307c6301241dcdbb07c633f2267caf914ea360c41d8d4d0ff2200495193f7041a03fc0cb8a551b7248e446d88fd11c220c446a9241117617f42f389ad19ee1c644bb850f064a133c67096811e8a33c24d6d23911c220c446a81731b62143c192871912ee585483d8d6d0a22365241dc7f9107635449998be6907748e446a91c52af220043e487f90bfa399c60389ad266206bc07f81051b2e2954241851709be56eca318585087e20ec94491751f1e03b42614e67a666300a162c5e705892d7e8df82ee95171c6454583ff1bfe2354b01856f0ada4c449e74a7594ea399c5af4e6b81ce4b52733cd4d1a4a2e4457c8e6703de18447358db71cde39c440387cf27c2585c72a83e5090139c691c88d9108631a4b58820d14a939be3fd8db89cd7168c97d8db69ccf2be491c88d5238a397e9788c029cbb4bc46024e55846e596c9d1821b05392d7e5c88af916be3492724d46711a92d7e91c88d910865acc67c4a759c9238f43088497100229d41068a551caa) (ReplayFast.packedGroup 6 0x3fd415246e380861b8a6cec1790011362e19089e482ff070c0bf4d6585be4882527c46123c11976033865c8eb71d6c9c94a399472291e2828d64947b293c5234a399472140c51e4a39948e142451c4d678cde4e2a5bec0d916f9330626a91a4995b511c27284412a1d2e0e38c8b8289e713cc6b384ff1af5300e27f8a4498031c6438d8d9c976b2ed46ab4ba397ea30046014b8397461c6c5c64b799706103c5bc49a18d8a511c07e82ba8dc31b846df89a11b151b863708cc10db232b2525c0d501b6292a836c6350c861c22826c6cd0fa9404e15e91870fd2431c6e9500183264dac9a44ff9807e5aa27fac03f22891b8636d86e11b0d3f5e5de8cbc9ec70af47b14c9d8fc632727eac6352d413e862d580089f1716ac95d93cd2d592c1e28b84832aea4a22575caeb160e1b845734aeb8db61b745754f878f062c2a7b1d601288255c48ef47239c621c8a7afc7310a2211c2636ca05064a31b27add45705493d667c78027233e46b27aad59d1a613c3e8cf8f0e9ea30ebc1d58c388f7f1ef43df8d5e9e9b1ec41a292f68793146c1e49154845316ac0d9822924b61ec43b983a09e93033c9a64f478f06372a197c7b7065d3d1602584bc9e871a4c1514f41922e455279fc23b17cd3aee241851728c63aea79dd62d2ce93cc619c8cf69aa335443264bf7ac7a2fda796c23b05dd3cae15791f69e53589c2ee43eb985e0faa089c107022632ec4684f2783da0822774cee9017632fc14e4d4b81aa352a792c0f90bf252b2791d3d305dd3c1629f943d1e0a165a78ec76905453c6e11b829e8d5b0b3c3564e938f9a171cb7685ab031e3a4a78bd25d23c1116e22d86aa85431c6c1504f11a7d6148c9f6841c9e1f4a441e64e959baa3a52780c14727853ba60a28f86808b19b402248118eb2204201ac66700693b9e1bb92108bdb17b4a0e4e318b5638c2771c51b2759024eabc80928447088c9df44178f2e5a2a16ac2d5082d3b7e305954e9db717d42d382ef05d202fcaaa4ed7a40a11da769c259073911b63e89562879316443d89364874f17d42d386090a7e522c23688a72a9607c40db83c90f6e0e9a767c1f3090e4a02765d2bb2dcd3a2e0f787cf25463a2ca9d4ec7820a04245fd4ec58f32552a761c3dd1ab13afe16786aa9d7b06442124ebb9cd6055a759c1871dd13ac619c92f69d5f1c04754d2e725393a9e24291f689a31c842684e938a821932740c3dd14bd1c8e2928e812ce5066e39182af03353a3e30587b72b4115ae27c87210ad53a262128f8e9d03121ca3d84190a4a061cb1a4e7b87aa342273cc3dd161539ce1468d069ccf2c2c9648c129cbf4a4c92f4181a50e3712019c033030139766e18d2b18124bd46e04e558f26461a726c4f715e10e8e0de825707450f268cf83c90c9938ee08385211ba90f9e29583e69c63063421247339f1e009c15687329b770f1ca2783cc8d9358ac8bc44dba4361b22034c06909b619726dcd19f2675108621085669b6f14fcab891fe9b6b137c083497ba57625ea6d9c14f05dd36c620f856695931b645644dafa3fa1c226d6c1db03ee55941044dab8b064d6a6d4ccc901aa297a670cce106fd21de19c924b073a4bb444d82af243e21da12ec2af055a193401387b704b9365e3ca95a69b0707740f18bea9adb16bc9474d51855e0ba26a7c18b04820df26a5c0db148935262808d8a9a7b01341774d2984a2349e777946d21ad34963d6941099fb03bc9c34cfb803a03d220dc4c10986106c9b74cf7846e2854670d2bf06f932f62cb921f2c9d31a614887529867071c07f96c68b3b350c2ce8d3c8447088c110829c90fb06f448b8f8f10f930c612c829e980f0944a3690d895371c0c54d4c058dba1b6c6c74c01881e2fca5ffc15305dd2f9e31886a51ec12f7e7ff900906223f825e9c18b2d052f263898afa972b354c1ee8dc0972706ec7434b9182ea2b0a029c0eb00a52d063da8bc895f72bec92f4afd8a3a462c35180fb02ad2bee2ca935a95f30ba4a8a82ea89974884b004319986a30c42658c328543042427d831902821d4c127807105412bde0be945c95c30424a7044f189e22b8257ac71b1d1d2b26281875095171c6c268c10909a129560ee83ff1d25211606b94508e2b13b49bd81ae8be31f6c3a7400980122e420cdc4890da100260cd8d6d0011066e545880103350a0e8a181050e6d066e1418d830012066c2f88a8b0e2a295456481dd041655b446a91c50ff621145c9926b1a492b260d9821114aa035c2828a0702d22b2467087fb19f60b1467e4ac9867216c455ec7b107412a2e004820b18060a0c2f887151b06295428280d72ada238441894511b6121166dd93d11a4d20ee30888068be320ec2f888449353029445149a7846e4da44d1d49b05d1268636e8cc8908b3a04004820b042608446d48bff1b5a3a246d7419b8012082c0cd483b900a36aa0cdc83b1002066a41dc19b108a2f9c41d88051a9120ee6a7883b058a3542422c19b100a21143f58e731b5521166dc883b8ff6066a2f8c8031b55066e0cd820b001109ceafd956c833709cc0cd88030be2352c60092db1b5117c6004819b100609cc1418d830be220ec5f388451a9120ee0cd880304e61fac41d8e7317fd20ee0cd827310064b6c6d542739b721fe40cdc2730506360c2f880090e2a295406b819b1a962f9c283810528a2)))) (q (q (ReplayFast.packedGroup 6 0x94c3fc80e0852738346b3923911b2210c2d18253041a0a4c7458edf046e24bc4968a2b14660694b3c87cf27c248a4157965b068201c49f581c702d20e0c33391c32b3528fe3268395a4ce4e0436586bf05d10a4e1298d67041a1fe47678edf2472236c47e88d91086235443f85e71412297c5158a33075a0c8c12881a518324f84149928d02d20cc451f8009072a51ec3d38a4924be1c4c5644edf972628ca767c253041a3a2e3fc8e809c1b094c10687f9142e0f9452f40e187ba03826bac0412521359e10689ce84a718441294c43817a484a243c4872b6113ce6da948089d313cc27444d7824a135a597c149240124360de958c83371f4c0cd49099c1a469a371c2950dc522c69438b2e904312e46b3471f9886000a12ec22504b91bce00f8ece8837579420d45c1811a4c2a2dec53f0de516de2e4882089b7183c74540a7814e136a1a3c649068d031e2c580c68af309a448442338bea08ca1e0c77b0f2e4c4217ed6b11a1d0bde1208383008e0b9a13fca9b05dd094e403890d1dbe08342de82bd05ee34c46e381a524722354920887f11b2168c3eb860106aa1eb42e083fb249a1fcc3f781ef0f921c8438f85b7079615e4198839905fa0c4c1298a5d04fe485445842f7841a4fdc0dd8dc724722354920889314ba35640f187c107ea4a843f894e30f4e1c4c6cf83a106620f0417b830d04fe14d46ba95a91b1916f61068dc72472235c42488d52482183c7a18d310f5a0fec92687ef03de1f241e685bd28021de4004968914ba0354663524d8b8235627a1d3f71ab20f646634edf921a2c12722c4eb15dd21861928860921b201c486924c9387143c9a4490d841a48e446d88fd11c220c446c884311ae21242d18e4514c20c9428789c3263a31e47a1823717ca30bc389871b22f236944868d5f03de1f249148edf00e252e46c8490d846e0edc0f18edd02d2243494d80cf1b221c149b44f438a1e0c9466583d90c2a59fc6af80ff021201c40f787c9079a4d6c6d294010b2606e47a149c3841a39144e389c32472235c42493f70f1e06ec6af81e307b2332c9a88a610a1e0c9491c88e1106231e403e91e510e652e46d280ff1b22462c6bc8f198d664b4a722d23911b623f4470883111ae465c46a92410e3248dc75c8f191456343c192850f19721f243a886930da64a74004872b0bda1dec20687e90bfa345c06b8535257a52e407f8d1500e2391278cd23911aa490491b871911b623f4470883127ee28cc192850f1e324d549918c48a6ab48e446d88fd0a1e32e419288d5248248dc38c88e1106201f4970869510e652e46a28d3901fe462c6a04f198e3248e446d88fd11aa490491b8a33064a143c3a886d311c220c42d18c9f1e321854b3f8d41021201fc2fe8d45256e34e29a8c237065e1c049b48dd1019e18ccb448eaf001149369268b0d041a4d362f389cf1ca22b32926c807161a08349fb924d15b14d261928be4a49b48dc49188dd1cde273a7a1d50f1e8649329a1c32513a104ee13f86bd02754cee97d8d30a64f06ec34692a2a64708dc5f2531dad6234d2914c2371146542498e4c2f81fe48a4a844be58ea61d4434986d3054a2f94177425f985e097c98ec1b926b54c4639580088c2b179c06a850f0c294c062d1883e8cc30dc433052b7890614448c592b72601112629d81750bda232c22481c6a61f4c9c96e52f9858a2faa793d2fb1a1d1f0e04b87c292333ab479382b28df7244c37d8918a5ef57dc8b752e396d6343c97a8beaa0c70ff4831512597964b6c5a24e7da0fe44942a5913495db168473e4869821a2bb222ac0830a121a5422a42938106184c34a829310d2238284cc4f70e36426296ad47305494b460c792d0884306442d484209b6316a46d852d18bf2557a962d3b7001135fe0d78d7e893b0414192904482ff035c36c849c805b00b40bf52bf9b222ba45fa938d1a814af603f9524a35346a405452b980c202b28d4c05f00c646a294bcc5f16394a469bf9074a51f1814698459f8b3e05d40e34f659cc2075a7a0cba716d60fdc58e4d4d8c6651e2351cb1d07fa2d8a2dcc6a31e8112862dc8f2f25f212822b9cd3928f63532283c63b0c7a1f5220fc5070dba15ca1e4c41f079114a62948e830eb2375209bc131026e3d9209ac1351f694a0e5d3872117114a065ba808314f549fe0d085a3265537b635f8deca42f18c490b5277837e3a4293acddd0ef148c651e8a56a42f18ec3874d698d8a0b843388ccc828b0514a3844e99ad235bc6c384e91b31484e47881f4a4070a7c14e86812a413586901870889e735842794db58812102c6da52118d8a484447148c3802a230a908c7c90dc9480617280bb26e947fea61917501f1477e14b89078cd6241a8eec76f2241473e16f8e06a35b1a2cb074dc98c6218cc6e48262a34f002cb535189857a0ada090c4190241461605f82df197d3eb602f8faca2f7010c8cc517383ba38e28a1c2bd01e54406a008731243a4d4c880510b848e09143199388a20f17249dd46c78d8e1cb2880c68909bd135e28684d6989f13ac62750fd84c2097c318800b049143e60848da2a1ef113c69c50f1814a085a0ebc1d703a2165a86fc6812439430600a800d015942962fc82cea13f1f5496c94f10eee0e049f7509d857a0ad2848c60f2d3141d69908208a0e70a7c3458f60a0df0f143bb83529feb) (q (ReplayFast.packedGroup 6 0x235492085a30fae179c3de865d24522f9c3e692fb245201c41068989145603a468b850501ae06e409e830305fe1fc2074d57903de1bf4a6b936901d203c40a290748f9b08dc0048997043633da32ec7bd00e6056c14982530bc648e446b8915232e2354920820d0b4655e40f785e71d62492ca9592a3248a134479887a70ef6197400980090fda1f7438986d30f4a269a2f1c7fb26c2178c28a4727a9ae00222f1c5a30e4d094e039815b264e097c14985e704a61f3410687fb18f234d453083ad04a20694190807d0bc64f5c8b28f851b22139c27c8d790dfa36948c59373254d1f363fd851587ca332a129c15b0526168caa387cd041a4bec470883100e64c9c12f85a32af207bc4c48a2b18760c8403e81b91a2e1bf446e8d1f29ae0024129851491bb1c8497042538ed2238441888d91086235c0ba8253038e06746d647cd8526168c0ad93270e4f4bec311c3e519290a4e03987fb052516f608484f90bce035418e96808a2b55e40f7827504e252fc120862320e90a4e039815b0bce184458689370f7a0a4c10689cf09a22b34a1983fb25f61fbc2cc85a1092e248c57188dd0d5255b430c8ae909f210648ce8af089a3056cabc87d726c254ac89f8f4d0ef60024afe85b085272c34993825f15422b3412883fb21b20c846b341f7847a0e0a0adc0730ff6038c1ee829300e607dc07183dd0c1e06ec197820d02b6134411b967b2472238441888d7122a21243eb85e70f7e263c28a877b0fba1b4c9b48dd105d2033c36585bd1a723fd4285807f2ac21da409e82ff060645222dec23705d24da405f87170d52515c5e14515846e0e0c1bf816902c20cf4376936905d2033c05f956f2be2011c826944703f603d40ed956a89a30f74235c3e5193d056e106815a83ef01cc3fd80e303ee0f74149c5a31e4e357a0fbc3dd1abe038c106815b2472238441888d51176235c03983dd041a06ec4c78c49064201f40dc8d4107ca36b464f86fd03ee111c2928253001215cc92c84192dd206240c887990f2216f47534253a32e2124b448f490bd907de62483211a7202bc268850b1a8a14547cb41b98a0a52e20adc3dd1465038e1ee8ad880e7094c3fc80731b8a01cc129815b03de4f8c69880e3024a06e40fb81ef27c634c40d285a30f9e55e43fc923911b2210c149965b245201c44db81c702d20aea149c3e5198d07de3e781ef27c64f841a096792af21fe449a81f72cb60abc156846b245107de1f28ab083732c1491c88d910865ac463a415b80e63b0a071c073041a2972039c2530ff20a4c287892d00e6038c5c9815b046e39bc47088db106223f4393415b8a1e1f32071c293064a094c3fc807303ee24b414980e3046e39bc46a886f11c220c446d88fd02b6143c6178be522f23b740b481b892674d6445141b98b460a4c49682531cde236442180730a1e1fe43088d33037206941f681e3038e4e3c81f415b8a1e049456d9343159e0fb44e18c2f207e0a843898313061a2bcc86c8cad21d1038e73788db11fa2384418823702b606ec19787b507420cf4b3d8237024a1fe449c8a3f138618cc389871b1ba258dc579866d235e045417b80e28f9b2c2c93788d9108634ccb588c7683ef01cc14982530ff207dc73788e11062143c0928c77064a01f4a5c887323ca363c07f8da323163c646bb41f78ff22c2a039c92d0526143c129857511c2236c41888fd00e608dc0fb8b930e4f0c94116446ba7d635d415dd679055e4f841a093eb046e0e0c89b87992386397a116cc2f17922f920fbc293064a094c149892d126601cc287857507ba07dc11b85a311b623f4470883111b2210c3088c2f17ca06e611b91791dba05a4389860f1a1e069438d81c70b4a35140388d39087251f48c58bc3114658b423586a70372432400c8f0483ef08dc287857511b623f4470883102b70c942878be50e264e04b1b87cd01fe5864a97887080f31e640c8838280e724cc149892d057a094c3fc82bb2cf20c949f0833110ca097c3e781ef0a1e15d446d88fd11c220c446c8843024a0d5417e807d00f201ccaef896512ce30ec0d2872710e203440fc81f728b2056c4098863045a25d47738e371ad2420c3ed907e92eb42ac1c590968e4f03fc0848afb18c61c4c8c58a1118b50bf62d1850f028621cc0fc8c3285770f744998293125a094c287857511b2210c15d82fd18910aee287857511c220c43da81bb2cf62d041d0833d0376143c4c78c4900fa0cb40a194b910e647940678d4101fe3514b1b82090e4e1a2c9ea81ed15360aeca934933852624b4129897507ba24cc19282370a1e15d446d88fd11c220c45f28c2f0e262bec56c4933846e143c2ba88db11fa238441887b503763ac4b3d83a1067a0cbc1ee8933147e270c19286330e263744b1b8a9b01fe14d45694975925a094c1ee829312ea2b645508acd04a20c9412f93e10bce436486b8c69019e07e4834837505de09c4658c665111931a6192850f0aea236c47e88e110625a040a1831518d125d60dd8e8715b124b61298293125a383473788e11062143c09287f9196233244df89bd1b52357419589752392050c0f787cf27c259e407f807100fe01f41a094091aee31dc36588d3217532c61298293125a1fe430783e5193e07bc3e79679090214fc0929401064a17742fc80f90e1a4bcc6584e0d8ff22acc1f28b0a925b) (ReplayFast.packedGroup 6 0x240cb872b0ef659541b7823b1e1e26dc32d89988047068c0f7813b0f920f3433c85e3247205cc13e88d91086008c26c82af11c220c41e58345254603fcabc81bb041a183c41f80090bf618bc06387b71d2231d44bb8c54907f48e446c884302e6008c395877b18ea5954192853518b513660f787c9079a183c26c427d8bc604ec0d181ef0f920f2c1a283cd2af219e40dd820d00e6183c13e832f09b20abc3178009032e1cac3bd892f107e0dba26cc7c928021de418bc3df090109f609d81a30cf208344498a6103de1f241e682af0bc648e446a82a707960d1495180ff2af206ec106860f04fa00242fd87790c5e031c3db8e9114ba1acc3db886f01fe237426c8691049e1c6418b8323141109f691c88db11fa235443781730bce1cac3bd8a5d1412595438c83af064629246fc83170a0609f43a948938276068c0f787c9079a4a8c062867900e6183c44948dd92ae2942449d401056e442c1e4c7791eae065c1b741a38cf20f546af820d0bc619e409d807302e60f5491c8a3311ba59ec44981bb065e236c47e88e11062068c2fd860f1ab2263c38c83250a1e1d444e186d3047608e497383c90fd21e3432684890ef24dac90d8c8283470f540b98009032e356419281a291bb48e446c884302e6008c1ea8c4891270f7c1ea8c9e8cf304ec4008893027607bc3e483cb068a0f3495180c501fe55e443185e32472235c8cb81bb00e62374197921d125a0abc3178009032e05d439585ed0ef61034b2a8679126a196c677467992fe33a4380864d276a08ec33c86a719c524d60ba8719064a4202317c62f0bf61c0472a864c925b178c10680730c1e50040e682b70ef212047ab8009032e03543f481750bfa03e47e282d31f952376681819f1851224e2f180731a1248e466d88d5248248dc6814873847619323c0ccdb261e3342364d6b119a1067e03e832d10e504ee09d8dcb033e04ec3f885e32472236442185a310761b240e48d330bc648e40b983df199207bc46c8843041a01cc2f381bb254603fc2b58781065e3d343d28da3022a26fc3f6d5791e1e1bb4a6b86a504763d6c17747a5aaf200240cb879f0e560dbcaec883e8f03008c63b46c980e6341a0dad57903de06d409e932087931cc436481932101068e02c9076833f04ec1068a5e82770f8c09d80731a1104f6156882e82770f8c3f888930bc6168c039883b25f633440f785e32472238441888d524820834039860f0bce06ec95180ff0ad604ec004819f0e2614fc4c3898319e61e9467580d70a0a04f48dd88dd0b524c1c1e4419f8f7a1fb44c3898319e61e9ca6b915519d646eca418ce48277179c2b587bd2472238441888d91086235c8cb88d52482168c0ba872b0bda26046798781081a23740e38577033e068c1cf87ed060204ea46ec07100fa46ec61486a90a3611ca449c3e310c701cc1068a208fe31fc40398e728fe301cc1f187f09027204c1ea8a3290270f7450d45e390261fe42f146518a7e1942430c6c92d9d204e58688130bc608349a6886290272c346b3881303de178c95180ff0c1e1f241e5886110c7200458248618bce15ac5788e6f0a1e1c6419288db0a6a5a0447e8ae9019e03543a8848315661b4c3bc8b5f1055178e58583e30bc520fe11d8f0e90272b641ea85e28fe7055423747f187ba336a3f7c239114513c63f784f709e11fbe577850915bd1f363e685031c891f3657384f715c915462f386110012125c7c385508bc701cc56145bd83920f5468742b5961e0f8c5634293ada220ba13fc69310c109ae8f08f2282e303bc13f416bab4a52d49c040f18f2e2c9c8e9838281d3238c94e407380e6200403987fb01e2372c039826b02d608dc15a8be701e2179c10685e30b4648e452f88d7232e0a4c91487cd052648a4038923911c220c446a92411a6626fc3d683fb01d21fcc6c7850501ae05c4181813c856b01cc3fd80f11b9601cc135820d2cf606ec0b580f10bce178c2d1923911aa235c4499241232e0ad40f78eb124964a8c92283391e621e9c15680ff00ce04741e595cf00121eec95287ef0fda24c438983010f4a14d44cd42b59aba1c94197823703c61f04b3d89bf07ea4a8437687a705d24fe41d0416b80e6200403987fb01e2372c03980f104d6178c15a8cc9041a297c06a831d0b7a05ac69983fb1aee368c7ff80f9231656a49d78ee8856b33240dd93612cf60834197872507b2264451a80d5063a16f40b58d471a763b8c15a864d047e374ca2086f501f11c9619e8abc84d701cc400826b00e603c412946f78c66090c268c6f71ba109ae0398801041a03c4268932704be09ac55189d1255e2b3a32ec25107f643622f1c0f11615134610680f1161648e446a92411aba31dc52f87c107ea0c8446e807d0fe2368c0b88f950e26363cad480ae8527168c2f38d5d261e34ca135c5a31a66297c41f8c7684a71fec6e541b9900233220b8d167297606e20b5c26b297655820adc3d9146904068e988bc81e3094c039815b0526178c11b82bd2472238441888d91086235c8cb820d06aa1fec2d1957903de1f5c2f380f114c2271c4e089c509a248a45f38d3500e21f340d280e9038e36440b4817102d6141406b81b9070604f43c883030212040c08082ff1e1e3694409869f0e4a218c8a6955b219503c6129807302b60a4c2f182372472238441888d7232e))) (q (ReplayFast.packedGroup 6 0x51842df85b08e9f008c60a8c130422008c4af80090b36179c548861725f61cac46b8be30ef6465c19c93fd248a319c960889b19c20e042dfd0c9009a098c0ca81b7243d00c6004874f22de23548e281dd016a00c42df88df14551d3e018865a8b7f11542cd85e70c224acc264d22f06f5115630884058046085a1d9c21706f70ce49fe924518ce320492581b30f7e226c670921f100e0cd66b48333230e0deca9b4031842202d4018845504d21014004833522de23548e281dd06aa237c8b788d7232e212446a91c503ba14ec2f386011a6a2b343fc81a10e565a2499885ed12e234cc3ec83e5006e0ecc2df88890922209cb054455880a002419a84551a6206ac63a84c91609115619a800922de23548e281dd080a237c22a44c9875a25c222ad16f11b623f446c8843116623548e281dd0b3614ec2f386011a6a2b3461d87f902ea068439593311a664b0c3ec81c708aa1f6c07f85bf05160a4468a874f08f6132476a8d1e880b00248b788d7232e166c2f38211080a1efe19c8ce124963cc455a80211c8d10163088865100e4fcc1e08b0c866b08442028009066a1f0c0048023182a2a443e787f90e563684609877b032a0e0c1f29242866b21cc0118334880b002401185e7080a0ce42cd861711ae465c6708cf7156a4b1c4b044058046219460a4031816a00c43df80090b361012364c04300820e0a018c2110012166c2f380b50d921efc30b88d524820d54011881f006221ce0118be2903f2a3c75c8a868fd7008c60947bf8fd6002430882110f7e45bc46a880727e60f0440ece3516091efe3f58611100e008c9f983c115211b263f5862b8c221f5c40344059d924bdc69843359772532c54840e19d9238d4698408990f60cd4406405b844e08846704031a472235c8cb85ed11b2210c0ba859b034a071c0188c190e56197c46a853b0c021eb422488cb00b6022440e881f114a22e420987870c56248420240b5816a1fec07080b500121e0451988011aba08443df916f11aa07742cd853b0bce18042df88d91086235c8cb884911aa47140ee8ad902ea068499896890bda071c07f80cf092201c49158d4081c302d43fd88730d920382439c0b51002038405a87fb07e621ca070c0b5100202d43fd80b50012008c1de80e08c27223c13140e18c26078c29d80230bce18048b788d511ae21248cb83dd182e2a4c3e080e12d1217b42df840d09222fda439d2db25920f74587463f80462f4457b8bec816b02d431f883f842228ca31fc63f0ff220fc05a8d59146635740ee800922de236c47e88d91086235c42488d5238a166c56c81750e564b240d093312d12071c3ed80ff019e01c4431c15709ce3a7a41fc781016b18fc3fc80b5102f084474044378d2a34521dec21113e902d631f87f9102e002473c916f11b2210c46b9197109223548e281e30b3614ec2f3860102ea0f7496481a126625a242f683bd077210dc1ec80b52d2200dc20185bf0922582c41489bb1019205e31f87f90f4b008c3c5c3dd182518fe3c5863f0f4a00223f8d2f700110cd619a88168f4b45bc46a8d5f1c6a35623c5c63f0f03008c5f5463f8c7e19e496d8e7a8cf3008c1ea8bd68c7f18fc33c86c9a5b61a761088a608cf318fc108865b804627d231fc0090c7e45bc96d88d5238a196c9ec89d28cb718fc004883b0cb645bc46c884311ae465c42488d5238a4b6c0f1859b0a76179c30081752592068499896890bda0f041de83b9086e0f64b488037016a100c20685bf0922582c414880d133a33f44bc465ba5b62c32325c7e12cdd18fe0118c150012008c8b788d5248248dc607461380460f744e889f714c60fdc964419b8dda066c43941f78b5622845e994b28317062c0fb45e38c7e19143968dd48b7b1a7491a456b821215aa26dc3250212050226cc227259913564d182ee85fb0c8c13ec6130a121a54ac141a38bce142c3c588ea82770f5468340738e7244aa034c2270c720884325879b06fd008e10585e30346008c3fc85a32472236442181c900d234cc1f181a280d3178c0d1817300e6083401180df02761fec0f796690ff2183c0dd953b0f6a4a8c91283452cf247245a0806929de1a2c98487a51982194429f8e9109b6165c51c85530aaa42541b590888347008c3fd807300461fe468380730bc648e446c88430046218c0d186c911b623f4470883101be04ec0f79669041a340c4c38c290a1e0f9464393e12cf2218415682af064a08b416f823b04720bf4949900120ea01c492f8de309aa07e483d41a391aa21bc09d8073004608343fd953b25461c4c07f8b412cf2093c1538a2119f2340a09dc0230ff21fc2063c5810f5e3ea2011c13b1002178c91c88d91086168c0d181c911b623f446a88bb018e07bc09d87c9079a008c10680731a6209f426c8a2b0a1e07bc30787c90ef211ec2fd83cb1a6a1c641928ae10ea2347c3698651230e345ca6e853501fe45e226cd23911b2210c2d181c902e600240cb872b0ef628acb2a836f064a345c16f897284fb008c2f1923911b2210c2d181a303920f7c64a41a3827620042f1923911aa490403981a3004601cc66841a39a063ae468440c78046178c2d1923911b2210c2de85e700e6178c2d180230f023422011c13b1002068c09d81ef0f920f2c1a292a301fe0f34abc85e30cf206ec039827d09b20abc011832f0c5e) (q (ReplayFast.packedGroup 6 0x4cac0a08f471a6606a40d3953b0d7a1c4c227875281a3002402d8af705190226004805b02fa23fc011966280b7016c3fd80090062035c04488cb1a11016e0448d070112035c41d8d0300b600c4004859b0bce185c46b884903ba034c1f288db11fa238441888d510de0224248850f020a19fca28932b01a206a40d38cd1064a143c1db953b292a1c4c1278cf90ea20874155886d130a203206bc889011300242cd803106f6179c30b88d5238a181402d849101ae4acc0448d3281af00242cd80310112035c2f3813306f702243f541338c2e23548e286050ae234da06bc0890922016c00485e7067206cc9928725283e05a406b924b0062049401192452aae0ce44d6929f190200242cd85e70c2e23fc46a88d70ef647148cb837f2582153c6b49185081a1314a82813303ba239c557820307fe364a099cc170ad62ff206bc59b0c221322044c0890ff6035c01880090b36179c30b88d5238a18142f380090062035c2cd8617026623542b88d3482ff15c464b41338012166c2f380310c2e235c8cb849100b60ce49fe8c6703661efc1ce889b078e5184670868d243e16c41998d6902d223fc8c887db020a3dcc099904481af0224248805b006200242cd80230bce035c43992fb1829035e2cd861711ae465c19c81b30f7e4a7c4d6868d2a0a30542b58bfa811305fc02d849101124acc06b8d3103ba51ac00440d782fe00c42f3867f01ad0206287832d0101035e018800902fe07742878ed911b623f446a88bb238a035c02d849101124acc3e7837b0c46024e2d781851312345c19293170126347c21c845286f70024018850f1db2236c47e88e110620f9464a827f8a1e34540829451281a18fc067807118764da45e186d304fd05fe0118c0f0012166c2f380310046016c044861711b623f4470883111ae227c24892b30f9e143c439817f11d60c941bd8439106a10e42d7818512be2fd40498453ab521444389940b08ed0dee95987cf030a041c0498125023e0c942878bfb1d8e136c84c869317862ee4a8d8251052240c20bfc03107ca143c004859b0bce008c30b88db11fa238441888d7113e235445d87cf06f62f2c5f9817f064a1d5c5fa87530e26114a3abc6932cb61ad2229c48312be143cabc925f0b221ecc3d784e5153603fcb40863f019e4da45dc437b97f62a2c5f94089811212441bd805a81af143c2cd85e70c2e235c44f80d686f718442f380090b36185c46b919706f6114a06bc0d70db23cbc3af44538012166c2f386170efa2352219c757243a0ba2040c0810d2a09f421984528ebf166c2f3861711ae245406b86d9116a1d7c55740898922022402d48eb80460f945e540898c22179c01180090b3600c430b88d7232e0dec04488dd982a39445f148358a1e179c06b86d9159214d424f8713227918fe196941a80b700c4004859b0046179c30b88d5238a016c31f8cdd27f62f6231fc63f00b6336a31fc0090b36179c018861711aa47149fd805b00120f7431f405b80b63574452883488d74b8c6af405b8062002441a805b08d6232c3fd8d5e88d7166c2f3932e80b700242cd85e70062185c41a88d5238a016c9fd86051a1d016e41a84911076002401881b3114a11ac392922711ba35640d9846b0bce166c30b88d7232e016c470883111aa22ec8e2850f020a0c9498b940d28a214d406788eb03aa0dd464c944505de35046a28e411d1e2a6a475c0cf00e253cc8cd86b3259e07e487b854e91bb49243cd91bf1ef1232e2cd85e72bf6185a45cc61711aa47142b895b2914b00242cd85e7265e00c243dc383123a0ba241ac7eb1053008c1ee8bea903b18440118bdc8fb347143a7465b909e2b3a300d3fb15b9154646c884311ae212446a91c503ba05d40d093312cda5a22248c61100462f740184089a6763042018c009011200c432d87f922de235453088011c6a297218bc5fd273500c60448031001246f4919803114420226004831722de235c8cb808909220164a32880104221542248c031011220043fd83171a0e100e1628d0881130c5c004859b0bce0224201805928ca12443fc82110c011df68e281dd01c221ea300cacd19122c32248c00915ee45bc46a91c503ba237c699440380620224004831722de23548e281dd11be334205cc8df156d0226004831722de235404487f901720164a328211103a2c3205cc0890ff2002418b916f11aa00c468180b59c6a3422044c21100120c5c8b788d7232e02242a8805928c902261c28009062e45bc46c884311ae23548e28031016a0edc2cd88a5232223fc68385e7232e166c2a780370806077429d86010efa1f641f28981158620d40d09331092202e4b48960b011220a2452c03117220022449c0eb01ca059c78943178062008c18b880118260f8c444472b83922f8a18bc21100461cac3fc8c15001202d401881970e5622240be87c90ff2166c01185e7062e185c47f88d70ef6465c4158a91181e17b45fa8ba30e32140c02c908f21121474398488980462f5a395c0310012008cb32872b0b7f2a141f18a92806300c43fd8889006216fc5308801058a297a444c65b0b7f00c405a87fb0b7d1d3e46f8acc8b7f08443a78801001245bc46a91c503ba166c2f385bf104e21ee46f8d34904f3b249998acc8e9f1fec400874e8b7f00242cd833927fa4914633889b0c2e235c8cb87bf19c2) (ReplayFast.packedGroup 6 0x139c30c94a307e723548e283e7821a237c61a40798f9e3684abc86b3111a16a41218079059e19a4332948705de0ab40a9814f240a11c21e0c2b107990ef629f8457016249da1d9c8d1029a178a1cac42d01de206c177437b85ce0ba4067815301de051c33794db0bd2281c8c884e10b461f32155c7911d310a365598c191929080e1ba969c820702d41018102850732ac0d78aaa84a755e40f0913f197638ec0a3875926d1080e3fd803d2af2080c89f81e1058a1452101c2c5138d078619c839d03c2006ca8341e1a4960abc156833908da06a41be837f032206243cc91f68353492c1568c672af20904121891710ed05fe19c89ad249655e4640852b07ce361409d913f23a653aa09dc4bd1c4a12fa081c0230c22085c01e80b506720e74925957919024ff43088807258e2194a9d8e87227e573c11b8259234a067449b81690b46464499580cf01fe384c28b8db4816b040c3f5817f25b602d40818252816b040c0118c13027605fc08180b50bce363c6e28d330a0639c209dc0230206304c0bf8103007a4b6c6e581a903be04ea0d4c10302fe371405a8d8f0a06179c4818b0a82ff3574081c3dd0f020f740bf83dd03521fec081802308d506a608181a91ab2343c2818e490ae9040e1ee803d020607840efc18f0b5654dc0d9853f0c1a5bb43da949522fe1c9490f8263066639fc1c187990405040e1ee81030ff62b640ef81a884ef18cc31d8394843b147421c853d0b71077e47a88d5238a4cc496488db11fa2e3c6ac41a9816a3502081c1e10be6040a094c5030e9a531c2ba40b58252357409480b502ff0f8c66d412987ba04ec05ac1291aba05fc094803d0352063ca3d80b504ee35da0bfc7eb025304a441483dd0ff60782094c21d1aba008c05a821d007a05fc0c7947b18263d4c09281df025237146bb8aed1a65077e0118c1325b6372a0bfc21d016a008c0bf8adb03be2fb20bfc21d0fd6008c0bf421d816a00f42fc853f035216ac96892a9031e5bbc3c8947b07ba1e0441d82030bce356433f8d0e840718347a987b518ba5254a9b917f0d1e55ec22241e1858a357a0efc5a3034249ea0d4c81d016904a6a4a85ab0a7e317434781b3244e1834b7785f925a24aa43928e931dce28fc7929381296a04a205ac0b50ff606a440b883e8353008c0d48a331aba356456c8beb2592077c1fc8d0e83bf48e446c884300460f8c66d8beb0342168c01e85f90a8e077c2b98d3902d216a420c92590a4e071c1bc80712605077e91c88db11fa23548e285a300462fac0d0932b2592142418a81af05fe3a7c6a2862d0da655740778c9e83531e9401183dd02ff0fcc73340b5816a1a74011817f25f235720bfc0b500464b6c1de40b5804602d40becc151abe040eacc8b0c816b02d46ae802325f102d601192db0f1500f602d88010063016c3fc80090b36179c018861711aa008c01e8c0f0ae2371a01ec05b001200c401e817f0f92166c2f3861711aa040c0ee80b502fa0f7c47f8aaf0ef615c4665882b1b21040e02d8009006200f40bf87c90a1e166c2f3861711b623f446b9197024a008c3088bd712b2257460a817d07be1c642b58325197223fc2a78bcb0ea22fec32a877b0efe20ac3698bf5230e2abc29a84110daa1714a4381e103be03fc081883710d6444a0bfc59b0bce185c46a817f016a0f542b88d5e82ff008c069cbd707aa2faa01ec05b007a1fe401881250012166c01185e70c22185c46a88d7238a465c1d980d302fe4a3a0d3cc951912332a0bfc0090b3600c42f3861701a618440118125007a016c3fc88d7232e0ecc0bf867f0062143c004859b0bce185c47088310fe2211468d417f8bce00c4069867f00b617f4004859b0c22179c0118031024a00f43fc861711ae465c1d980d311aa069c28781dd11c220c48e2817f2caa1c143bd854d081a5144067853709821314288847b274255cc69141a78062034c06a85e70a1e07741414089846e0222069c0090c22179c011859b0062049401e805b0ff2185c46b91970766034a06bc5e711b9034e0118c0f0bce008c46e40d1903e2a52044c80b135100f61aa805b0fae00c4004859b0bce185c46a88d71092465c06881dd01a600f447f91910a9e2abc3bd80cf01aa103432f88a507d222648eb8413088e23dc3fc8ca1270e167201ec1a701a20774004859b0bce00c430b88d5238a016c3fc80d70012016c06881a70ff202240d480310a1e05a40ee80090b36179c30b88e1106223548e2805b024a008c30888b9020a0c94a0694510366080c29a861500e2033c01e8d43233614dc382883d05dd06a62cd85e72bee185a0d3c8a501a3008c5f58023181e016c3fc85e70012166c30b88d52482008c91b8c14811300c402d80090b36179c3fc861711aa235c8e28849232e02240ba83c10aa217b420680d10046179c5f581e303f62abc0679387257d0346004859b0bce00c430b80890aa2008c5f583d917950226004859b0062016c3fc85e70c2e2354920802301a2022206bd5731ab503460ee85e70c2e23548e295730c0102265448a95246e2a3a02dc023001200c402d835502fa022406887fb02fa166c2f3861711fe23542b88f4681a3599447f40898012016c0be859b0112464401885e70c2e2bdc46b91970a9e236c47e88e1106223fc3c288d506aa034485c89bb020a15c433f83250a1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7742f38d31145630ec191850f1cde041446a88db0a6a1cdc8e288bb11fa024c13f41039b8e34d433f8a608037040c00c87fb0035040e00c8103035e1fec2f383e5051b168c0d341af8046184410b8019020602d401187fb03ba179c939927f01fe55e465d81af00e2053c0298421051a05a44f687c3046e573c04682e7067e594a0d7d27f01fe32ec0ee92732af21fec18c837b1e9605a417a85e728de23548e2927f03ba49cc16281af07f20c3c17f8d2307d6435a1bdc5a300460a340e189ed23222f0c067876326d10c66abc80230ff6179c029842102d20a344f682f5846e2f0cae78be70ec61a7c1a08d50851b168c1d688271a69006600c8454848751bc46a85a30ef907fe25c966a824355e4b2c40798b32090caa3405f911a3dfc6d840538b4606843c4946e80370b145864019820602d401e853f0bce1844abc80190f86201c3e78da100a6006c0388155029e052c04680a31b6a50940138f8f215a0f2c2fc83410e1a017c74a871327aa1e6411f8f4f053e58040b4869308422ac40948aaa80bf179c30884e90c3223548e283e503ba048446f8aa88037014c05a86110032201c3e78da12af2040c01e805f05460a94a699425047e005400d806d00f207fc75d94e70506521c45e83c68507500438884e483ff040c00c805300be184440380b50f9e0a8ca12807903ba179c0ff84f10c32090e3ec88d483ff040c02985e728de23548e283e50243077446f81af192101e6151806d03ba00f42f385a9256211dc982841909ce186446a91c50e9e179c30c88db11fa23548e281dd0b4649cc99883e50506213c17f8315159234c202fc053016a184400c88070f9e368408181dd007a017c03c91b70f6602c6340925e80f3543434987cf2af2534c14b94250d0e0054355951f0c660adca438dd31d7e16042cc925f2a8e1c4c39788d51d76471446f8d310252323a02fc053016a184400c88070f9e368408187c32af200f401185a90d4201e414e805f01fe05344b68099021e10f4238812124fe1f34a5183e51505017e57e86a10d4e16a43e7860d2af2041c04c8ee10b2a497c39791a50c86521c02f89271be211840ab40999b4255e40138f8f07960f341a082b127d501e635086a7016a184440387cf0c1a55e40ee803d0bce534c14b826708f2006c0358e910f5e1fd479e805f0e1a37acb00815709ce186446a91c511760a0c46f8d3109da324202fc53f0bf202846dc4053816a184400c88070f9e368408187c32af208dc0298155029e052c0468db52ca60b9a029c103016a184400c88070f9e596c11b9579007a542414e88a304b6006c02986ab26f2547c31a8f4f26d205c40b480cf2322281c2d194df00ab140c574405380aa006c11b829d00da01ac12d82bd0c22201c30682692af20d5422385a90d4e50f494987af0fea0abc0b88f3d078e0b9c0a9847106f605a402987cd08623164850902b05ea42ba029c2e90da60b9c06785e728de235446b91c5113e245443d84a11afd006605a810310761f3ca8d803d0032014c02f80e504ea09c48608c650c660adca438101078d017e3e78da12a3655e429f85a900be05540a7808f013225b40138f8f215a0f2c2fc870d1c1e1a5c101405f8b5209d49828aa103ba179c2d181a128de0fcc9954053807a1acc44685a90c661e643358db1059e19940b49487056e02fcb00828d1839006630880b5020620ec3e7951b0c1a077401e853f0bce01e402983c7135a0f2c15780b101ca09d4138807102aa053c02180ad04863e7400c946300be018c883925f09d2165c38986190b3223548e2831881cb07742f38aa128de23548e288df187502c61e382ad25321f3c6d0951b2af25a340588155011e25b439940b1a40a16a413a930508ee041c273814d004e186477088d5033a47141f381fe80a71f3c6d0951b2af214fc1a080b10afe16042c1859924be551c46a88d9238a210c1ca85590f323b9c2a9855704e242b4550933101fe014c0388155086e36d49ea405380a603921cac58124be1c4c2d485990b0615fc3e78da12a3655e429f8395070609c40b481910aaa2a8485681a1038e01c407243958f9e3684a8d957903ba14fc1ba8241072a17e485688bd01ca101c0388b070e9e10de0ee81a12662072c1f383ad021a347a1cad57903ba56542e29487055a03940388155015a518c18cc74f0c2213a42f383192326396421b8d3081cb077413a8aa1266203fc037802711be258a058c3410f9e3684a8d860d2af214fc05887992c623b9c1388445154203942fc8ebd01de158c17383c3072903960d085a3265603fcabc9631088a1f3ca8d82710c22104c075815301ca4c6c6da80270b8a1724a318f0f09d21ecc22186910e260c664278318888b51ec20980eb02a60394902814f08ed104e17382ef055e1c1a058c7cf2a36179c0588411070605a4209827100e22a84210c5a3034249b4a37441384ea2a840ee85e70b460684939946f2656464446a88db01fe033c8e288fd05de055c36984e711be3a7c698441186ea3c5c2b340b18f9e3684abc9259084202c41c1841102aa053c04782e7055a25b495244118822054c0728ed688230b9c70982ad0ab654c2058c42124b20d043e78da12a361834abc81dd0a7e179c1ba82432b2a159ca43840705be0ab41579293004e497c058943d011e4f540ce827502ae) (ReplayFast.packedGroup 6 0x29ea24ccb6308a62e7a248cb9f0a062dfa23ccc6f007a2cd2235cb991b8211961f18cfe887b279c58e88bf171110de010843c83ff16ac0ff8436887b0054006801d0241104e06384130879115e004803d0bc22d8c4f38b9f0cfe2c7222ac4f70a1e2782229c3f904a25872227ca65101229f2222d5e11615109e5b1917d173110566e58dc5082a34ca02ac5e70c320154582442380462a44989923c8807498475583c3266d034601180d124722a42068c02311aa2364920884301a2168c39541ada91646aca444187a3d62c32031c403016a00f403c85ab013214fc2f386110422061c3bd81ff0826018c0b4855f2c620f1c4d682ad018e04ec2738619140e235c067891505de0f8c369866d0fba1eec1e585cf28da20ec4468271184e27ec33f8c20818f55547094063842216ac0ff84132af214fc2b1840708460ab4213947b084a06b40d881d900c6201c30680c70b2d06b601380ab035a0762211c1ff078e2be417394dd28ee12e467d44138bf24a64a4394dd055a003c07a84d50cda104a0ffd1f929f646642b1800f29ba4a620c3d5790b5614fc0ff82ad055e10dc21e96ad24b6013c2138187039e20ec203802708461834949859724be110c220872e887b16ac2fc9299084e159c0c6915f23de1352213c43d084e012c209443d81ea13543378412886f16ac8fc96ad0ace4a640c6881522bd07fea4385ab2d5a496c8fc804f24fa0b9c0ff82e8880700f403c8611080510c692388d0880716ac29f880707d706cc30687b5197a52521ded66b1b6d0d16abc823b04723b9c8ee93c510fa0e8217ec2a50d4a05ba16fc76318621bb20dbc0ef05be521caca416faaf21da43ae87630d3e37543268f0f233e0abc975407980f21fec04c83e30805043e1a2946081731d840b794e905c501e605a8099007a008c308883b0f9e55e403c8217017210a4800804d0082004c02388a3054a0a7417382ef0f6a54ec12c9309043a547a05cc03d016a026441d80790c22008c10b860d01724f2408781b71ec24f2c9cb80a311460a74035943c836f4aac9e495132af21f3c29f87b52a7647d43978893043a0bbc9bc8a37012e17e4583410fa5564f24a8995790f9e08e489091dd1dce1f2c1e389ad07961cbc15681f1021e51cca8c8ed5236e0f8c1f540b9807a02d404c883b00f2184401182170f9e02e41b781b705fa497c2c087b307ce159c3348f6085fb184401182170fea0fac14e92031b6506de3e787b523ea229c17e82a50296055404b8db5036e579c09042fdaa7655e434082fd0c6e199444982ee85fb28fc42886aa817300f405a8099107601e43088023042e08ec11c82fd07ce497c1de83e324be184401182172af21f3c30681dd007a14fc1f582a3029605540468db51f1e04841e5816306923c3c34480b887d718340ee853f284a01b403580b98b2e1664aa388d5238a02e40ee949124e50ef6b0d83bc87cf55e42c087b30f5e031c39a85c91e1d0ef6306853f0fea1a0435585a928f6159c92d8a4f08ca4a64a43816305be0ef40ab42fd847208ec3e787b523ea229c0db832f07420d0c09083e30c8a45c20dbc583036e1cd409041299dce1dcc11140798046184403c821681cb521c2b44079816a20ec3e78099025201e4800800f05f901e605a87cf2a36026401e805f00f20f8c0728271185103968bd827501c901e60ee83e715860dbc8fc80790acd0f9e3e7951b03ba0f8c939927f07ce09c41fc8c2087cf47e41f390c50acd04a601e80b5013220ecabc87cf03ba18443da953b10320d0c1a282fd00be04a4a8993c925564484a47872f05de033c0758153029e224c2dc94630b8a12648c883e315860fcc939927f05fe44540e18f9885fb4004457804d008e0bbc36982fd07c62b0a17ec1dd0bce0f8c939946f24fe236c07f8d0311fa218a094c0b5007a026441d953b10320d0c38995790bce017c218812906de0fac54b8ac105fa2ae2094c713007a47e42b485670bf216a41f18ac115760fcc09444318e2655e40ee85e707c649cca37927f11b623f41f383eb05fe0fcc89885f11a050fce6148d030d2a33921f5c5a91b6211121f3c7130bce47e42b385a905fe30a4681827d19c90e56abc82eb05de0ab415782390c9a0c6648b832e813302643fd803d0036062c05a831906f7063c7a985ab06723204992953706fa150489f8c6486330774311926b0a29062e04c801b007a063c05a87fb03160c6401e818f011208440ee82f5035649ac5308d79020a16849954319807a02d400d818f0132062c085853f0b5651b43fd821105ea4bd45308c7904a20fe495642f5858a34d213fc185031e16ac95493db07060e042e3840704821044405812083170ce4ae781e08133006c01e80b5012620ec0ef821104fe077c3e7860d031e3d4c2d5853f01321e640c5809b0122074405294252a160a7c77392990796395c7c7418b81321f3c306853f114216540d8925f11463b9c1e392990d961b9204cc7cf031e16ac9ed838324ba062c20391e110160294a128099054509fe311827f07ca3072101c38304060e02049c03d003620ec0ef80b50f9e042c0c785ab0a7e024c04494f3046e596c9bc879903a2542a049c2110125017e359888d0c62017a049c03d03be1f3c2f3809304fe31d433f8a0884ff1f3ca8d825107f24364191832114b906be335888c8127)) (q (ReplayFast.packedGroup 6 0xa6c190820f05ea34c469a87bd262659c45f142f58c120eb430f8d2885371fac435425f900a2c2c4e78863150e3d5456841e9aaf2467c787834128d102be04080af004637040118a59064207a43e1406180c2486437194bf25fe53220f4c02303d24c9c23242518aa62d020f4c20b15fe34ac12f8251075a435a057c0af03d22e5404040af83d2085c05781b301020a6c52c8dc3181237041ff8321020a40fc1f1868d19fd0a6e959846a83d3020405a80af007a078410b81c7100e07a428b8c1283d3020405a803d038e59ec2d585e70366077414d82c514be26fc19081051c720ffc6bb81e9207d0a6e0f08d0907c6372a0e3c5ab0a7e0faa057c0af0102397404080af042e00f42d581ff038e155c14d83a903164bd41908a5e83ff2f8c17a8d32838f00f429f881f0752067c77a8c06833f067c1fd8c14833f0ff40c540af810221043e7951b0ff6085c04080af00b630246de84531a5502be2d5853f2af21fec3e7860d015e09fc0c7879900be09d413882412cfa3b9c15792990796395c7c792932cbd02be3fd880d0b5607fc209881704e102060578805015e0204109820f13ce29ec5d38b9f163a0ffc0d08105040a215c5d2892323b505062ba95470a1e168c53c40af97322e941cb844f033e085c2de85e52cf6050453d85a32a8e236442188d52482279c03e81bb064215ac5c48b6b07ea4a847ca87a70aee1d4c05783a522aa071c37b86e302d2265a0a0c21713ce5234951932701fe29ec2d1954711c220c403e85e5064215ac0a0850512a20bc45c494d716fd16f610b89e7173216f453d8b9f12362daa2ded2a301fe1dfa227c081072e113c008820b163a082c4f385bd12a62e6c2b8827311aa2e04a6a916f0dfa2ddc39180088b7b20a45cc851b8bca0ffc99a857104e61b9c5c488d516fe076c4a8916f0e4d113e0408806872f02045d3427d821e078419c81a919c200220f4c10f0d1a047ca17851b1dc654042de419f8102067c107821303d22d94536880510a107a638381e90f5a113c2a08883163d07a653f8b210efa0eb41fc860510a6210c93883972ba5067e5b18081033e1af40f48707260229ea0f4c9eb175217943ab419f841602040a1c81d163902063fe81e90ff609f410b81bb0d4e279c5cc8a7b173e2e948b4807d0b46067c28785e511b2238446d80ff021222cc41888fd2c6e08245c481430e2617242ec8081019e28445ba934f16fd154ea9d94ef254509f60f4820b0ff609f4200c9e717322e7c58e8ba510ea2daa13ec6a7292a082ca9d871329de279c5cc8b9f163a2e942f2843d0a1e09f4082904316ea39042d7954483d31ff42a9820b10ee10044f48b6516da2c7c5cd939907de07a426691c5261a2e2c46a800929aa55b42d58b77170210e4a3d84190a22074c23844018ff6082c43b8b9913ce2d8c5cf8b1d08022daa43bc7fb0f9e1266a8d8498906b0f7441a8c4690e71ef47e78a5c8b7f0f8c560959d0b7d0d66447835890db0ebc5a9486b945a28bc3de8d311f9e27c2431c9cf10c62c2497a8a8e90c72c34ace8a9090a32d9c69887bd13ba4a5458b9285249d213e1fd95031819211605a8b62908302d45ca4019875a53345858a9100322bfa41fc07917c5154e3fd8553173120de518810517d120d6ace8c4a905735745198d5f1ab256745f5482997322e94413cb6b163a27f45d3482193ce2d8c5d28b99173e179433f481f84a23bc4693418b9b86372c0c58d08903b2e9c4f38b6310822e9240bd0a51119135659a805b09a920563e78f8f079920363e784368fe31fc45cc8d9b1a561c846924809981600f458f47f1807a4a0c21e47eb8a822982268c633047613423eccc1318be372a200c40127311f361ea8cfe8f97357c5f58ad922fa343a34ec0b50d391f0e1ee8d528f4b02d46e046bd8d7a2cc23c5c7fb174d1e2605a8c6e8f0b168c5cc478187aa28723bfca7b033e2e7a07ac4f9170d007e120800d0b4e17d475e80c68023007c0088221044a4f7c07a86fd05d11df61288b668ec34a5c5b143f787ee0fc458b475f8daa0fd45b3475794fe168c9f496b08ea70f5c5a9474f87f62ed2399cd0d07ba34b2395d0e9223e0c3481f470793d227ac2a089c88dab0fb41fd8b6e8d7b2e745cd8b610a8229da353c3231b151a7634b8d5507aa340234bc3e307ba335a2a9cba50bca154a334d6291749197e8b788d5163a2e7c71a8ba68c7f179c6fc426b8f9220ac2fd96ad0aca461c410804f04d518b66128a9716462eac9998c2c856b0ad453f4179963a2d4c0bc878307fe424a311c3f91a6918561f18c288c031ef40d083e32ce2287a2f9c80507c628947468a1e8be3272c1f189d08bd3299c53c8a6d08a6299209ec1f30279178ea178118827b007409e45b9964630845d58c2d25ea30aa2cec635069d15ce190832314ad156e1ff95028aaf0c844fa455587fe27c22a9ca7b16c62e7c97489e68aa34bec5b1454f97522c7c53e917d16c9150648583fb110a4e9a14dc1dd11024bc42b6829a8a6f2c745d38a7b22fa2d8a28bc3e317ad145659c8a67162245f459244eda5ea302226dd333161513566398bb718722cc497a8c70860b24ac18241338266298c6448a2c8993052c0a7815505ce0bbc6da91a51536137c2e28e128933126458e44c198de008c59a44a180824002178c00908d600f45d28b5305e2) (q (ReplayFast.packedGroup 6 0xf8c4be8f0f0dda1a9411d82fd23060a947fa949d028a4d8cb23834325310c86167801108ca0f8c68482c517ad0c36204840b020e491ca8242fd9e5a0e5217ac1b3065e54d466286a9014a5714152825701c508a611482f5068a229a17ac5ab1d6606cc19782290476038c0b782572b8a56fa167c011059e02d434b42cf813a0044040880d059e11920c5c53f03150b3eb3d87b523ea00f4011853f042e3acc0c5d6ed0b56009c62e809b031a4ea204ec01108ca0274008802307c6062c66982c5179d062e011818b17ad09de51292f513dd062e97a818a845b0f5c6a9419b8ca2045411d823920020f9c92f8729033646dc29c937f09e5066e2d484390e6a424208ac29f053a59d4a2b82ee813b00442328081016a00f401187fb101a085c03fc5ab2af214fc06f860d00fe08ec11c809d016204542e481f11cae048404881b1054601b40cd8596813b16ac29f822d013a1a8408a422daaf218342e481f11cae0484a9f819b8f5e4a4c1578dba822b0f2c08a83cd055e55e4306929324be066c345868903ae0a8a0cdc3cd079655e478791a5069204840d8947e81631834a8586ab0b2a02c204ec3cb013a04560128649069d02761e682af079655e4306864d25260d24a9f812080ff16ac06f860d082617e403f8115053e027415241158b5614fc9e582cf2a16073c92d407f814a496415288a3272e54fa020c5eb1db2235c8cb89150a9a4cb45bc40119732066c11680810082045400882370bca2e9c1538277105206ec392832f09a229ec3c2954711aa49044f3895116d60b7c326856b25420fd49b48b890f4e3b8c1d28b751fea0a64285807f0ed23e8a13bc08100820454116819b04ee0a9e0088237067254ac9fe95cf0ef605a447f8009031e44fc23694eb0f32064408382a182de25a48a84277841620a20cdcb99033608b413b419b845a082c0a14115973206d4150819b010206ec19785e5045a01047a692a313ce2e9c10581ef01022544178856b171204543f642a1845a066c1058277974e097e5b18a7b04be1e14a2f425f87f62d8a0cdcb99045a20a412f822d0082085c04080110bca279c0cd851b174d066e0d9832f127a2c54590856b04522c641a288a7033508a60d982770f3e3acc15082a5013602440e981210b8e08a2150c6a5272e50a40b74277914e0dbc0e982fc84bf050c116c7fb008106a61c1816106fd010602088068283143c99f40e3aaf208ec11c8f588083020407181a9028208b44a881bb0e4a08dc197967b0f6a47d413b8a3f1ba21c0c336866507060a94020890f293a5112116c141036b58a45a9414193ce038c0d48b41049e4a8ca9d9679041603fc38982a71732050446a886f19f22e7a0d4c2170802038c91381b313ce59ec04087b523ea3a1c4068343023206a458d8949172e2d3c0828027064a08e481e8367205106a604080e30f6a47d44069227068654ec4f3967b0e262e7c287857511c2236c41888fd138608e44a8802681c7201c5cc8b9f16c6279c287808101c606a41058a7b16d606948b4832507da235446c88e111b644444378843106223f41d58b53046e270c61782a10e2645e481f8b891dba0c340b490e90b4a511c91f8b748353279c28785e50102038cb3c93e1041655e4157814111c2236c41888fd12a229ec0d28325045a08dc11d823916a606d443082f125260eac8aa916516e9038e4108b1c8103020463b80e3100a0204260808101c61fec17a8c7918de0b145dc40e38102038c12f82f50ffa083c1098431154228240d4883507ba2eba0d4cbb9021e06a430a425f84be0204260425f84be0bd2071c08118ee038c40280e301020bd43fd8321187230fc0118bad13da172a190c0810982020407182f50ff60e5a071c08118ee020461d80810642083c071832d072f2ee497a8c78865b1ff419040e38642083c071808113ae2c9494a8b110ffa503c59c432181c60bd40e082170102008c63742f581022cd2071c08101c6084c1078a9914ce2a043fe92f51549038e04080e304be082c0118a9e84bf097c0408bb884bf02040318c6e81c7020453389d7164a2ccc598820b0bca19fc58840af84ea45ec1384081815e083c17a8c1305ea038c12f80af01020c846e588051aba10d46e242f5810202bc12f87fd041e201414dc3dd1055038e05782131616097c057821301c6020212fc2f5015e083c6098081015e083c14d825f0ffa0e5c17a8dcb100a10c403e860903ba371419688c92d3615c408283ff0f4e15b42d9861f118240fc7798f9522fe09f42f142f5889e0e5c057825f100a1ff414d820f04260204087843109c60bd428b44e3821e06a41f1959d1a05113e14d8397015e097c40287fd041e02042188c15021e0f8c68481a9867207840d48009109a0dfa1cbc0af04262c2c057825f0536020408782130ffa0e5c1078621100a436c17a85be875b0ce49259245253e555c2da84e2872f0ad449d833903c2491408785b106b306a4864861306fd0a6e057820f13ea0204057829b0642297c1098359100a21cc530435993a20f744e643218ffa02ba14dc0af041e27d452f80af0102097c14d81a1100a1ff41078213021e10c42f982f583520ce40f0924506fe0d64a0f429b8426273a12fc0af01021ff44028213041e097c14d8a5f1b9634cc1908609075a3bbc30f946d0cb90a6e109820f04be) (ReplayFast.packedGroup 6 0x105a04fc09f16c507fe4f18781146106f64018010834b08dc8398681086505e64018c0882bb2dac5cf856f174d05160d5809f279e471442c88d5124a39bc75c8dc2813f06ac5d38b990f5a027c728413394ba29844f391eb1455042e3fc80108113291c04440b1ab2a0dba044c4d71ade14046c34081820a0ffc81f407fa7d62f0a01ac22d1b81007e2228c12802300d4058808101120044107807f0ffa201430e801f0862042a00fc089100a0044040807f046e007a085d67b046e042c10d403581020224008820f00fe1ff419c952b24963204402967b248a188421895cf055a096412b817902b90046044820f006a022400887fd022b35743ec8d32806b02c401a80888163084c044c14500221e9408a808900fe004404080b1042e0a9c4d981a4822b00440a2808100fe02243d281850672492c992967b248a353c8a94089828a004404480231b81022604482168163045403f4089811200443d2814481130044099807f030a082c0a280810022201c3e7880d011255e4ae6805b1012296c4d98d2d1b7e009c0488f1f29a602c209dc3ff269500d601a807e822b085c08a880680ff051403f80111ce501fe0088d0700fe051404081bd0c42084c402801103fe297c58581731b8a083c60989bf07fe471c1928c411b1e41e409d800883ff01fc3fe80111b9506f6008807f0ffa083c0a281bd18262c2c0ee8805082906f6109807f8022370403f8011018d01fe03f82170022066e6e08023174901fe03f80110336201c6e0820b010200440de805b0bce3acc17a830d0452342c5118bd922e6339a0dec081041600444a989e917522d5458f8229036b419c004419b80fe02040d9832f2cf600443fd87b5244e54ec40691f506861c4c0c58dc100120044040803d22de254c4f48ba111c2236c071883111fa270a03fc0111b82051403f8404828b00445d2407f80fe0044099cba51b821fec2f3820b002202040ff8c1307f204cc2d08a5f1aee13346b68da2813f16cc9ae407f80fe201c04f80110286037c29f8081101a085ca46957928d259e44309617055e066a03fc807013e004403f81439b82031e05a8ba480ff0204406807e813f00445d2805b1b8101a65aa805b1a0100460408143046e00440638069100a007e00f809f1d8a201411b85f50b4e14fc30482130c4205140da91451d7e542c12c81bd01523c7a0dad25908320de41ce929f08e20a642374179acf644fc1d68106828b14fc1c1947b26f2451405481bd2a15050e008820f00221ff44028431028606d440983e307ba3364684959d17a1050e008880500d2031c0409579042618840a18235085204ec04f823b04720c640b7413baaf217d41d392ab0abe552409d84a10251050eabc85a70466483c31a87b1068a3d748fa8e89013d01a600888050022083c0a1801100d21ff4040823702f2031c3048431028a187410dc1e9111e492496c8dd11cda48b40228a9b297a26843928a75122d07a611b8383035252f4374956f05ee4c549b44179818e004404087fd041e2014abc861d0c42050c19c92452a56492c21895cf04b2095c156815d82ba4da4916866d0276013c0b7415daaf2011c8ad816f0ce604ea0a1c0110426201410787fd0f3e00240ae83e3028634240f4860113dd05760cb8ba702f229ac58289c914ca1e0c1ff939e82870ad42df85f0818f0044107801102ba20143fe829b0285027e2fa85a7013e0034063415d8022051410d8035900a020411b803502ba169c2fa801f22a23afc341868723520a720aec081046e05745e191831fea4d64736936882bb08dc89b90c9126500d604082370b5a00d42fa801f013e148c92c947b083258c409d409f8bea182476d83bd1c2500d60408237006a2f0c04f8f610c62223c3748996806b08dc3fe91372192228c35085ad0c12117c04f86e9032a00d46f7815d0b2d086e0088805043504ee4d6813b078d09de5a483fd1629086e00887fd041e050c1f1821b04ee2862150c09523d904f609e816e843734240f4cd032b3a2f5a0b7d19f1f1e009c1e583491e1d05161098010823b0fec2aa409d945e0fe44fc40118022027405a87c2813b0274040814504160454403816f248a4ff49258f4d2546095c156811d034a18dc00984070541069692582ad248a095c951811d04b20ce4ae78f4d2a563204abc81ef046e0b7c0f493690ce6294c8ad416f813a05140408115100e55e410581ef0022008c11b8f3f245201c44d88d2b1b862bfc0f487ad034a0fec34f931f053e460c48f824f108649c41cc859f06620024ae783c7055a4a9208ad579041607bc04082372cf21fec40687cf27c24f8cb2d9229055e0d04b0b811502de17e4328942105764fac0c8960720e905be10d9136828b0274040814502de0ce4922967b2496201c10b8d4f04ae0ab418696c882df05bc10b42cf887e463a13fcd2b09da370a0b7c09d030a05140409579100e05bc040809d2b9a004402d8807046e3cfc4cb81d3178654243b4875d1d2a370c3f88c0882df042c29f85ab04fe1e643c8816f17863c6c04881d183a252120a2c09d002202043fd87cf042e4acc044805b046e596c89b81d32a1229646958dbd181202c61fc934a81134acc3e787fb0a7e16ac0c7827f2cb602243cc80b0813b004434e82cf013a004404088072cf60c8401181ef041606ec7a692a3065e)))) (q (q (ReplayFast.packedGroup 6 0xebc773948f17fe3b02057cb9f14f600d459a83af06463d2c1b9911880c71e7c21b967b23ea0d1410e9379012e51cc2508166806b229c06f93812cf600d42509001026608e490186bf054a09643329474806b229c1b781b704720bf41709644804b201c01a8025136202d4057893e804b0094324834f0022544c203801301be084480092990ad20bc201ac063006a33fc05a8b52806b018c01a80af816a19a2031c0110422018c05780e519fd02be0088211024202bc1f181299cce34cc1fc8c12815f4aac53d80af174a2c745b185e507560fe40298f4b00e20d840949138815f4f247bf8261015e2cd2031c06308d504865cc808d87c63702031c063100e0234088c011042203965a980b19a0e01e45eb408d8022037c10880b1011a0bc2058c42909421fbc800408d81be0044108836f04760f9c3fb81b7047214fc306811105d603940469425052a01ac9d793090882055c2cb84e70b32186c46c88430162072441f8d32816300441088121152102362f38011047208ec08882eb0fee10dcabc860d016253dc1518071011a51cc7c7816f07961ca434481630b2e166430b88d9108604f40b981c908422f8a09ec01104222a44278812180f2196a072c36f036e037c29f823904760f9c08882eb0fee55e453d85a301ca093c14a93af2612055c9ea84e724c2186c19888d510fe2c745b183ab07f20e3a088d57905c243846dd9487078e2c1c75540e585d602c41518155173e2d8c1d58ec0816308ec11c95792c361a048db813d234a1474088815680c7004410888070162018c61280e505e1018e0088211100e0bc45a9806301cb004410880df2a3603942508133196209d2072c0df2a36004402f857904ea09c409081550296053c02191f92b2a0bac12585670b8a0abc318857f0b02137c39787f680c730ac0318baa816302c4008821105e2037c5cc80e5200204cc075804d05ce0d8c1e1915f1d5619448f740e580220844178854706de017c07291f9036e2bfc7a8817320ee3f24845908d210e0f8c16a40b180220844abc80df05e202c40729001001e03ac02682e706c6457c766863523de1fdc2fc840281cb0dbc8fc82e101c902c6008821101be546c0a082f1024204cc1b7805f016247e42ef85670b32185c46c8843030a07240c3945b0845061e1d78c3a830b4a5459a8275075e49520a0c5e9152201e45854133a00203ac69e41218022084407782ef23f20bc42fc9499200215a2044c089147228ec6018a56823b42141b3836906ae418206bc10502122c6204fc9e7007a296204ec27508f102064aa803d136901f60ff803d13b5018608e809c802300444018081041607f40998145013e004440081bb0ff2035c5cc8dc31b7a0c940908d530f9a01f41fa8145064a0694888957f00c101f63c7967b0ff20cbc0a04061828a13048b0807d22363e5413d806121b1048610581fd0266035c5cc93f719fe05cc3e481ef079a0abca3483431e9a20046de83250ff2370c38c967b03760484637832f0c5e4874653412180fa0ebc7c988af20ed035e40087f900462e7c5d3895122d2246c47088db16d620c447e87c9254607bca34843701fe0f343bf82af0982035c0904141900208dc0c3814104d20d540c281a58e320fd488f4187a43a1cb437882e8830b1f5c15e898b0e321c04174921d226642d41f4885f2b1d050611b8b9d136a355c38081e326d2374406786331d5e00240f49689232a0502090c7191385035e11d82390945034e2b98c6c8103085c00887f90102035c6c180d31812354c6e18a590f825a6c4008dbc81a7360c00887f9007a4a1c08c812101a6179c96d88f7131a263c46a82731c7239bc6a08d391ab21c14391412193ea4b6c51941199cf6357a06bc0110ff2200409f4081813e085c0d980110ff21f244008437086204fc06b803d1812370c52c8dbd064a020452a811900ce571a06bceb30b5600442fd80d703665b0c3e4843710021fe40c281210fc61e4c57c81871e5504fe58e8b99174e279c5cf8273064a1c6408285710a1e2dfc21e882d11aa23ec2fe813f29aa033c9a78b74824306ccb619579065e1c0417e87c9086e17ec2d58eb3030a51dcaaa8793024247dc24295bf04ae02448fa82af0da2157c8db85911ebd061ea4b947705dd061675985fb03665b0c3e4843704d6461c74e95850de247da06bc1b32d860ce492581851b2e353c12e409f837a027c06b8be31a5605ee0118b6282f329b40118aca82831dec3cb92c482672bfc0998a9082172c0c0118a7e813f004440181410216027c0088217028a05e44008dc31b7a3ae4192891f24e2242c6378dc31b7a1c641fd9111223e0eac0d28cfe82f3168c0118ba71cb620045cf414593ce008c52c4141813e085c57f8133804629ea081cb05030e29ea06bc09f0022200c9ee409f813e004406b820b02f1035e04f8011100634ac085820b013e0044401884f100229640a28dbc813f0044400820b013e303c10580110ff2027c4fa80d71639027e00888010ff2082c40184570266050404f8b9f0bce040c9f88d58813f027c73788d5238a179c33f857127f6344a0a0c105028234c40d58b9f07f2179ca51932b099a040c28294df1b3e3494aeb8d8c828304142d59287064a143c04f81dd0bce528c29a817b0e6e19fcb40819d07fe05040678d1b00e21c14b2a81d90b6e) (q (ReplayFast.packedGroup 6 0x1d603a803501a200644008dc080eb00d406883e3173100d601a808d0032200403a8023016101d65a980358032200401a80b501de004400c8801006a02d40468063041a02ba01ac08d006a0064400808301de304c00c87fb00ea200426d4075803220046e540538bca1ef437d87dc806b0f8c0418b1d0032200406885e50106023403a81330f7a04f4b3d80e3266a0ffc373894b129e29ec1788b751712079c0f285a328de0e7c46a95e30f561ea46ff8053006a076ca6b80770e3a01ec36f8b7e80a71794210836900a5038eb3d80190022510c9d586a9014653dc20391f501c60a9209ec13301a2023412f41338f160062071c239047609640b7801d01c503be00c8801174901d60688019100203bc6e080ef00ea0466068846481df01d400880191002008c3fd821101de372c73383ff1825017e011805f158903be0088019100201d4108802307c602c203ac07501a3201400c407580ea2e62057ca7b1e822c74aa68b6a80eb018c0468b35002200644008083174a17942678b5314f62c744a5894f16fe2e9c2d1886d1e9651bc02983ff0f7a1b9c1cf817702da01d4af181e70f561ea436b40718ebe1b545ac40638ff600660578019100601c400880630ff208340468dbd15fe354c6e184351811018e031801900221fe43e480d10f1e0ce421b8da124960ecc6cb82af23ee03ac12082ef01c31f8c1bf4063815e00644018071002203443fc820d011a33fc6de89b1135e2bfc3e68dc3181205cc6a983ff1d3631042b680092302018c1d78c6e81a302bc00c880300e21fe40418dbd1a56370c8f58c08815f00644018b9900e3034400c8011041a01c4057803d250e03840778c0f15224b7c5f540ef8032034403880af01c200f494380ee81c300f49438011041a1fe40be4071803201c406880e10046046466d92db17ad04663fc8d0881c301c45a940d180e200643fc808d010602bc01e80d1023234245eb8d03010a2b0a068c019010602bc04687f9026603442d1923911aa49040708c0f1d722f8a068c0d1152104ce2f38c1504862c32094cd0917ae33448be8ac282330ce43cb8a1503c1040e0428a6a81070834008407186aa02bc011808300e219e45f540ef80224b6c6ac808501dd020e00c87c9015e00f4046853f00460d5400880711522256c4af81732472236442196b317c6426c0318bb9075e244431f819d01062fcc74e85a901ca1f8c0998af91cd20abc1da4063a1361f2408187e305fa018c0a3814f121a16448fa4103a1361f242fd8103230d01c60578019011a01c4008933301dd040e38081ad0b060cba077c5e7160a38d446a80550c32562c72640d182062b32038c071003202bc1aa87f9023101c60088019015e00f404687f901a2008c2f383b301de426c5868d911b8e30542d1817328de4b2493f88ed0a06464446d82ff062a31e406788fd00e21d42077c02302523052068c7c90bf6179c1aa80ef0e0a562cb2a95e502660bbc3c6947b01a20bf48cc91f9084a13142cc847b0c2e235445d8dc71af22bd46d240d181a204a631192c9161902be0468011015e0834088ca7b173e021458e40e58bf61f240d640afac4a0062049c3f716ce0fbc590407f8bf25ab200cc011041a0062038c6d305f9017e685933317b100961828270803300640088215100d006601287fd022200640c280e5172900663fe811100321ff44204019804a1ff40888011042200d40b380191812017cabc880d00221f3c6d09473178608dc14e86870ffa34ac6de8dc104225094a6980af07f20aac0b88d890db21c546cd807f1ae2547c27f936902a6451a02fc7fd181236f43e78c6f1a56546c22940198022084409487fd002208440b3923911b623f402d82ab26261f3c6d0880d2af2024c6078be3003208dca398bc3053a1a4c343817117ea1b64281874d0eaa1c4c3fb95090b221c6c1818301027a2fea00ccc0f2472236442185a30bce016c00882111772006460c82f3039605a45f9807100be16a4a3d930517ea2fec0fc847c82cf2bfc58580931521039600882112cf621949f18e87248a492c19c93fd2a76039411b952b03e2164c12c95cf26121924009816703290616b3d8011016a016c4328e87248a492c9fe953b01ca11b411b952b0b260964984816789924de428e896c828341448a382ff225101fe008807f09123b5209ecf3b20950446012808d006a2e645d28b1d129a29ec2d1954711aa471408880e527b22daa088cba50b46551c46b889f11aa471458e81a116c60b6c5b580250f9e36844068b63174a17944a68b1d173e00441fc88df19da08140ed85bb01fe0f2c1e68341055e0444b2d947300fe3aec2488b7f26321b6424f80cf26d1044624c8b3481cb00444328e8706724ff44068e1b258208dc2c989172b9e052c0a6804f08e24de203fc011014601fa057d0c9274502361088010804b004410a80110422009401ac9bf1362257c03c8950804b201c012808d006a0044108869d16aa2c545a78a6b2b562d2a046c807004a00d405780b5011902be0088211006a2e645b58b1d174a56ac53d4035806a044467f4063acf604cc44982fc806b048406f801104224e043da80af00b6039401a80632a850396008821107c62c2c63b88ed182502be008821101be4e043da8ba505e229ec5cf8b1d015e4f24955872f00c63dfc59a8819021e) (ReplayFast.packedGroup 6 0x67e093818d80322e920c5c2c921d1049e0938019002206e40938801003206161ef8d06824f008c3088127042d04f60118ab311da2f2a093c03d0046184441d812701bb06cc2fd807b002222c43e496c32cf63acc2d580dd065e10c409e81d301221adc7c780270782193209ed67b054a0a7475f93eb04ae3e3c1e0802681bb06cc2fd88b10f9216ac29f8c1d177a3c9447986ad01ba098c7eb889710ba0054036839b03b226b41e383cb2422487414191870abe16dc8a0849b194646e41408fa680f716ac03d4127807a20ec0d996c30046049c046c1b3065e0044458967b0b5601d40ec818d086202340534127807a06ccb6180af8bf60044458967b0b5606cc29f807503b2063405387e32d5a101c04686590f6e12e41d28ddd197902362fd91ff22ea3d8a03ac5fb116216ac0e9918d0aca1f8c05340418bce008c5118d051c7a2f6200cc127011a083400c87d700b602c402087d700320044963813d0309010600c87d700b604f4057813d011a0064004859b0fae016c2f280110c2218ac0c5833927fa4a7c8b788d7232e1efc67091d300821dec9458381163a11e453d866b02d205f4940842080830044922924b003200242cd85e522de235c8cb87bf268a0ce4670808d0fae016c47f81690b6218d46fb8c6502ae48ac273852f008201d416e82d31bc5062e3eb81858c220bc209ec211011b0234093c7d70032016c0088b44811b00643eb808d00b602c2046c6110fae0234105801900224d84178408d8fae006402d8011168a023400c87d700b6004409392c70161049e00c80090fae016c8b788d5174e2c742b889e6818f2c542b88b56811b1f5c00c805b0279020e3c18b52803300440468083018e06143fd820d0032492cabc81271b0a44fa00cc0110bca1f5c00c4127818e00440418185011a083410887fb248a492c19c817f235a4d1494f88ef168a1f5c0088099024e2f345e2847f178d061606380110316031c041808d0bca1f5c00886110ff60064008837b042d031e0c280c7010506760b8810125d90616046808307ca0614008924b2af2067489f8d8506190676640833918ce492c3eb801106f64ff429f817106fe0df43cc8191017205fc0b3c1670fa6468c387821e82cf565c37286c52c01020e0b380830022062e0118b448107004404687fb02ce020c5a2418787c20f6c5a541858ff6209a08cc3c7290e0d0c08c416b8786500491140eba3464002053d6011f3e374a046c011011a008c5a280a7011a031e0089361004602c2053c08d004600445a2808d0fae004406380eb0c561ed406f922523ea4e040b5820d002206ec197860f030a029c38680f918ad029e2fc8651014e1cba0c2c1ed03d60d448ea906d068e03440248c5681d70234b3d8011239218aa063c08d0fae031c31580df270206ec00884f5244a53bc8bc83510c6a41b41238172818f0234128862a811b1f5c0088611011a03ac0c2816d018d061607587d70c2205b405a80b082db00440b6417d8fe611d20bbc377082105ce6d38dd282e3474c493416f9fb2381c851416da58e201a075c01101d62d140b3c0eb027b0f845a9413386860cbcb3d80110bf204cc06892bb02333b9c08c4133aa3e1afc0998709046a53d431b92d482671afc6b04127a4722aca02ad23900a90466a4c8854819b59ec00880cd100e037ca9d80d1257603bc94c8ee70ace25ec800410f8e621b42081c66b238103be95d8a0a81d700441f280e387c6321a068c4cb1ba5033638685f90e6a41b4ab3948f2ae2522ca44864d233e07c436283d0818f02d459e8b132b5629a205cc611042d02c61ed8b6a8107020c5e5408d842202342d580110c5618340ef80df1e4a2d149c094950f6a16ac0d9853f0fae02d405892fd2612071c75994950a7e16ac62e806d2cf6062cb2b80cd215902c63eb80b51d664e04a4a853f0b563174036967b0f6a077c30681b3002247a48fd83eb031607cc32883e30e1a32145df8a0d18fe127200cc0b5167a0064589408d84220f942d581b30a7e023431581df0f6a037c97e93810e2610f2046c3e50b561f5c008862b0c1a077c91380df1e4a4e0404694b52882315c8e5897b23a10236a4a853f0b563174036860d03661ed48f481df01be4e0417184d323f60044792967b1d66062c0f986510e1a28e4b0082950c4e279c042c12d1f76049c8014083858a0f8c645407b831a54f203cc10316ad018e5348b43010a2d1a01ac3af045500669f88b468023018c00c880101a23704068806300f21f0c0088035010600643fd807900c60344108967b248a492c12982ad0012125c57f817500f61ef4046951d2a5609643bd88c70da64da4075814f028e2f0c65d86a502dd023601a8339135a006400882532496491440082110ff6043c05c85b11c760d62041c07900c6034400c87fb010609fa03dc0d11b8501e60688b9900c7020c031407780462e9a03aca6f217a29c2031c063003220040638035002200643fd806310020844077805b04a6007a031c019100201d405a808d00c602ba03ac5e5006a034400880190ff601d4108833904a6491492589ad0012125c8b788d7232e33dc05c8e3b04f901d600c87fb011a01d403b8019100201e401a835501a22a445f185a3033e517a03bc07501a2097a03ac01910022e9c03c8c14806b0064068803500ea2d3c40081191a01))) (q (ReplayFast.packedGroup 6 0xc24187831521aa43cc12c957f1bda3aa205cc3d9141d01ee1ec807a811b589c905407580ee184403a821680f7017c9648bea80f356940744075806a018c01e8011116217ec0d9807b00aa01dc02d87f910020cbc03a80a7054a02343f1951f24b250da031c0350ff22e9c03c821100ee018a03cc077006a2004088405b80ee00d400887f90032016a03bc03500320044011880100ee08341058079167a02e45a14079841a01dc01a88010376008c00c807916d2279400882a907ea0c7448c90e880f3082c10680770046006403c40b994d2246c4ec407996d6279c48d8a7a80ef00d43fc807680ab00d43fc807900ee015203cc0550046006405c820b041a2dac53d8b9f1236279a02ac03500aa01e44008211022200d402a96248173200401a407980aa018e01a87f90032279c58e880102b9017e54488f515ae57dc56e4055806a1fe400c801100aa016e03c8c9e80ab00d4031880100b600f42fd8019002201540668797033a06a404b80b900be5802066c3df015f0f6466d405f8bf614fc3f08f7100bd025e2fd853f2882374c72980e70fc61f842558f292c8501562fd805511ae212404b94a5015e313405c8c9d1ba502e68e680bf1ee207d48638de10ef102beb0094410fc632bca1a40978bf614fc0ce9395000605a404b80cf2c02192ca2040978bce360c0fd4079a24a332a031c0b900b7084401a8801007a17ec0d9807b250e00447c587f90032184402d8c1f015e029c321878d07b2158450d8c230346335202dc01907aa016a02fcddd2cdd016e00883df193d0106891907d0a9644c201ac019016a063200cc05f2a76004400c87f919921f3c96387fb00820834308803500b6084406685830b3216a497684c702661c3406892bb052a04646b2935302d6055c2ef84e70c2e236c47e8ba519920f7c5628bd91a0a222c93f8c7f1d3d016e02f87f90032016a01ac05f0ff2006402d801900be1fe400892c70ff6071c63b953b006a474c4489279023246b413a40358ff2004466481850069017e020801100be20043e480c700c60ce49258c671902226c90883b3253a461c55a80090ef604fa031c04100be0844400820d002201e4075809700c62acc5e59333199503ae020805f100208340b340dd82aa052c6da9472812f4aec3e485fb165657a4976856902d61f8c44e8c5680f30104063805f04221f24400820d0022505c03c84810bf60ecc075809701ba043c1b1816b0359043e14e85b52136505cabc87c926f2088c158810f253e0f2c5e08f8f0a7a147465b410fa8021f241a1839b0786009c10e87790246280a06ec29d04b20a9484d85fb2af21f241e383cd06860e6c2ec80dd0fd252242d4951e81bb1f8c9bc8223043a043a04bc5fb2af21f2404b80a302aa053c2508f8f06de0f2c1e687e302d6500432b931a80f3031c020805f04222004106812701ba00f403c40dda82e0844abc8801002203741d9940102da0a741528259027905b63e48097029e3e3c93a41278082031c02f821110020834093829d054a096409e8167807a197c004413d84221f2440080110bf60374a0081671d7e05ac97640c780be010400880c7027a08449fe924b248a32040b893f30f2a2334124413d818e017c008913b01cb52ac8c3910b290d031e02f80c706720df41bf81690ef61e5c47f8008818f031c072803d0012065c5a9836f0ef6513447f40e5818e017c0208801041a004407280eb027a018e0318b12827b04f460e40eb99162efc59d9333154d039602f85fb0a7e031c3e4804110020834008861101ba50040b3816d01d61f8c908857d01c903aea0085fb0f9258046f080bf0ef20f0c976947701d604720b6c6b30c5a0fcc5de827105021b9490c8f99059a3e020b3c5fb0f9200442d480e50fc658046f081532ce637c2093c7c9029e1284b0087e306dd03762fd83c72882374c1a187e3240e590a03ccb1500f22d4202fc0410022049c02f924b01ba2ad46c283b281bb017c30880dd02d9049e41d80190022017c64080dd033a016a06ec33911363204633924b00220064664804106fa0dfc0b4877b11fe00240bf81910f32059a02fc019018e00445d28cc907be017a01acb5514fa2cdc01a8ba0818f0844020c019018e1fe43fd8011258e2e9400c801119920f7c020405b80b62e92063c0110c22031c9b080dd024e085a09fd5fd06f9049e19c889b1902319c922924b27fa4a1c0d98009243e166c2f0916f11ae465c3df833519c10376063801126c2184410b8011018e4d8400c924b248a555c19c929f091626b4272837b00b600245d489e9171617842b540c7833e200406e8611033e031c10b860f291a1f2400883cd1e9a06ec1978127036a50043bc80092af24a8c06282b71eae120409f81aa836b184410b92a301fe06ec1978f4d291a55e400881b516762d444ed893f14d60cacb118871169a033c8ba9600836b1f241e692a3018a183c008940107920ada0d5c61101ba06960a28216827f4aec5cf895106560c5c07c8b7f2d465154a7a8efc81bb082c0cf81270c2204fa063c611018e085c95180ff024e18440a2877f1669031e0cf81270022037406388b1048a52ac004804916a6016602c8dce81bb082c0cf8127002218444ec8b47162603740da40c783665b0c105819f024e02bc004916f11aa279c06380090c222e7c23c80590455) (q (ReplayFast.packedGroup 6 0x20043fc80e500aa02ac63780111bee18cc6b180490032008404584c1042e02e459a408b8032171c00880771bf6033c8e98211041a054c28a8473007a05c4078859902d2464435a808a815700441288df70c6218d412b8dfb009203940558019004243f413a4021829e469c4788625004102ae02a85d70b9a174c2e3801100ee09446fb86330c6218d412b8d631bf6012440188010ff203948e98259029e03e48d388f10c4a12f497f80ab07020084105845d03ae0e6c0698b3f033a097616590e884b3004403b8275011606d42398153234e098a045c259011644b202ac01100ee09446fb86330c6218d412b8d631bf60124401880101ca474c110929d0026002462680fb01f25b74108814f08e652f4010805508f206d412c808b1cf9096616082d32205095e11087c9230e004c75a948684a34b94072801123a601dc12887c9253a38dc129c05b001109460088e2b01d1039600894ab201a039482c80e881cb0044072405b80b60b44169901b2046152c7e54035806a323202dce7d05ba3bf201ac03500b63bf2127c7c910b5092e5f080b90127024c5b5424187b2278a045c2cb21dd021e502802313ad015e2ad8bd48053004403b8dd32c0202fc1088c371f5603ec014804b028e054c02b808b05a63b94814905f1efa42bc04381c32151022e00880772c02374c05f80fb009630dc0678241219a3e0c867844d0116430c0e18abf15762a5c55c8503054a1aa4681408ba1660a2c8614057802201dc12582cd1dca41fc82291291f36198c02b844d222e070c1428e0b0115092e00882d900ed090e36581bc84833f6c9329064847708541068c088027004c18b41178026045a0fbc01303ed08e60098b06846f004c83a423580263aea119c0130de508b60098f108457004c735422980263652111c0130b81028600980a0843f004c960421d80262ad210dc013227d0816009963483ff004c52941fd802654b20fdc013044507ae0098f1283d3004c32741e780264dda0f2c0131f1d078e00993ea83c3004c9ea41df80264b9a0eec0132549072e00992928393004c8fb41c78026467a0e2c01322e906f6009864c804f004c013401b803245f45ad801b199d06e631c8646836f0f946b94031835600c40dacdbd0d2a35c20d9c013102906b60d682cd05b244b20d6d0d105a642c20d5cb9f0d2a2dd20d3c2c11ef5067688b819d2259068e89682dd2009067e01e8dbc833b09ec86e41919aa60f645cc418d96c20f64686418784ee2d5a0c2d0d305a642da0bfc3e5030d05ce008817300ed05b6008870f10021c2a0b3c0110dc10196009858f0b1201947c791b1004d009613480248233284c08c813a82bb037c403413f9dee4ad473140cd819a33fa09ec5f9291e15a208cc36d06ca046209dc35d1f9904ce56a8b00824f34c436e86db1a31031e4f680c71045048e0088e0682330afc8844113ad4a03545be41118226044408c84ef09f2361a08cd2310227293408984f709f62912089ca4d1486143c6bd41119b3228f42828d7c821f089411093df288201da083c2e91ba601da07bc225044e0f1c4c1801100ee03dc1ef894281ef260c00883d300ed03ae318949281c7004c1128cb281a352ac122804901d1033601e8b528103004403b83e507b2335c4018cdc80433b7412486350f2a0342009c01301ee26c2009c01101d6020420380130c8a008431b82152dce03cc07180cc81ef254407589bf0046257c04c83e3130d03ae0758803136103ae4a880190046179c3fc898912be271caff8d2509ce1c4c6ea408181d6020408384070c8a18dc08789ab002201dc088870f133620143fe89b912d6147c49880f701b2107c80d8519081e2652088c0eb0102191431b8e830a521c22087c11101d60044322863701021c247418999136e01dc08387fd0a3e03dc497810f083e14644c94111900a03aa087c407134a266449780d91ced020604080eb92a200f44d840818ff21ffc28f84310ff200244018081022603ac01189b081d70044009802101e619144a48019128224a40878ed911aa490496e89450f9203aa087c4070816139c2828629128d03ae15b885a819b1c3c3228021056e0332074cc5705d601da071c107080e102c28940d186a60e02066c2ed1bd201da03dc48523fa12f203bc077168a01ec0718cc880f701ec3eb96ca80f72d1403b8c8700f60f8c664407b968a006464a8077190e008c5e5807b156600f445880cd179632543fc8ccb07fa0e4c1af90be819b2d1400c80cd0b4232a401e8c9500ee321c0118bcb00f62acc45883a9183a02943fc8ccb06ae388c127829c819b008c5e585e70ff2069a03dc3ab28b501de5a2807700f6330c011803d0bce2f2c06692870ff20a3455940cd8132332205cc0b5250e00f203dc07700f62d1464a96c525ea25ba03dc20f179501de5a2807b2d8a01dc1ee8c9e80f700646614077803201dc661407989ca34bc290955680ef071400c8cc3248a4b1c9259361042a555c50b8ccb02762f2a02fc05f00c501d622c84670b2d01ce0399127225a1cec897407380e61d1439f913280e701cc89440639c861d0c3a4915880bf1d043a5915680b70b047e1854b1fe100d616882c920d6152c8754019806a0154031807500b601dc00c967b007a084440087f900220ecc03d83df07b2017c05c8cdf17de356c03c927f063e) (ReplayFast.packedGroup 6 0x1fec4008499092614fc2d584a304fa37740e68763002a00942dc88a303a20a7a251ce252d3e38c405344a18d3a10f424e8b4b162a2d2462f8b5689271274004803d2d2e166c249449f887a2f74162443d887a126624c8010893b2014008801909332d3c1f288011a01124e58a8b5719122d22248c493169d0b161628805100200443fd8b530922124e1f28d0089230844011801902510b1640282c513de287401189da858b0b144008a22858b0b144028a1c858b527c16289da884b1cfc21241e78c66079a0b5c3c502d50e161c2874e89170e14427417182e203ba080c101050502663eb809887db0fb4008444b8eee112a121c22504850b8e1718010891301245974487a312004213dd44104f5120626c80f688ff089c3b981bc845b16b4116447d9706060213ed60104f911ee7638a51021a27d2197c7590ec608a49c28593065d022e6f38f7c810b0214045446d800211ae16082cb1e05106e112863b0c861b1420d446781d20e4c083446581d20bf4a20445f80de009a22ec37505f9115e1f28d0688970f1482642d985b23a141698e9685b30b3416c8f02825b0214313812d08963dba09ac45722510216042813488b3116416982d91ef911667cd82cd1f05115e16c90ae83fb120c37a81fc88a70d6414d42e7a03a0b4c8014137818a0c0c173412d826e04b4313444f862a177209bc12d026d090e34082428397072caa0444d8eee1f52225c13102563da2042c12f010904d67dd813902690a3e27e84eb17e10a2627e84eb15bd0a06140828f051242a2222c4b309490a3e1478280887f47f43378284887b008c5a944398ce209e212ec25d223a0b0487f425d85a6097221bc5a314f5108e33884228317142427b8b7080e71d54a63861a80c7062c7ff405f80e6017c3a3806283cf18ec24281e6886b012402181568867028c41e428d8ce209241464431865a12f2214c7590d21109632a844b0cfa1a6215ecf57231106065cf82770046303c00883df1a060f9413b803d030209dc00c8d31057a50ac58442bda2fa2c12079c2bd01e503e615e80f888470af48b54421857a3f520dcc2bd0371034615e80d0883f0af48064417857a2462141c2bd294905c615e817080f30af403c416b857a05aa0b7c2bd02dd03be15e80ee814f0af40534101857a0402101c2bd040501de15e82828023004403b4415857a4ada209c2bd242d0a4e15e829288230af47fc440f857a559a205c2bd23cd102615e9100880f0af48854405857a3722201c2bd2985100615e91a687ef0af490843f5857a31921f7c2bd18850fb615e848687d70af437043e9857a41b21f3c2bd2b110f8e15e95ea87bb0af47c543d7857a22c21eac2bd26e10f4e15e875a87a30af484f43c9857a498a1e0c2bd1be10ef615e8f24876b0af476543b3857a36ba0e6c2bd03990ec615e8ccc875f0af4acb43ad857a4ce21d5c2bd18990ea615e8c9a874f0af448443a5857a37aa1cfc2bd0cb10e6e15e86ba87330af4a5b4397857a5b9a1cac2bd11390e4e15e8cbe871f0af4372437b857a2caa1b9c2bd11e10db615e86b886cf0af4b374365857a495a1b0c2bd1c0d0d7e15e8f0086bb0af44084359857a50d21a6c2bd2db50d2615e9278868f0af4b6e4345857a58121a1c2bd27250cd615e93c086630af4249432d857a4aea192c2bd27fd0c8e15e965c86430af49f74319857a431a18bc2bd2b490c5615e9400861f0af4871430d857a57a2184c2bd28750c1615e933c86070af49ce42ff857a474217ec2bd29e90bde15e88e285eb0af4a1b42f3857a533a0f5c1eb00ed0bc615e8c7a85df0af46fd42ed857a4d4a175c2bd0e210ba615e93c285cf0af475642e5857a3a82171c2bd26c10b8615e928a85bf0af493242db857a239216ac2bd24190afe15e8faa85770af446942b9857a488215bc2bd23a50ad615e91cc85670af446642af857a472a156c2bd23e50aae15e834c85530af48d142a785ca01da126c2bd04990a6e1708076848f0af41234249857a0922122c2bd04890a6615e82b2851b1bf403b428b857a1c32142c2bd0e1d03ee15e80fa84ff0af415c427d85de01da13dc2e700ed09e615e870884ef2e7c6de82771006371213bc01107ca01da139cfff196a0b4ca68901684d73ff46e782cd29a23f4a12fc37706ea00d212cc01100ee159c12940f3a34e03cc0f280bf0799094600082c1058e3a120ced013017e041a07cc92701dd03c61e983df16d502e6008807705ae00841688e85019e5104b008dd90fce4842010c01100ee0084750867522761e5c8df8c651bee0d543f18dcf01e200b6008807705a20b748868f9b20fe07e488e80b9005903c601087e3002219d46fb913b0f2e46fc03b80f1201e0b4c7fd40f180421f8c00886751bee200489d835518ca3a8400880771b9e03c46f18f691f8a3ffc1dc8387119e203c44383b1052209e40d189071fc103c6008807705a63db47e590170516070c1dc80e5870e233c8f183b081a7034c7fd82c11fd5034e16882c921c902ae055808b81160b441608f668157034c16882c90155034e6f182c11fda070c7e140b9870e0ee4aa888388157439c0e1906a81173da41648f8c804300448e980210ce209240268b27001a001403b8009039a00d202ac009002201dc04f80d517322d8c5d394271639008600882511bee18c431a82571006))))) (q (q (q (ReplayFast.packedGroup 6 0x12e414c826f01da1d8c851835d28f6158c2bf85810d222ecc18d92b90372329218dcb3518de2ee404c8c768533063cb71426f807e201410b41b9852214b206fc29f1fea16a490f40a1820e00fc3fd8805006219b43f1801104a209ec729879f0f360a643b884bb01420e6473640a1802208440dc8019007a14da046c3e51b81014e0088107007e201401887e304a209ec72980a101be1e44029808d0451014e08380310fc600fc4028053046b00440dccdc1036b0f945cc415dac262cfa029c10700621f8c01f87fb0022394c13d82510142037c0ae866d050a08443bd80190da6007c0da8053174e026460a41b5ac2602d47a0401b8422006a0aec0112d3e1e4400884030451037e336948f278a482c21040a18022041c01f880504a209ec72985c90bb602841cc80df09725b8c10b40df84f65a7c00840a18022041c01f87671bae1fec40280310cda0d743f1877b04f6394c36980a1050a4aac1aa82110036037c6e08dc3181217bc3de87dd1226490491d8d2b249638746a940df817a176c2ec85c9002213f427580fb07825a342bf84dd1ad5006e6c78d891b222fd400d8ae88143084401f8805020e00c433687e304f61bac076847f011a08a43c8802526d60472046c0f712b626f44a68099135d00fe08380310cda1f8c008825104f6394c0dc828b081e062c046803f22ee0284191403f84f6041c01887e300220a2c25a8dd71ca60944336818b017a12e418286c109b60d74851803f03024aac19187f70b02158cb138379078d0236008827b020e00c43f1828b09720c1436084db06ba09447298399064623e42b188070b021fda01fc74b0e7e06d2018c01104a209ec7298107011a037c26d811b046a5a7c25a84b900fe00fc24991430cca1bfc8b190a302ba0e0c0e982a508e600c423c403f802209ecb4f84b5097200fc02393a907060dbc1378c930d66547c3438cf084df004485195d1054a0fca11ac08d0236085a0c5c4db23fa0ecc45487e12415046e008810704f6037c26d808d04a2394c40187fd093e0a2c20784b91c66062c851951f069a0cd42ed80bd2b520e6420080090706046c26783e501060e420c5c18b002209ec26d8803051612d410984b91bae103c24f87fd04a2394c349874b0e7e0a947fa85ad233a102c05e91a1036b429c16390b48317004413d8803051612d410984b91c66128c851840106e6134cab792ff070611cc1f940df820e023413d80112d3e1bac37a84b90976100c3b188010ff620141288e5301be0e0c1bf8399089a071c10b81d3039e075403f82a511e611e206fd69f004a134c1b7807f116e0f5204bc38306de0092046c0df070609ec02380df042a00441288e53020e054c0a781471bae12040d480970eb220043b18e95054a023420983a501f6098c05e826f166a1e240089487087e31bc62d847309fa313a046c27b029e041c04b8763054a037c023875910021fec10886e906fe00440a3821504a2394c25d80e709721bac9298599011a492c0c5801f07ca06ae2a88ba68317004411d8c6f1a560c6c1fc872a811b11340464097842209ec02386e901be06a4240801102a6375c0a3814f02d209447298107031606d404b81aa836b136c14587e1075d062e008810704f6136c10880470dd2037c0d4837f0902054c6eb8147029e05a410a80cf04a2394c1a081ab0fc20e6c11c84b924b208ac00992530b321274343825b031506ae008810704f6136c10a80cf0516103c25c9259046a494ca8f8599054a062e85186b5031606d4637418ba322062c0d58c7481bf135c10a821104f6041c008802501be481cb4384d881bf0044083827b09ae009426d8211042a590c06f87f902ff05fc0948cfe82ff006467f40df804a00441f4880700d2037c0bf83e51b7600645a744db8fce12ec14544d984a209ec72982df032e481c0af809702ba482a26bc21104f6134e1aa836324120dba268c869151904263e480f2820b04140848bf8899f0dc4259902d058e40e20adc3e502b512860408b4e836f1284287850d036e2dca250c4a10a12296c1f289e2899b1fdc92f8316896738a447389f688ab12cc22a84fb1709132e2a2815f1035132660d83851a1913061ba94e4896711544f144a580423e72251c0111006103c7c444a194820f944ef449f8c2209da22fc5890b0a151422f449d8afe160c037449993aa0f944fb4493ad3e450c25d80bd22c61f841d9443d8ce20134124440790060a2a162ca4b01b227a214cc42122b9095e7ee82cd2011091e7f682c11ff9034618a831701fa0a62012c805004902163628486804b00942038257010a09ec4009487078e10f424e8011058a049407b821706e65a7ca6e86f50dd612e40e58246810b095c2038025093a0044162832d01a20bfca02800f008600441e39487105e0d3c40087630ece17642ed877508420a8c934808484af101c012843d093a004408380e9065a0e5419086310c6a1fec12b9487093e09742498056848f124c2484245848a091c007859c89275ab424944078ff62004250409b87c618d48af402580220094196849f093a101c0e8809b0612093431886330d4a462400a80bf04ce0a8c0e9801100b63e8412c409b802200941628407093e10f424e81250016003479a809b00924624096863b04ce3c720e8c1cd001a4ef2012c49f087a127400882c5024a) (ReplayFast.packedGroup 6 0x384404b82dd000200ec78140a3802200bc00380a30cea01d42c285870af60fd4178829508de3a8c1e98f070d22060c18380008147001c0088f0308da0b740d48e10800f001c0008125014507ae0f58000824b04940f5c46b0021049616082a68147001c03a800f01d1001e092813b000e00bc33a80750b0a161c2bd81a90146389c0c1829b2c760fd4237829503bf0f4c34841258276001c03a85850af611d423881eb035200ec71380a385a6004201dc76529a100be01d802f035200040ef8f0a807700bc0d48075088e08bc7318ef71f4a00ec4568825002211b4b4f8005024a069c13480a30292377c1188e40834f08842a285850af611c423782f1034d08be01781a903d700040efc2c1002106a603a8eb4834f023c0f54163827e058c0038e2c805f00bc03a800e82c704fc0038162805f00440d4802f034e0b7471641a98a7e00220d3c02f05ba058e700854b1c3d04ee2bd813b045e058c021801106120bfc12c4163802215ec2c284750cd608bc09d80750a8614fc1a480970d5200043d094d104a504ee03a85850af6004420f83210cd611d4051969e80eb004403a85250a2217442c285870b8615ec09d84c50ce2058c23a83f5012e0a5400081831f3a1a443fc873082c719c404b800103061b1435083b08277004403a8527096a46142364133812e000208cce111c120bec6fe409785920b0470840758ba216142e1857b097a12fc238846f05e20a9a031c2f7002100fe17c8074802f0464509813b002e0b0c887835b2231005e08c81632029003e00b8011007e025c031828b004a1084a47827b08ca3234338824d001e0bd408c948706a1018e008827b0ce209343f387e305e9005e0ef803f012e005c031801108420a2c13d8671050a1b040d48215041a08441aa81a70ff61d9c0998b9b0032153a111ca7709d629ca099c27b00220b4416483db21da12546ed82b702660b145b541df802e018c008828b03520854106835501b6069e3fd801a81b3352c5bd80d913c5057e1dc80d280c700fc04b801704462004087827b0ce200441cf81df034e018c3f18381078e1f9cb518211041a08d40af81f5002a099c00c8d8901b62e62031c7f9007e025c00b822300220f1c1ce806300e2036c1ec8d4080c70044029c05300c5088e13d801106ea4e5400493a50323097c13d4017850e1d6400b416382323f341ad9010802f004401f8097002e09c41308263048e0a1c0d38801084204cc012879d06d63232099c019002208740c8407586363f7a00bc011012e00fc138826104c6091c143829f0ff6069c40087630826108414287b90d861b0416280170022034c0c883871089005e0088801058a31ac26082ab2b6e0d4c11e816502c617742ff8017085a01d48cd8133016a02c45d2401786a6058c00b801110023b9c155823d09821fec14f822127b6159c2d48222826700440558132844701c47bb80b505462f8411180a8858b00441e394871b763b9c1ba8f6b00124e9401a426384e2004413080210492104c04b803f0022002c13182c506160c1c18dc2c11fc10c2e1609008858b3fdc63e8fe8850f004414587f9030209c41a18097007e0a1c16282c11fee1d047f942c5802200fc04b829f04e20d0c7f4830b20110a7e0298ffe850f004401f827106860a2c3fc818104c2008414b831f17bd09c63388261812e00fc13d4097807e00441308097041a083c30782710ff220043f38181028a0cac70883f684e3004401f883304c2025c106820f05161d9c0a2819b07ca2e645bf8505133d098604b820d03535a8c0084097834e025a0b6c2c514962e0204bc833035205b4362809684af38441668e04812f00fc008826b042e20043b182851fb219b404b81d3054a06e418d8b350c2a31da0d4c16d0d8a00fc008828b073e534445487f90cca4874b5180111fb2060410b82570a723854130416d8d8a06a40b6426b84d60b5c16890a884d73ff41668fd2835300fc00886710cca06a43fc880103023f64130829f054a16d40aa825705a209ac39f82d7216909ae16b90ae84af004412b87410e7e400a130c181002202e4139826b04c231e45dc8c6f07fa006461d426186520a1c7e841a980220a2c33686710c6a08440088097035209c40c98261298200640c84271801a0732130c6710cda06a404b86650c6208440c9837f06722f9c1308271063506a604b81a902c20d8c012434d8022036c6c442f584f60044a4c8051009a0bce01a8008846b004401f8c6b05ea0bcc1cf827b0ce206f4361828b23fa1de42a28009274a4b2c01a403f80225a7c0a7834d007e200400884132d3e001410a83a50ec60a8c1338019046905762c2818a807f0044145834d0ce250141cf83430ff206043f183a903be22a417a969f042a012407d80bd01820eb475a821107560d1c10684e12c26057400c835307020f2401f877882bb0044600815d1e723cdc0c5434d9c4a0044b4f8335841a00c20d3c011100a101a045c08b059a069a137cc7107b631120d3c1a71ef903b682f82c120b9028617f843080c7018c008405385a20b047f7403f97b63bd46f98c60806300440838e5304f6094401887e3007e20143b180a100a6190420993c9097612e414c826f01ce03b42ac81dd066a0c6c12d829e866b09c403588f281db00fc40280a1020e00c43f18053279209ec00884130976)) (q (ReplayFast.packedGroup 6 0x201a043c20f002205bc15281b904dd01160088045026a07bc0184045896a12e425d80290cda1f8c11380112c260c1423f8763100a07f444793c9008a0a640018379017251ec2b18031194a375c8518583041a104406f81b9010e31bc01184f9165902e67b883c5241500a6014800f002202e429f85f901da183c106811b04f612e4b2180470732494c17485db2681046e0768029001e02e42fc8011026a046c929858302e903b605c8029006203b408dc011026a003c2fc853f0972129c6ee85dd078a018a076c0310022095405c8029001e17e4929857d002200c4362853f071d02e60ce811b0052003c113801101da1b147128257070652f437483590d92013c1e28341046a57e41b287f900260604343829d017211e419496d484af065c1b780cc82eb0d1410440ed8012067408d8029001e0044018827b041a12ec25584d306e655bc1c1834b038a00645a78a1d157e05d419580ed058e41aa0cec11b0052003c008819d0fce12ec25b85f904f61b1412995f906c9094e11a81d306de0e0c0664235802209ac1528234833b00440ce827b04a609561e2831684a700a40ce827b0d8a00446ee802f071d08d60088fd9037211e20cec0291c4a082c01841358bb6173c2ea85c907860d9a08dc803002200a4402800f0bee083c310811b0d8a09e4337808500d302fc9a34029820e09f405f801100d2200c0ce85fd057e5a7c1b78383005101a6083817307860f1413e80bf00220b646f08069008e0f5415f82110dd217e42274083803e3702034c01105b2378413e836f0706071411a85c5066215a40048069042a1884b4f812525de094c36d83e51cfa020c09a4253838a288c27d8cf480d300241b78383038a004403486db1cfa04d467f803d010508d61c1836f00220b646f085dd0c3a08d430e8cff04a62d4c01e80230bf200a410b4253820e09f405f801104220dcc14942358022006424841ebacc207ac3a3873d229907ae0f5914a8463206c21f422f8e7240220f5c741229d077e37c800e83b31d8c7ce41c5804a340a0d4c1b90501069e1ca80e8830b08841128106830712342ee41518b2a160420583d503b104ee13e80a71e8a5a7a09ac2cd0309049609a82d3059a433a08cc11d06fa009205bc7c9063102ce1bf80248147458c2334097a13a004201dcfb505823eca01cd4bd283d00be12b82d105ae3a12015c53f0a8a082c0ca40078056001c15b8010805702cc01c87d70a7e001c9d282210a8616142c38011012e00ac09d80b68057001c008803b012e028c2c495330072014429f93a50cee08842a185450af601d425880bf004e0a8404a802f0d52090ca9487db1e0639d46fa802b03862c1201dc5870022001c05980390fae014429f93a5044217442a185450b0a170c04b803b0546118c04a8027017e130c05bcf9d085208a201dc007065a0dd41728039027654a43ed803b1e0502ce29f8007274a16142bd8297052a09b423b84af00ea004201cc03901660044017c007065a04ec1bb80b7005e3c0a059c5850af602cc23b8039000e14fc9d28677044217442a185870b86004415b8125052a025c8c2841b098606f41ae869081670044003853f274a12c425780748073046401c8011000e14fc9d282b7024a11b48c28074807302cc01c800700220cb404b814986720bda08cc119002204ee00382b7012e1a840c14119807202cc08c800704aa473c0f54119800e0ce419680108167004401c95dd06ea1624003853f016611a48cd84610a8a150c1a993a50cee08842e98587056e1aa435080130146046404b81830486497c015849f100d025e29f800108da393c04b4119ab862c2a051c0a31ddd02ce01c95dd06ea001c2c48011056e54cc08c80b2814714fc16980a31c9e3c82092c5850af6149ca8b41198442001c29f93a5056e15142a183530ba616142c385c30af61fa40e295871c9e12bc04b847700020a5434887f9081102ce003853f081a2e940048d33161617b401e88c11b821ff41078dcb26ce304a01cc011007202cc05bc2d3007502ce003832d07020adc028853f274a15142c2857b1c9e12bc04b800103061a8423b80a50329028e1688e168077001c15b80510a7e4e9433b82210a8615142c3857b1e423c54236803b1c4e12c405f802707460a84354829704863adc01580b68073001c01c8011056e09a41968355088e14fc7858eeb1e061db472780970002060c33d86a11dfe194c34d89050f0d00e6008802f800e0adc36980510a7e4e9433b82210a8615142c3857b08da00ec70884b1017e3bec01383a305421aa414b82432d2a1f147834007802200bc0038039087a01d601d8e2705a6384201cc5870af604ec00380390b0a11bc23a802f012e000402680750a8a08fc958829501c6046401d81df030500ee16882dd1e0500e609d802f012e00040038375009a01d42ea85d10a8614fc2a285850af60bc4335824308e209243548039032a084c09b849a807314fc2a28866805f001c0268075044216142bd802f08da46d405f81a70292054422f8475052e0bba017c0070b0a15ec017803908e900be003843d00ea08842c2857b05e202cc354829708e25344244800105823c1c75183131c81001e09d85d50ba616240178377000e028c8cd803b035200041e78eef1dd6570c1df8ad8807700442bd8585014611c423a800700ea) (q (ReplayFast.packedGroup 6 0x12d425580290ce20044305803f2b76137c3ac815c807f0044024835e807700a4008800700920d7c0148011001e01140038e2508ba12ecb218009097200fc01d8072807f00a4008800f008a001c712845d0976590c00487630096201a01dc007002200a4007804508ba12ecb218009007e00ec400804b8fc2003c00384b9002200a422e80450ce20f34adb818b00962f6c6f9403b8052003c10680070022011422e84bb2c8600ec24b9405000a19c4113814f054602d41e6833f038e096c115403f807600fc4008029000e012433882270022042410b95b70c1e062a01fc007002200a4007804508ba12ecb21803b092e00fc87c8a5e807f0154008403b800e0044014800f008a117425d9643001212e4024821105d2461401d88070eb2508c01f807380e60b0403dd0492082152c8134073a06e40ec2a59024807f0844105847a8077001c014821100220124174800f008a117425d9643280a19c411388010fc2082c07995b70496027c0c592891d8e392a003c011005200ec0e8803f006e1f9c008802908ba00ec09a800f0dde1f840108803008a19c4113823d068206f40398007010e002403d8163088901ee00883150c51001e25384af10361de4003890080e7004422e800f0afa183c2c7858b0e3e002403984af107a1a84a9988ab08ed01ce02582d11c0638bc2a58e2080973994786854b1df100fe00882f7007700440298029001e011401b813318d61bbc3f087f90fce200c33882f505fe00ec40d8165007e012c19e8019039207b459f404b8022014c025807100460e140c6404b802250e4029403f802204cc01b87e118d6003c01480450fce0bd417f803b1036059425784a708ba1bbc01088010ff2200c33886d3044e093c1a0821f03ca07cc0de803f10164aa4480403f84b6110c0c08011026631ac10b823901ba0a8c0ab8693294e1a8403285970b3200fc025831f00e5012e0c0850909ee35aa01fc0530156122c565403b8022021c0c88008806f00440148037056e012c0078227007e0cf4197800f006e12dc00880291f3a31ac21c813323fa011401f807b003209dc211804b06760ce41ba8807042a083c90781f5107a030c8c580a9065603b4164847b007502a60ad89e680f700443fd843908461b049c0403f8052012c0088037056e014400784af094e12dc1ba8045044e00fc21c842307d2103c7ce86c118d604cc118816506a607cc0f281ef00f61ff492f858124ba20f440580950156025e5488a7b15fe0264585407b805200440998c6b100e1ee410a82130c3e3eb4254812d00f500fe014804b002200dc15b800f095e12dc3fd8763100a1d6437580a9002a007401f844d2b6e0d4c31e8775012e31ac11881ed018656ec13382a31eca39840df85970b3202d602a8114812f003c3758096807f00a402580370ff61d8c40287590152004415b800f095e12dc1ba8045044e0d04114803f041a02d4062816b02ae497421940b5803a084400a81bf001e07cc0088c6b026657240a582a302b2166405a40df961a0ffc54840b581560154585403f801e1bac11384b7095e07cc0fe8011094e02d4ae4811f041600fc055805302160fec0bc403f856e0a5402980df01da0b4401f40ed9fd241ac87981f92505037e16082c917bd02d60f98011056e112c911925d107a001c21d832521e211da054c00f00220adc028822701520d0419f8229004e110c12d86910546165404880dd00ba4d6c10b40a98022114c0298071016a0e14399407b8156273a01bc029001e012c04383750022011400480351f3a1d9c03d8037062a12fa03dc149002100de025802906ea00440078045010e002401a807b01be089c33886c5037a3e743b385c529b207340088009006a3e743ac8767100a1fec0ec800f002a0034062828d006e0834105935b0b06164c23780a9025a027a01bc269002200dc1088497010601561f28b6317324bec5d34037891e002423d8055006e3ebc2a58fb8806f413c82a8fc120b6415c01b842481bf0d4c00e8452810f17e445e407b80960d04031404b801e00a4008804505fe5aac17e832d05e60744008404585ca1dcc1bb87e32bea0cb409e4029802200a4022827b04fa00bc6ee86c50fc6003c336830508fe1fec447844b0bf20e3a022c02900220114007969f074a0d1c083814f024a02fc22c80fb009601ec400808701be06b423984510352315206fc029008a003c00883a52d3e053c03d8801010e1fec0a3820d0422085419b83470cce1d748f8835500360044092810702e60c54063833909c2037c27580ed07ca088c5ae8541171903b65fe83f91a41037e24586bd01730f946964087844e0a9435291b323e205cc10d88a280f70044022800f020e02fc07d804b2d3e053c0a382d91bc20d1c1d280290ee602e4333824300f607ec9bc86cd1e7a05cc45183c303060ce43f2879c80f753f48c4404580521dcc1138011008a041c6f082d9017e021c1e283c300f6462205cc011035a04940678215042208340a78459054a11cc22881a918a62ca46288a9d17623b042d181c3232101ee242807a810f0114091810680f718cc2ee81e70bf21e6a022c0290ee600443f1866d097612e425a80451ee2394c0188251041a0dcc1a9808724160ecc03d87fb25b1021e00c8f710062083c1068011194a0d743f185db017a4e0420580870ec6) (ReplayFast.packedGroup 6 0x843fc8019005e08f40408063167e0972040c019005e00441b08080805f00bc250408180320004025801100560abc97287f910020604010823f047a0dd43c78063010216d48ef8b3f03d5020601081850022131c12c94c50fd2496c3e3842f061e04bc10b4063802208340dd8209082e0ba4074402b805600441ec8d5300c600ac3fc801900f7008ca1c40638056012c00887f900c60064011803d07ae0f643e540638002004412e802b0096018c1728801030a01ec13f83190c76190c0098eb504e6036c1ec8d3e80f700ac3fc80010022097403188010302012c05f83d90102084403d4081a95228c41958ffe80f7097405f801d009a065429f85fb00f500ae0318b9900020044051825d00322dac025804d0ff22e9c057820d0416461421b802b16c64c3c2ef8080815f00643b040a380321fe403840638ff2012c01780630032028c03880190022008c01e83d701ce04a2051c063005e000400880a3007a02bc073c7970701028e008825d01460d8407340a38fca028a073c01100ea0202051c38116a5020603d801080c72e640088001005e1fe4040838100c601d43f280e900f62cfc30780d080f703a46f280d080c700441b087df0fca1fe4000801108da097459f820d0c1e028a025c00102e5011608e803706c500be07880108003050c00780110bfa1f84000807b1ee20d6415a802f1bba03f2000c7e30902077c3fc8007001e1bfc37780110042018c00080e7008a0564029404584160834307800700220c84025853f008905660ac802316d605ec1f88ba682b300440af8d5281cf06ec76983a10f6206f2000c0630fc21f8c00387f90002056400c8b3e8003003c2fe86ff03be0044029832100020e040ad8e3f0022039c1cc415b85823bca073c00f0422039a0acc7f92871039e25595f101ce3ca2097c1e329ed043e87382d321f5038682282cb20690006000807b004208fc00885fd04ba014c76880070fc61f840c5838122c60e64106962680f701ec083808b800e038203ec4832bb501ee08787f9020e1be40c0803f002217f43f18335000e00c43f08e5304f6056412883d528d2482c25a84b90816590c03e8009040e375c045832b025e01ea087c1070fc6001c1b140bb8b5e14ca027c8051f3900de33682e50176043c13d8ddd005e1b143f18305050a056c0b18037111e1e6c3b387630eb205740e382330ede21e402784cb2b5248140ca8f6523b100de05d87e302c600dc94c416385ca02ec17b827a82bb1d9c1f684be82b70b9405d827b0d8a1f8c18287670cda0a140178ddd0abe15741dd838e82b302fc05e8e5304a2482a05dc7e301760b94712828b060a394c12884bb0d82056205dc7e305ca3894729825102ba056c336828509721d643b187672792223c1bc855902c6176c0b280bb0f660f1c96c416585ca0cd420040bb8312063c32082511ca6011c0ee822b01760594347921f08de4514a3681bb006105963488593041200c20b1c7e30cda057414284bb05ca05620aec7e30cda190c36086eb073615743cd415b9c4a0b940ad83350805056e3f1866d050a12ec1728e2504a2394c0de877102b30cd41cc41438162050a0a5c195283d05266a48d7281670d8c059413f87be0f845cd413b844a137474a844101c504d62ff8182824b52fc2054123832601fc0cc40418cda01a201fc8051006004401f83b50bea010407b4115803a0c5406882a903e2177207bc20f042a004431080f6810b0044042805a807f084c0cb8009041e010410a80110c42200c402861d0f3e00fc07bc0310052041409d80698d8a09e201fc011049a0c8401f8f9d05e9010610a801100820ed433886750c4218741098009032e00fa020c6350c6203dc091866d022a003c332866f2a961bfc2fb861104ee085400880f70c3e1884014820f04260d8c0188009032e01a408284bf06e6102c152841d0081048e10a80110c4200a430e81070237041409d404187e6115c020832b13b50456114800e821b0b74117410b82163f9c16e9328821740cc10c4105935a0ad207dc48b16c103b616982dd1ed102d616982cb20d502ae05a80aa819f0b047c840c3a0e20b0483f40b180220f9405840ab815644d205ac2d305824412055c2cb21e9012e0088049041a450ca5e8380808b01243388492807f0cb402d804907265a7c06080a08077017415140078076059401480070092089c05e8027002204d42ed81db001e011422e84bb2c8612d425c9405000a033c0048401074e085410880dd007e08340a380730096021c2688dcd2d12211c8e2823b03420804245810d1a39021e004803d22de23548e2808701562c5c9fa8b66815700248b788d5238a00f446f8b1c810f29fc532916d14d9012e00480110ff21fec21184970fee16042c887a708e2012c01e809722de235429d929516ea180c5c4404b892e1344604860703422e64b4488471096210c46284491ae100fe0b28339041a07d201dc007002200a4007804508ba12ecb2184b9095650140028671044e00ec19c833b1ee2012c004803f031617748fe87fb10020f42025cf71001e12ecb2184b90b1a47d430586090c1e00441158a01001200640398837020a090201dc007002200a4007804508ba12ecb2184b90ce20024712803f0096062c3fd88050075012e304860d007500fe00082c1027d00ee01d800f000e)))) (q (q (ReplayFast.packedGroup 6 0x14cc0329533243e5712033c0510022084402ac01f2505007600b802b000226b494c83c7043a08f411f805104420044a3483cb1b4217542e781f303ca01741758055071e073431d864300b20074151806700d601b403b803b0ed61ee42cb804300ca084400fc08d07ca007a032c0bb042d010e91584c50e2e085c450842e8077010c330401d852e004400b800100560f2c0f983c7039a4a642ea85cf071e190c1108051047e51a46d0823d03ca01741758055135a0d54403803b0ed21aa403184c3085a007414c80f9291a127400d80ff011a0a2493f828e803b1aa40008017043a08f4028802b002200f40a5834d00ca0844030801c80cb0f940a4405d81ba024410b4055802e0044000802b079607cc1e381cd00b24a642ea85cf071e08f411081e51b4251a44d68051100e4a0c01dc13b08821da4b1680790075014601580170442000400887c90ff2008411f823d043a20041e39299135a514c6d085d50b9e079402a805d07ee0e3c3f480590c7611f46f7805080bb07cc1754055802e008411e8221000200aca2981e503e6173c2ea87f910021f240c08da1135a4a641e3821d047e00441fb838f05d61fa494e863b007a37bc0288c0100b1014609d844109ca019416d805d08b60a8a015c0170002008c010823d047e0dd43e48377000e01c2011c017000200ac3fd800701d20f141e1801100ea0ce402a871f0046014410683150bba17e4b51801d01370f940088ba707f627745ad831d2dc101460158023002e00043fd800706720142040c2910101014600883e5174e1a8c025402380aa00ac00380e9002e0ddc1ba8001067e0044011821104164f6c2d582b700a205dc92e8d6d101605b425980e3010b3ed41698fbc8047005c000802b0ff60ce45d28dc10046007a02ac02b0022005c00380e906ea000419c8341044202dc15b80510cee4e9421787170d521b2c15d82a3025e029410b819b0022005c1ba80b7056e19dc028842f00020ce407493a50e2e0aec35482a3014a125c3fd80548057000400380e9078a004400b807506ea0ce41a08221100e183401586cb05761fd4175838f001a02142fc80b7056e19dc21784ad037a090c0f0812f00c61a2415181d7042e06940cd83e508aa03d46de4085800e03a4008802b100e0bac006801500ea18343658001078a0e3c00b833905760d0411085ff010a026c124824303c252c4151409b89ce0ddc1ba80010672004411f866b0cee36c410193db015a14e42cc8275041a31bc30d88d5238a2cd41f28c3d25e22eea042c00701d20044175800d062a0bb400b800106720aec365837706ea0d041108063010a078426f823f0afe080a042c221002203ac08884e9025e0922015c001000e03a41e288070022005c1bb8339010a030c04d94d300b200ac16e82d113fd030e008801d00b20c0405ad0070fb6402a04dc01105a2004402c802b05ba025618890dc810b000400380e9078a0f0c403860d002201d418a85dd0fee164404284dd09ca053400380e9018a16542c0801706ee0dd4000833f0442004412c82b700a212b408b85ff03ee085a042c8070002001c07483c50fee1ecc2c0801706ee0dd41a0822104b2021433b81bc810b001c00080e9078a201c00b83750c1a00441e18075062a17740428059174a025416881f920fd025600e8301200d02160008017067e001c07482b104420f1440387f70b020dd41bb825900a2009c00882b70b2a016404d817724ba02140fb809515d6378c39e8dc48137000400380e905621604403860d078a0f0c008801700ea0ddc1ba8259026a12b40318ba50e76067a042c58124ba2e9406d8d8e80b3004402c900905a6408202cc2dd05a244ca021c18100221b6c1f2847d22660b448104017818602d409080b50086002406180110032016404d8011065a0bf417f800d0f3e004404280168137004419687a3013600d40e8805a816b0334021c0430022033c07480c301ce03bc00c80b501d903be09f849081db000406780e900860f140618011065a0ab4122856904b217142fc857f0b02160c2d585a9100e1fdc15d810305da0a8c9ad821702aa018c26f84e881cf00041e28011065a01341f383e305ca058480086350cd622bc0918211041607548af95c50032555c09f8025038a059c8a09633036e0502021c011019e373c061800125320f74021804d20021f3c40380b5804a0f841ef8ba4808703bc97685a905060cb42b480b506124f24012800b00865b32067c0c300220cb4000800f05fa04f42fc856907d23b9c0ae83c68187000400880c3000e07441e340c38042000400880e9018607cc9728801019e0af202bc187007a015a067d2e50612010c00585c90f920c3407483c30b9e01d41bd88e925da0e3c31d96cc818703a400087c900220cb41e580c32b2602da061c5fb02d60dea05bc011001246fc02d40b586d20d5c64182d11f8d02be05780cf1f3502be16582d31f19028e05a80c2810303b47cd406380c601ee16e82e680c744a4168901c809700ac00e402f821e0b2c160911680570b74168911c803b3ffc16990168003050c02580010022008401582af005e0aac928823f047a018c1b0807120de007405b407180224a743f48009298a016a031c02f0ff20004008825d00c601ec0384063802200bc000825d0ff21322017c0010096004401582af25ca) (q (ReplayFast.packedGroup 6 0x4400a82b7072e0084027800900220adc006805b009a52f412486330031003601080110cea4924124800d0031008e00580150046004415b8021000200cc015803b094a201c03a929927c242b410b8299231218cc92482e080770f1c00040338002002c00a8021044200440249185080206cc4034023802200fc01d400b900a000400880150042008c33a8ee70492003400581ef0605002e00a8011004619d4124800b100a00040108ee725320fd4172803d0ff60adc10b8299155a4ea444784d504ca09d435887691925008e00a8805007a00041108011004600cc2e3929901e600aa019c805002a00f40008011056e00cc08093db24a60f1ca4682170b0604dc104403d802200ee20f8016806700243fd88050002004400a82b70442008c12486710066082c01d805b230a0ba41c9969f00e602f40ff847a8077082c335867100020054008837503a60f1c8c2803b080a491201dc0111b9e0054010809f09aa0c9c04081a2806700540088023049219c431a86330002008410b82e3006600ac0748039231100ce3358631002a0044200812504ca0272011c049009a00ac1c04019890e03a200ac011002a012400c80010c12200c01f87fd0426083c30f861d047e46141c983ef018200cc2838022806700441b985dd077a150c23680070295008e00880012d3e4614024835f0c42083c402849f0ffa200c30485d3092602c4363965100be12cc1b882f11eea038482981390151006600c821d047e008c00a8049044200441af918508020dccb4f80f3078e521c2e985cd038e0dd400382ad007600cc954925b1b56085a01dc805093e084c10786210c3e06fc03e86850e62017a019c011002a46141e380070032087415680ab06ea028c004854900920884084802300220f1c003825d006600f401d8b6307f22c7201dc1ab033500ce0088033036a066a019c0fb091602e200cc01500920884008803f064218d48c28373078e04241a7801901dd008e00a8049044200443e780f2802b088400880150c1a1fe43fe87fb0046000400b83c7253226b49f087cf047a3e7410b83cb1b4201d402581f303ca01740d888a1001200cc273803b098a103441e880b08c210540b48043234a047c7528dbd063e068c086847b208900ee2738017036222840088dcf000208740118539085616bc8a08693052e00ec698811307160e1c7f1403b8012004402a803d22de236c47e809f28aa56b45c040338442130c03193a5040a022200ac011002a1824401861d006600ec027807501a100ee0198015007e08fc30e8621100a200c304803b002204cc0748053000e0ecc207806700ca091c06983870162057c6884067873a0ccc44a812d01510196008809301aa289c4fc89f107e227ca019c03301d2018600383c68067005401f821d0c3a187c310880300760044027804b0066019426196a300c1019601f82210022175c3678105019636841a0837704b2496c41e822d274901860088803009e18743108805093e130c030832b180a401a019c011002a1884401804f0066012c6e7803f043a08f411f861d0c3e084c402849f007608841728375135a130cb518067079636840f281950d5e0a8414b806506560182033c9ad0022373c36681c700c20caca2a84fb00ca02d416a825b2a1e3602019c07b203a0b447994015802e08fc000801d0fa2176c01583c7043a0d541db8051007609a4008880700ce0b943cd8547042e0704019835d0ece04dc00a806b05a2407c80c8fbf02620182035d047223e44ac030812b201100ce0088dcf009601ac03682dd221a00cc83f406d9ff603947e24033870e00ca035c01105a600441688fcb01ca403a033c017047e0004110801d038e0144403869f005617342e9803b0702085c021c1d52b8a073c90f403b8022083c1058001005652341e38137041e000400e87d100560f1c00b821d047a08fc105948d044200448bc823726b6160c01d82bb03d20a8c02188c280cb401c7f08389024d01561f580d91fca401c807838d1451010e107800100564a64028801704160044403814b0eb203e420c804b2d46026c0cd403b841e00049ad85950b2600ac1e38017044208fc00e81c700a20044016806903b21d9c34882950085005600a800100560f1c00b823f00220144110801d038e176c09b86cd23120b3c10e8211041a015200ac02d000200ac1e38017047e004402880690ece4a64007815d003a1b348c480150bb604dc3e8803b041600e420c9383008704b40a2403b805a000401583c7002e08fc008805100d21d9c110801d038e176c09b86cd23120b3c3dd821d007604b414a804301ae0c7481f8311205d010e06a83e509663ec41888fb6807700444f383e5093228b48318a62805b005c11f8001044200740e3802b078e00442ed81370d9a4624167805100b200ec00b823f0002088400e81c70d3e016410e80430b2616543488295005a0834033402d802e012c0088dcf000200ac1e3801d0d9a462400a85cd2532174c08a85db026e08740288355005a066c1f28ba707f61c845ae402d802206fc0e78061005a021406b83e51c51012e02580108087005c11f8001044200740e3869f0ed6016401583c70022176c09b89ad253208f49ad806500860a540854065800200ac1e38011003a176c09b935b002e08fc11081c70b9a174c10e8067042e) (ReplayFast.packedGroup 5 0x6e008831f13fd0066009800f000e00140048003002e012c008820d047e000410e802b135a0f1c1aa8051044200b400e82bb05da071c15194f70d12055426f80630036006478480fa80330024001800700a20014108801f0021004e0048003000e003c0158001078e004c016875d21bd004e0018297001e001c0028009002e012c0088075041a08f4000802b078e4a6402882110c1a1fec1b681151a9a003432186cb029616a402c8927149e018c3a1873b012900360048003000e014400c8016800f000c02480050022001c70c8d651c4a02fc75a91890c660c840a78153028e004418a84e1000a000c0048001043a4624321863b044208341548211001a1fe44008013253a0604156945303b6021c6008dc3173230246928d2a801b0014001800900020884106801105523684013800d099a1fec2ca859100de0a5c02f8019801236f45cf8dc50132303a006c0030012000410e80050422005404b40078012000400580190042001c00180050422004440383c7290e0974773800d065a482401285690146367406f400d803200140a780110006002400083c706ea028c010800b000a08440064021800600240008011078e521c8c38377034d006600480610001005600480050422004404183e5174e109c58e4007801200041e38007002200240008003009208840d983a50f9e0f3400294870bb21fe41e39679029e054c05083750146002400282110022003604b802f038602ba001c00300130854002400380160024001808b0002002c00480030f923684002821104fa4a74ab7802906f9000e002800d04fa054c00882d9020e002c00480bf0002000c0028211002200a494c89ad06fa0afc25e94eb022a55ba006c00b0012004400680190082005200cc0110052046401b80b2802b00a41bf400d866a0012005c20d0009002600487f900162d4c22b80108017002c000400980020024005c005042200440149299135a01141b1811d04fa065c2af92d705bd0026002821102fd00160088005005200244018001078e514c06481cd0012200c00080050052514ca4683c701921f24a3487f9002209f419b80a72d3e0f542058e3106fa047455680568013004400280290012002c01f861d0c4203dc107837f0cda046c018400b8022001401480090002201c1e387cf27c20f2c10b80c90016054415c87f68017001401480010022002440393e1042e0f1c13e800f0d8a0104034836504a619bc03f4009823202cc01b827d008e029a002c011002a0adc0118009000a0e4cb4f80c10bee188425e40098046004400a82b7072e00240058021001a0adc074843d064600d2006c0230426))) (q (ReplayFast.packedGroup 3 0x4c00280190012000400587fb001e001c02580c70006005c01583c72532014410880110c6618d43358405231209d401c90c10b5205c200cc011000e003c03a80090002002c0098003005626b41e3929900a2005c403800d0f9e42b46d08019003a0bb40d7805e803b002400780070022018c0018221000a055c21a802728c6023c274401980120004001800700564a64008800f00ea014440390ad002626b41e382eb000a053400480010f9e183400882b70fee16042ca85912b3e13940be85308027003c00480010006001c01583c7253201440028011041a01d4025801300321fec1b6800d0d96016402f814d180a) (q (ReplayFast.packedGroup 2 0xadc04b821d0029003600480010006001c0159299002201d40288005001e26b4261852b100e42b4005800d00965ad40a683c706da0bac6a6805900361cf439c81a2801f00643fd800f000e012c00480010016000c00b801300560f1c94c80510022031c00e824907ea0b841d882b3249209d4b468eec803b) (ReplayFast.packedGroup 1 0x780090002000c003802b135a0f1c94c8051002e088400282110022002c00686711f3a1b1429581cb097e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37993 : (runProg 6 (evenMask 217) (s37993,get4 s37993 0) p37993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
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
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h64 h78 h80 h87 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u32 := (R u96 Z1625 96)
  have u95 := (R u128 (R u96 (R u80 Z1661 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1670 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1671 80) 96) 128)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37993 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u96 Z3305 96) 128),(R Z6975 u88 88),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),Z4792,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1678,Z5299,Z1678,Z1678⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6034,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z160,Z3575,(R Z7235 u88 88),Z160⟩,⟨Z1001,Z4921,Z1001,Z1001⟩,⟨Z1913,Z5437,Z1913,Z1913⟩,⟨(R u113 Z2602 113),Z6298,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3842,(R Z7610 u95 95),(R u23 Z303 23)⟩,⟨(R u23 Z1157 23),Z5049,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2062,Z5645,Z2062,Z2062⟩,⟨Z2778,(R Z6476 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z483,(R (R Z4457 u60 60) u124 124),Z483,Z483⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5170 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2229 107),Z5821,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2963,Z6788,Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3353,Z7031,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4835 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1772,Z5340,Z1772,Z1772⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6076,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z185,Z3620,Z7417,Z185⟩,⟨(R Z1039 u92 92),(R (R Z4949 u60 60) u124 124),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1968,Z5463,Z1968,Z1968⟩,⟨Z2664,Z6352,Z2664,Z2664⟩⟩,⟨⟨(R Z351 u87 87),Z3884,(R (R Z7665 u88 88) u95 95),(R Z351 u87 87)⟩,⟨(R u23 Z1207 23),(R Z5072 u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2085,Z5691,Z2085,Z2085⟩,⟨(R u23 Z2807 23),(R Z6554 u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u43 Z519 43),Z4677,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z5188 u78 78),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u43 Z2247 43),Z5848,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z2996 u124 124),(R Z6843 u92 92),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R Z7111 u88 88),(R u65 Z63 65)⟩,⟨Z926,Z4874,Z926,Z926⟩,⟨(R u107 Z1828 107),Z5365,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),(R Z6122 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3707,(R Z7448 u92 92),(R u65 Z227 65)⟩,⟨(R u30 Z1097 30),Z4987,(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1992,Z5499,Z1992,Z1992⟩,⟨(R u113 Z2712 113),Z6396,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4144 u78 78),(R Z7754 u92 92),(R Z378 u16 16)⟩,⟨Z1287,(R Z5096 u78 78),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5729 u60 60) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,Z6634,Z2847,Z2847⟩⟩,⟨⟨Z565,(R (R Z4725 u60 60) u124 124),Z565,Z565⟩,⟨Z1492,Z5210,Z1492,Z1492⟩,⟨(R u109 Z2313 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3121 45),Z6899,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3493,Z7191,(R u65 Z117 65)⟩,⟨(R Z984 u87 87),(R (R Z4902 u60 60) u124 124),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1875,Z5399,Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z6184,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,Z3764,Z7552,Z272⟩,⟨Z1128,Z5025,Z1128,Z1128⟩,⟨Z2046,Z5619,Z2046,Z2046⟩,⟨Z2754,Z6436,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z440 65),Z4252,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1313 30),(R Z5133 u78 78),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2202,Z5789,Z2202,Z2202⟩,⟨(R u128 Z2874 128),Z6696,(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4761 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 Z1537 30),Z5253,(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2330 45),(R Z5984 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3186 128),(R Z6947 u88 88),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R Z6979 u88 88),(R u1 Z18 1)⟩,⟨(R Z776 u95 95),(R (R Z4796 u60 60) u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5304 u60 60) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6046,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z164,Z3582,(R Z7251 u92 92),Z164⟩,⟨Z1005,Z4926,Z1005,Z1005⟩,⟨(R u109 Z1930 109),Z5441,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),(R Z6310 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3849,(R (R Z7633 u88 88) u92 92),(R u23 Z310 23)⟩,⟨(R u23 Z1162 23),Z5053,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2066,(R (R Z5651 u60 60) u124 124),Z2066,Z2066⟩,⟨Z2782,(R Z6484 u88 88),Z2782,Z2782⟩⟩,⟨⟨Z495,(R (R Z4504 u60 60) u124 124),Z495,Z495⟩,⟨Z1362,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1362,Z1362⟩,⟨(R u107 Z2234 107),(R (R Z5829 u60 60) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2971,Z6800,Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z35,Z3375,(R Z7070 u88 88),Z35⟩,⟨Z883,Z4844,Z883,Z883⟩,⟨Z1778,(R (R Z5349 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u49 Z2495 49),Z6088,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z189,Z3637,(R (R Z7424 u88 88) u92 92),Z189⟩,⟨(R u23 Z1044 23),Z4954,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1976,(R (R Z5478 u60 60) u124 124),Z1976,Z1976⟩,⟨Z2673,(R Z6362 u92 92),Z2673,Z2673⟩⟩,⟨⟨Z356,(R Z3980 u78 78),(R Z7674 u88 88),Z356⟩,⟨Z1214,(R Z5079 u78 78),Z1214,Z1214⟩,⟨Z2089,Z5697,Z2089,Z2089⟩,⟨Z2830,(R Z6564 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z530 43),Z4687,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1415,(R Z5192 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2270 107),Z5853,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3011 43),Z6870,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R Z7116 u88 88),(R u65 Z67 65)⟩,⟨Z932,(R (R Z4880 u60 60) u124 124),Z932,Z932⟩,⟨Z1841,(R (R Z5370 u60 60) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2518 113),(R Z6138 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3715,(R Z7464 u95 95),(R u65 Z237 65)⟩,⟨(R u30 Z1103 30),Z4996,(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2012,(R (R Z5506 u60 60) u124 124),Z2012,Z2012⟩,⟨(R u113 Z2719 113),Z6408,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z383,(R Z4172 u78 78),(R Z7805 u95 95),Z383⟩,⟨Z1299,(R Z5115 u78 78),Z1299,Z1299⟩,⟨Z2171,Z5738,Z2171,Z2171⟩,⟨Z2856,Z6658,Z2856,Z2856⟩⟩,⟨⟨(R Z588 u16 16),(R Z4733 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5217,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2317 109),Z5871,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3141 109),(R Z6907 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3515,(R Z7203 u88 88),(R u65 Z127 65)⟩,⟨Z989,(R Z4906 u78 78),Z989,Z989⟩,⟨Z1879,(R (R Z5405 u60 60) u124 124),Z1879,Z1879⟩,⟨(R u113 Z2551 113),(R Z6196 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3795,(R (R Z7570 u88 88) u95 95),Z283⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5033 u60 60) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2050,Z5628,Z2050,Z2050⟩,⟨Z2760,Z6444,Z2760,Z2760⟩⟩,⟨⟨Z459,Z4324,Z459,Z459⟩,⟨(R u30 Z1319 30),(R Z5144 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2206,Z5798,Z2206,Z2206⟩,⟨(R u128 Z2883 128),(R Z6719 u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4766 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R u30 Z1541 30) u32 32),Z5263,(R (R u30 Z1541 30) u32 32),(R (R u30 Z1541 30) u32 32)⟩,⟨(R u45 Z2334 45),(R Z6000 u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u94 94),(R Z6959 u88 88),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,Z6990,(R u65 Z22 65)⟩,⟨(R u96 (R u80 Z820 80) 96),Z4804,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1749,Z5309,Z1749,Z1749⟩,⟨Z2435,(R Z6054 u88 88),Z2435,Z2435⟩⟩,⟨⟨Z175,Z3587,(R Z7255 u92 92),Z175⟩,⟨Z1009,(R (R Z4934 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1950,Z5447,Z1950,Z1950⟩,⟨Z2626,Z6328,Z2626,Z2626⟩⟩,⟨⟨Z333,Z3868,(R (R (R Z7644 u88 88) u92 92) u95 95),Z333⟩,⟨(R u23 Z1166 23),(R Z5057 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2076,Z5661,Z2076,Z2076⟩,⟨Z2786,(R Z6502 u95 95),Z2786,Z2786⟩⟩,⟨⟨Z505,Z4548,Z505,Z505⟩,⟨Z1382,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1382,Z1382⟩,⟨(R u107 Z2238 107),(R (R Z5836 u60 60) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2982,Z6814,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3399,(R Z7085 u92 92),(R u1 Z39 1)⟩,⟨Z906,Z4854,Z906,Z906⟩,⟨Z1782,Z5354,Z1782,Z1782⟩,⟨(R u113 Z2506 113),Z6102,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z193,Z3647,(R Z7429 u88 88),Z193⟩,⟨Z1088,Z4962,Z1088,Z1088⟩,⟨Z1982,(R (R Z5485 u60 60) u124 124),Z1982,Z1982⟩,⟨(R Z2678 u124 124),Z6378,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z363,Z4044,(R Z7680 u88 88),Z363⟩,⟨Z1254,(R Z5083 u78 78),Z1254,Z1254⟩,⟨Z2096,(R (R Z5702 u60 60) u124 124),Z2096,Z2096⟩,⟨(R Z2837 u87 87),(R Z6610 u95 95),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4700 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1434 u32 32),Z5199,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u45 Z2299 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),Z6887,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3462,Z7159,(R u65 Z71 65)⟩,⟨(R u23 Z941 23),(R (R Z4886 u60 60) u124 124),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1856,Z5385,Z1856,Z1856⟩,⟨(R u49 Z2523 49),Z6150,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z249,Z3735,Z7479,Z249⟩,⟨(R u30 Z1109 30),Z5001,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2021,(R (R Z5595 u60 60) u124 124),Z2021,Z2021⟩,⟨Z2731,(R Z6420 u95 95),Z2731,Z2731⟩⟩,⟨⟨Z392,(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z7815 u95 95),Z392⟩,⟨Z1305,(R Z5123 u78 78),Z1305,Z1305⟩,⟨Z2178,Z5742,Z2178,Z2178⟩,⟨(R Z2864 u64 64),Z6674,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u80 Z596 80),Z4749,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1518 u95 95),Z5236,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2322 109),Z5960,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3150 109),(R Z6934 u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z141,Z3546,Z7223,Z141⟩,⟨Z993,(R Z4913 u78 78),Z993,Z993⟩,⟨Z1885,Z5410,Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z6210,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3813,(R Z7574 u88 88),Z292⟩,⟨(R u23 Z1149 23),(R (R Z5039 u60 60) u124 124),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2054,Z5632,Z2054,Z2054⟩,⟨Z2769,(R (R Z6456 u88 88) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z470,(R (R Z4358 u60 60) u124 124),Z470,Z470⟩,⟨(R u30 Z1325 30),(R Z5158 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u43 Z2221 43),(R (R Z5808 u60 60) u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2924 113),Z6742,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z663 109),Z4772,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1585,Z5278,Z1585,Z1585⟩,⟨(R u45 Z2338 45),Z6010,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3235 u64 64),Z6964,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,(R Z7013 u95 95),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4826,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,Z5321,Z1768,Z1768⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6064 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z180,Z3601,(R Z7401 u92 92),Z180⟩,⟨Z1025,Z4940,Z1025,Z1025⟩,⟨Z1962,Z5457,Z1962,Z1962⟩,⟨Z2651,Z6336,Z2651,Z2651⟩⟩,⟨⟨(R Z347 u87 87),Z3878,(R (R Z7650 u88 88) u92 92),(R Z347 u87 87)⟩,⟨(R u23 Z1173 23),(R Z5066 u78 78),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2080,Z5685,Z2080,Z2080⟩,⟨(R u23 Z2796 23),(R (R Z6540 u92 92) u95 95),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4640 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1386,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1386,Z1386⟩,⟨Z2242,Z5843,Z2242,Z2242⟩,⟨Z2992,(R Z6824 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3412,Z7104,(R u1 Z43 1)⟩,⟨Z921,Z4868,Z921,Z921⟩,⟨(R u107 Z1815 107),Z5358,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2510 113),Z6114,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3675,(R Z7434 u92 92),(R u1 Z201 1)⟩,⟨Z1093,Z4982,Z1093,Z1093⟩,⟨Z1988,Z5494,Z1988,Z1988⟩,⟨(R u49 Z2682 49),Z6388,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,Z4116,(R (R Z7689 u92 92) u95 95),Z372⟩,⟨Z1281,(R Z5087 u78 78),Z1281,Z1281⟩,⟨Z2101,(R (R Z5722 u60 60) u124 124),Z2101,Z2101⟩,⟨Z2841,(R Z6620 u95 95),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z556 107),Z4716,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1467 30),(R (R Z5205 u60 60) u124 124),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2309 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3047 u124 124),Z6894,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,Z7167,(R u1 Z91 1)⟩,⟨Z971,(R (R Z4895 u60 60) u124 124),Z971,Z971⟩,⟨Z1867,Z5392,Z1867,Z1867⟩,⟨(R u49 Z2527 49),Z6160,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3760,(R (R Z7504 u88 88) u95 95),Z263⟩,⟨(R u30 Z1113 30),(R (R Z5009 u60 60) u124 124),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2038,Z5604,Z2038,Z2038⟩,⟨Z2748,Z6428,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4241 u60 60) u124 124),Z7843,(R u1 Z414 1)⟩,⟨Z1309,(R Z5127 u78 78),Z1309,Z1309⟩,⟨Z2197,(R (R Z5747 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u128 Z2868 128),Z6682,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4753 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u30 Z1527 30),Z5245,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u109 Z2326 109),Z5976,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u30 Z3165 30),Z6941,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨Z152,Z3553,(R (R Z7230 u88 88) u95 95),Z152⟩,⟨Z997,(R Z4917 u78 78),Z997,Z997⟩,⟨Z1889,(R (R Z5416 u60 60) u124 124),Z1889,Z1889⟩,⟨Z2574,Z6222,Z2574,Z2574⟩⟩,⟨⟨(R Z297 u78 78),Z3823,Z7586,(R Z297 u78 78)⟩,⟨(R u23 Z1153 23),(R (R Z5044 u60 60) u124 124),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2058,(R (R Z5640 u60 60) u124 124),Z2058,Z2058⟩,⟨Z2774,(R Z6468 u88 88),Z2774,Z2774⟩⟩,⟨⟨Z475,Z4365,Z475,Z475⟩,⟨Z1343,(R Z5164 u78 78),Z1343,Z1343⟩,⟨(R u43 Z2225 43),(R (R Z5815 u60 60) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2942,Z6779,Z2942,Z2942⟩⟩,⟨⟨(R u30 Z688 30),Z4783,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u23 Z1589 23),Z5293,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2360 109),Z6018,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6969,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u96 Z3306 96) 128),(R Z6976 u88 88),(R u1 Z4 1)⟩,⟨(R Z748 u16 16),Z4793,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5300 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6036,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z161,Z3578,(R Z7236 u88 88),Z161⟩,⟨Z1002,Z4922,Z1002,Z1002⟩,⟨(R u109 Z1918 109),Z5438,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),Z6300,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3843,Z7623,(R u23 Z306 23)⟩,⟨(R u23 Z1158 23),Z5050,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2063,(R (R Z5647 u60 60) u124 124),Z2063,Z2063⟩,⟨Z2779,(R Z6478 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z485,(R (R Z4458 u60 60) u124 124),Z485,Z485⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5171 u78 78),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2230 107),(R (R Z5825 u60 60) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2965,Z6789,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,Z7032,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4836,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1774,Z5341,Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z6080,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z186,Z3632,Z7418,Z186⟩,⟨(R (R Z1040 u88 88) u92 92),Z4950,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1969,Z5473,Z1969,Z1969⟩,⟨Z2666,(R Z6354 u88 88),Z2666,Z2666⟩⟩,⟨⟨(R Z352 u87 87),Z3885,(R Z7668 u88 88),(R Z352 u87 87)⟩,⟨(R u23 Z1208 23),(R Z5075 u78 78),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2086,Z5692,Z2086,Z2086⟩,⟨Z2816,(R Z6558 u92 92),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z521 43),Z4679,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1410 u92 92),(R Z5189 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2249 43),(R (R Z5850 u60 60) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2997,(R Z6857 u95 95),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R Z7112 u88 88),(R u65 Z64 65)⟩,⟨Z927,Z4876,Z927,Z927⟩,⟨(R u107 Z1830 107),Z5366,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2515 113),(R Z6124 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3708,(R Z7449 u92 92),(R u65 Z231 65)⟩,⟨Z1098,(R (R Z4988 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1993,(R (R Z5500 u60 60) u124 124),Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R Z6402 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4146 u78 78),(R Z7755 u92 92),(R Z379 u16 16)⟩,⟨Z1292,(R Z5098 u78 78),Z1292,Z1292⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5731,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,Z6638,Z2850,Z2850⟩⟩,⟨⟨Z579,(R (R Z4726 u60 60) u124 124),Z579,Z579⟩,⟨Z1509,Z5211,Z1509,Z1509⟩,⟨(R u109 Z2314 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3134 109),Z6904,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R Z7192 u92 92),(R u65 Z118 65)⟩,⟨(R Z985 u87 87),Z4903,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1876,(R (R Z5400 u60 60) u124 124),Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R Z6186 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z273,Z3765,Z7561,Z273⟩,⟨Z1131,(R (R Z5026 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2047,Z5621,Z2047,Z2047⟩,⟨Z2756,Z6438,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z446 65),Z4268,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1314 30),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2203,Z5791,Z2203,Z2203⟩,⟨(R u128 Z2877 128),Z6702,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4763 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1538 30),(R (R Z5255 u60 60) u124 124),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2331 45),(R Z5990 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3195 128),Z6948,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,(R Z6980 u88 88),(R u65 Z19 65)⟩,⟨(R u96 (R u80 Z809 80) 96),Z4797,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5305,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6048,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z165,Z3583,(R Z7252 u92 92),Z165⟩,⟨Z1006,Z4931,Z1006,Z1006⟩,⟨(R u109 Z1931 109),Z5442,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),(R Z6312 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z318,Z3854,(R (R Z7635 u88 88) u95 95),Z318⟩,⟨(R u23 Z1163 23),(R (R Z5054 u60 60) u124 124),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2067,Z5652,Z2067,Z2067⟩,⟨Z2783,(R Z6486 u88 88),Z2783,Z2783⟩⟩,⟨⟨Z499,Z4536,Z499,Z499⟩,⟨Z1365,(R Z5176 u78 78),Z1365,Z1365⟩,⟨(R u107 Z2235 107),Z5830,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2972 u60 60),Z6801,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3378,Z7076,(R u1 Z36 1)⟩,⟨Z894,(R (R Z4846 u60 60) u124 124),Z894,Z894⟩,⟨Z1779,Z5350,Z1779,Z1779⟩,⟨(R u49 Z2496 49),Z6092,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z190,Z3639,(R (R Z7426 u88 88) u95 95),Z190⟩,⟨Z1067,Z4958,Z1067,Z1067⟩,⟨Z1979,Z5481,Z1979,Z1979⟩,⟨(R Z2675 u124 124),(R Z6364 u92 92),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z357,Z3985,(R Z7675 u88 88),Z357⟩,⟨Z1217,(R Z5080 u78 78),Z1217,Z1217⟩,⟨Z2091,(R (R Z5699 u60 60) u124 124),Z2091,Z2091⟩,⟨Z2834,(R Z6602 u95 95),Z2834,Z2834⟩⟩,⟨⟨(R u43 Z531 43),Z4688,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1416,Z5195,Z1416,Z1416⟩,⟨(R u107 Z2272 107),(R (R Z5854 u60 60) u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3016 43),Z6871,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R Z7148 u95 95),(R u65 Z68 65)⟩,⟨Z933,Z4881,Z933,Z933⟩,⟨Z1849,Z5372,Z1849,Z1849⟩,⟨(R u113 Z2519 113),(R Z6140 u95 95),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,(R Z7465 u95 95),(R u65 Z239 65)⟩,⟨(R u30 Z1104 30),Z4997,(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2017,(R (R Z5507 u60 60) u124 124),Z2017,Z2017⟩,⟨(R u113 Z2720 113),(R Z6410 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z384 80),(R (R (R Z4177 u60 60) u78 78) u124 124),(R Z7808 u95 95),(R u80 Z384 80)⟩,⟨Z1301,(R Z5116 u78 78),Z1301,Z1301⟩,⟨Z2175,Z5739,Z2175,Z2175⟩,⟨Z2859,Z6660,Z2859,Z2859⟩⟩,⟨⟨(R Z590 u16 16),Z4738,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5219 u60 60) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2319 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3143 109),Z6913,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3517,(R Z7215 u88 88),(R u65 Z128 65)⟩,⟨Z990,(R Z4908 u78 78),Z990,Z990⟩,⟨Z1880,Z5406,Z1880,Z1880⟩,⟨(R u113 Z2552 113),(R Z6202 u95 95),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3800,(R Z7571 u88 88),Z285⟩,⟨(R (R Z1145 u88 88) u94 94),Z5034,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2051,(R (R Z5629 u60 60) u124 124),Z2051,Z2051⟩,⟨Z2763,(R Z6450 u88 88),Z2763,Z2763⟩⟩,⟨⟨Z460,Z4340,Z460,Z460⟩,⟨(R u30 Z1320 30),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u43 Z2212 43),(R (R Z5799 u60 60) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2889 u88 88),Z6725,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4767 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R u30 Z1545 30) u32 32),(R (R Z5265 u60 60) u124 124),(R (R u30 Z1545 30) u32 32),(R (R u30 Z1545 30) u32 32)⟩,⟨(R u45 Z2335 45),Z6002,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z6960,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R Z6997 u92 92),(R u65 Z23 65)⟩,⟨(R u96 (R u80 Z822 80) 96),Z4806,(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨Z1754,(R (R Z5310 u60 60) u124 124),Z1754,Z1754⟩,⟨(R Z2456 u64 64),(R Z6056 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z176,Z3589,(R Z7270 u95 95),Z176⟩,⟨Z1014,Z4935,Z1014,Z1014⟩,⟨Z1955,Z5448,Z1955,Z1955⟩,⟨Z2628,Z6330,Z2628,Z2628⟩⟩,⟨⟨Z335,Z3873,(R (R Z7646 u88 88) u92 92),Z335⟩,⟨(R u23 Z1167 23),(R Z5058 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2077,Z5662,Z2077,Z2077⟩,⟨Z2787,(R Z6504 u95 95),Z2787,Z2787⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4612 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,(R Z5181 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2239 107),Z5837,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2989,(R (R Z6819 u88 88) u92 92),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3401,Z7091,(R u1 Z40 1)⟩,⟨Z907,(R (R Z4856 u60 60) u124 124),Z907,Z907⟩,⟨Z1784,Z5355,Z1784,Z1784⟩,⟨(R u113 Z2507 113),Z6104,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z194,Z3654,(R Z7430 u88 88),Z194⟩,⟨(R Z1089 u87 87),(R (R Z4963 u60 60) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1983,Z5488,Z1983,Z1983⟩,⟨(R Z2679 u124 124),Z6382,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z365,Z4080,(R Z7682 u88 88),Z365⟩,⟨Z1275,(R Z5084 u78 78),Z1275,Z1275⟩,⟨Z2097,(R (R Z5705 u60 60) u124 124),Z2097,Z2097⟩,⟨(R Z2838 u87 87),(R Z6612 u95 95),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z548 107),Z4704,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1435 u32 32) u60 60),Z5200,(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R u45 Z2300 45),Z5858,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),Z6888,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z87,Z3463,Z7160,Z87⟩,⟨(R u23 Z953 23),Z4887,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1862,Z5386,Z1862,Z1862⟩,⟨(R u49 Z2524 49),Z6152,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z258,Z3756,Z7484,Z258⟩,⟨(R u30 Z1110 30),Z5004,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2028,Z5597,Z2028,Z2028⟩,⟨Z2734,Z6422,Z2734,Z2734⟩⟩,⟨⟨(R u80 Z394 80),(R Z4184 u78 78),Z7833,(R u80 Z394 80)⟩,⟨Z1306,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1306,Z1306⟩,⟨Z2193,(R (R Z5744 u60 60) u124 124),Z2193,Z2193⟩,⟨(R Z2865 u64 64),Z6676,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u80 Z602 80),Z4750,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u30 Z1524 30),Z5241,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2323 109),Z5962,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3151 109),(R Z6936 u92 92),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z146,Z3547,Z7225,Z146⟩,⟨Z994,(R Z4914 u78 78),Z994,Z994⟩,⟨Z1886,Z5411,Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z6214,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3814,(R Z7575 u88 88),(R Z294 u78 78)⟩,⟨(R u23 Z1150 23),Z5040,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2055,(R (R Z5635 u60 60) u124 124),Z2055,Z2055⟩,⟨Z2770,(R (R Z6462 u88 88) u95 95),Z2770,Z2770⟩⟩,⟨⟨Z471,(R (R Z4359 u60 60) u124 124),Z471,Z471⟩,⟨(R u30 Z1326 30),(R Z5160 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u43 Z2222 43),Z5809,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),Z6744,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4773,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u23 Z1586 23),(R (R Z5282 u60 60) u124 124),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u45 Z2339 45),Z6012,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3236 u64 64),Z6966,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3339,Z7018,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4827,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1769,Z5323,Z1769,Z1769⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6070 u95 95),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z181,Z3602,Z7406,Z181⟩,⟨Z1031,Z4941,Z1031,Z1031⟩,⟨Z1965,Z5458,Z1965,Z1965⟩,⟨(R Z2652 u60 60),Z6338,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z348,Z3880,(R (R Z7662 u88 88) u95 95),Z348⟩,⟨(R u23 Z1202 23),(R Z5068 u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2081,Z5686,Z2081,Z2081⟩,⟨(R u23 Z2797 23),(R Z6542 u92 92),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z511 u78 78),Z4644,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1401,(R Z5185 u78 78),Z1401,Z1401⟩,⟨(R u43 Z2243 43),(R (R Z5844 u60 60) u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2993 u124 124),(R Z6825 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3415,Z7105,(R u1 Z44 1)⟩,⟨Z922,Z4871,Z922,Z922⟩,⟨(R u107 Z1818 107),(R (R Z5360 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2511 113),Z6116,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3680,Z7441,(R u65 Z221 65)⟩,⟨(R Z1094 u87 87),Z4983,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1989,Z5495,Z1989,Z1989⟩,⟨(R u49 Z2688 49),Z6390,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z374 u16 16),Z4120,(R Z7693 u92 92),(R Z374 u16 16)⟩,⟨Z1283,(R Z5089 u78 78),Z1283,Z1283⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5723,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,(R Z6622 u95 95),Z2843,Z2843⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4721 u60 60) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u30 Z1468 30),Z5206,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2310 45),Z5862,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3105,Z6895,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,Z7170,(R u1 Z92 1)⟩,⟨Z972,Z4896,Z972,Z972⟩,⟨Z1869,(R (R Z5394 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z6174,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3761,(R Z7507 u88 88),Z267⟩,⟨Z1114,Z5010,Z1114,Z1114⟩,⟨Z2041,(R (R Z5605 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2749,Z6430,Z2749,Z2749⟩⟩,⟨⟨Z429,(R (R Z4242 u60 60) u124 124),Z429,Z429⟩,⟨Z1310,(R Z5130 u78 78),Z1310,Z1310⟩,⟨Z2199,Z5749,Z2199,Z2199⟩,⟨Z2869,Z6690,Z2869,Z2869⟩⟩,⟨⟨Z618,(R Z4755 u78 78),Z618,Z618⟩,⟨(R u30 Z1528 30),Z5247,(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2327 109),Z5978,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u30 Z3176 30),Z6942,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨Z156,Z3557,(R Z7232 u88 88),Z156⟩,⟨Z998,(R (R (R Z4918 u60 60) u78 78) u124 124),Z998,Z998⟩,⟨Z1890,Z5417,Z1890,Z1890⟩,⟨Z2575,Z6226,Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),Z3826,(R Z7593 u92 92),(R Z298 u78 78)⟩,⟨(R u23 Z1154 23),Z5045,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2059,Z5641,Z2059,Z2059⟩,⟨Z2775,(R Z6470 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z477,Z4440,Z477,Z477⟩,⟨Z1353,(R Z5167 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2226 107),Z5818,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,Z6780,Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),Z4786,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u23 Z1590 23),(R (R Z5295 u60 60) u124 124),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2361 109),Z6020,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6971 u88 88),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u96 Z3310 96) 128),(R Z6977 u88 88),(R u1 Z5 1)⟩,⟨(R Z749 u16 16),Z4794,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5301,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6042,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z162,Z3579,(R Z7238 u92 92),Z162⟩,⟨Z1003,Z4924,Z1003,Z1003⟩,⟨(R u109 Z1924 109),Z5439,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),(R Z6302 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3845,Z7628,(R u23 Z308 23)⟩,⟨(R u23 Z1160 23),(R (R Z5051 u60 60) u124 124),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2064,Z5648,Z2064,Z2064⟩,⟨Z2780,(R Z6480 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z488,(R (R Z4459 u60 60) u124 124),Z488,Z488⟩,⟨Z1360,(R Z5173 u78 78),Z1360,Z1360⟩,⟨(R u107 Z2232 107),Z5826,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2966,(R Z6794 u88 88),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,Z7040,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4837,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1775,Z5347,Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z6084,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z187,Z3633,Z7419,Z187⟩,⟨(R (R Z1041 u88 88) u92 92),Z4951,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1972,Z5474,Z1972,Z1972⟩,⟨Z2667,(R Z6356 u88 88),Z2667,Z2667⟩⟩,⟨⟨Z353,Z3886,(R Z7669 u88 88),Z353⟩,⟨(R u23 Z1211 23),(R Z5076 u78 78),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2087,(R (R Z5695 u60 60) u124 124),Z2087,Z2087⟩,⟨Z2819,(R Z6560 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4684 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (R Z5190 u60 60) u78 78) u124 124),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u43 Z2251 43),(R (R Z5851 u60 60) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2998 u124 124),Z6863,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R Z7114 u88 88),(R u65 Z65 65)⟩,⟨Z930,Z4878,Z930,Z930⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R Z6130 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R Z7450 u92 92),(R u65 Z232 65)⟩,⟨Z1099,Z4989,Z1099,Z1099⟩,⟨Z1994,Z5502,Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R Z6404 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,(R Z4148 u78 78),(R Z7759 u92 92),Z380⟩,⟨Z1293,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5735 u60 60) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,Z6640,Z2852,Z2852⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4727 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1510,Z5214,Z1510,Z1510⟩,⟨(R u109 Z2315 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3137 109),(R Z6905 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3496,Z7198,(R u65 Z125 65)⟩,⟨Z986,(R Z4904 u78 78),Z986,Z986⟩,⟨Z1877,Z5401,Z1877,Z1877⟩,⟨(R u113 Z2549 113),(R Z6188 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3773,(R Z7567 u88 88),Z276⟩,⟨Z1140,Z5029,Z1140,Z1140⟩,⟨Z2048,(R (R Z5622 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2757,Z6440,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4301 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,(R Z5136 u78 78),Z1317,Z1317⟩,⟨Z2204,Z5792,Z2204,Z2204⟩,⟨Z2878,Z6713,Z2878,Z2878⟩⟩,⟨⟨(R u45 Z631 45),(R Z4764 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1539 30),Z5257,(R u30 Z1539 30),(R u30 Z1539 30)⟩,⟨(R u45 Z2332 45),(R Z5992 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3196 128),Z6955,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3321,(R Z6982 u92 92),(R u65 Z20 65)⟩,⟨(R u96 (R u80 Z811 80) 96),Z4800,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1731,Z5306,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6050,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z173,Z3585,(R Z7253 u92 92),Z173⟩,⟨Z1007,Z4932,Z1007,Z1007⟩,⟨Z1939,Z5443,Z1939,Z1939⟩,⟨(R u113 Z2616 113),(R Z6318 u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3861,(R Z7639 u88 88),(R u23 Z320 23)⟩,⟨(R u23 Z1164 23),(R (R Z5055 u60 60) u124 124),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2068,Z5658,Z2068,Z2068⟩,⟨Z2784,(R Z6488 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z500,(R (R Z4542 u60 60) u124 124),Z500,Z500⟩,⟨Z1371,(R Z5177 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2236 107),(R (R Z5832 u60 60) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2978,(R Z6806 u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3392,Z7079,(R u1 Z37 1)⟩,⟨Z904,Z4847,Z904,Z904⟩,⟨Z1780,Z5351,Z1780,Z1780⟩,⟨(R u49 Z2499 49),Z6094,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z191,Z3641,(R Z7427 u88 88),Z191⟩,⟨Z1076,Z4960,Z1076,Z1076⟩,⟨Z1980,Z5483,Z1980,Z1980⟩,⟨(R Z2676 u124 124),(R Z6372 u95 95),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z359,(R (R Z4038 u60 60) u124 124),(R Z7678 u88 88),Z359⟩,⟨Z1220,(R Z5081 u78 78),Z1220,Z1220⟩,⟨Z2092,Z5700,Z2092,Z2092⟩,⟨(R Z2835 u87 87),(R Z6606 u95 95),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4692,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1421,Z5196,Z1421,Z1421⟩,⟨(R u107 Z2273 107),Z5855,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),Z6872,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3458,(R Z7149 u95 95),(R u65 Z69 65)⟩,⟨Z934,Z4884,Z934,Z934⟩,⟨Z1850,Z5382,Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z6146,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z244,Z3719,Z7470,Z244⟩,⟨(R u30 Z1106 30),(R (R Z4999 u60 60) u124 124),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2018,Z5587,Z2018,Z2018⟩,⟨(R u113 Z2725 113),(R Z6412 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u80 Z388 80),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z7809 u95 95),(R u80 Z388 80)⟩,⟨Z1302,(R Z5119 u78 78),Z1302,Z1302⟩,⟨Z2176,(R (R Z5740 u60 60) u124 124),Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z6662,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4740,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5221,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2320 109),Z5956,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3145 109),Z6915,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3521,Z7216,(R u65 Z130 65)⟩,⟨Z991,(R Z4909 u78 78),Z991,Z991⟩,⟨Z1882,Z5408,Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R Z6204 u95 95),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,Z3810,(R Z7572 u88 88),Z286⟩,⟨(R Z1146 u94 94),Z5037,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2052,Z5630,Z2052,Z2052⟩,⟨Z2764,(R Z6452 u88 88),Z2764,Z2764⟩⟩,⟨⟨Z462,Z4356,Z462,Z462⟩,⟨Z1323,(R Z5146 u78 78),Z1323,Z1323⟩,⟨(R u43 Z2213 43),(R (R Z5804 u60 60) u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),Z6727,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z659 109),Z4768,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u23 Z1583 23),Z5266,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2336 45),Z6006,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3232 u64 64),(R Z6961 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,(R Z6999 u92 92),(R u65 Z24 65)⟩,⟨(R u96 (R u80 Z823 80) 96),Z4808,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1755,(R (R Z5311 u60 60) u124 124),Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z6060,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z177,Z3598,Z7281,Z177⟩,⟨Z1018,Z4936,Z1018,Z1018⟩,⟨Z1956,(R (R Z5451 u60 60) u124 124),Z1956,Z1956⟩,⟨Z2647,Z6332,Z2647,Z2647⟩⟩,⟨⟨Z341,Z3874,(R (R Z7647 u88 88) u92 92),Z341⟩,⟨(R u23 Z1168 23),(R Z5060 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2078,(R (R Z5677 u60 60) u124 124),Z2078,Z2078⟩,⟨Z2789,Z6518,Z2789,Z2789⟩⟩,⟨⟨(R Z507 u78 78),Z4616,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1384,(R Z5182 u78 78),Z1384,Z1384⟩,⟨(R u107 Z2240 107),(R (R Z5840 u60 60) u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2990,(R (R Z6821 u88 88) u95 95),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3403,(R Z7095 u88 88),(R u1 Z41 1)⟩,⟨Z908,Z4857,Z908,Z908⟩,⟨(R u43 Z1789 43),Z5356,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2508 113),Z6110,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3670,(R Z7431 u88 88),(R u1 Z195 1)⟩,⟨(R Z1090 u87 87),Z4965,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1985,Z5489,Z1985,Z1985⟩,⟨(R Z2680 u124 124),Z6384,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z366,Z4108,(R Z7683 u88 88),Z366⟩,⟨Z1276,(R (R (R Z5085 u60 60) u78 78) u124 124),Z1276,Z1276⟩,⟨Z2099,(R (R Z5706 u60 60) u124 124),Z2099,Z2099⟩,⟨(R Z2839 u87 87),(R Z6616 u95 95),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),Z4708,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1439 u32 32) u60 60),Z5201,(R (R Z1439 u32 32) u60 60),(R (R Z1439 u32 32) u60 60)⟩,⟨(R u45 Z2301 45),Z5859,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R Z6889 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z88,Z3464,Z7161,Z88⟩,⟨Z960,(R (R Z4891 u60 60) u124 124),Z960,Z960⟩,⟨Z1863,(R (R Z5387 u60 60) u124 124),Z1863,Z1863⟩,⟨(R u49 Z2525 49),Z6154,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3758,(R Z7489 u88 88),Z261⟩,⟨Z1111,Z5007,Z1111,Z1111⟩,⟨Z2032,Z5599,Z2032,Z2032⟩,⟨Z2737,Z6424,Z2737,Z2737⟩⟩,⟨⟨(R u80 Z397 80),(R Z4188 u78 78),Z7834,(R u80 Z397 80)⟩,⟨Z1307,(R Z5125 u78 78),Z1307,Z1307⟩,⟨Z2194,Z5745,Z2194,Z2194⟩,⟨(R Z2866 u64 64),Z6678,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u80 Z604 80),(R Z4751 u78 78),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u30 Z1525 30),Z5242,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u109 Z2324 109),Z5972,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3153,(R Z6938 u95 95),Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z149,Z3548,(R Z7227 u88 88),Z149⟩,⟨Z995,(R Z4915 u78 78),Z995,Z995⟩,⟨Z1887,(R (R Z5412 u60 60) u124 124),Z1887,Z1887⟩,⟨(R u113 Z2557 113),Z6218,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3816,(R Z7576 u88 88),(R Z295 u78 78)⟩,⟨(R u23 Z1151 23),Z5042,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2056,Z5636,Z2056,Z2056⟩,⟨Z2772,(R (R Z6464 u88 88) u95 95),Z2772,Z2772⟩⟩,⟨⟨Z472,(R (R Z4360 u60 60) u124 124),Z472,Z472⟩,⟨Z1341,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1341,Z1341⟩,⟨(R u43 Z2223 43),(R (R Z5811 u60 60) u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2934 113),Z6745,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4781 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u23 Z1587 23),(R (R Z5289 u60 60) u124 124),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 Z2356 109),Z6014,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u128 Z3242 128),Z6967,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3351,Z7023,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4833,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,(R (R Z5324 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6072 u95 95),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z182,Z3603,(R Z7411 u88 88),Z182⟩,⟨(R (R Z1036 u88 88) u92 92),Z4943,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1966,Z5459,Z1966,Z1966⟩,⟨Z2660,Z6340,Z2660,Z2660⟩⟩,⟨⟨(R Z349 u87 87),Z3881,(R (R Z7663 u88 88) u95 95),(R Z349 u87 87)⟩,⟨(R u23 Z1204 23),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2082,Z5688,Z2082,Z2082⟩,⟨(R u23 Z2802 23),(R Z6550 u92 92),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z512,Z4645,Z512,Z512⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5186 u78 78),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u43 Z2244 43),Z5846,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2994 u124 124),Z6833,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R (R Z7108 u88 88) u92 92),(R u1 Z45 1)⟩,⟨Z923,Z4872,Z923,Z923⟩,⟨(R u107 Z1819 107),Z5361,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2512 113),Z6118,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,Z7442,(R u65 Z225 65)⟩,⟨Z1095,Z4985,Z1095,Z1095⟩,⟨Z1990,(R (R Z5496 u60 60) u124 124),Z1990,Z1990⟩,⟨(R u49 Z2693 49),Z6392,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4124 u78 78),(R Z7694 u92 92),(R Z375 u16 16)⟩,⟨Z1284,(R Z5091 u78 78),Z1284,Z1284⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5724,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,(R Z6624 u95 95),Z2844,Z2844⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4722 u60 60) u124 124),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u30 Z1470 30),Z5207,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2311 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3108 45),Z6897,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3489,Z7189,(R u65 Z115 65)⟩,⟨Z982,(R (R Z4898 u60 60) u124 124),Z982,Z982⟩,⟨Z1870,Z5395,Z1870,Z1870⟩,⟨(R u49 Z2529 49),Z6178,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z268,Z3762,(R Z7508 u88 88),Z268⟩,⟨(R u30 Z1115 30),Z5011,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2043,Z5606,Z2043,Z2043⟩,⟨Z2750,Z6432,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4243 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1311,(R Z5131 u78 78),Z1311,Z1311⟩,⟨Z2200,(R (R Z5750 u60 60) u124 124),Z2200,Z2200⟩,⟨(R u128 Z2871 128),Z6692,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4756 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1529 30),Z5251,(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u109 Z2328 109),Z5980,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3179 u64 64),Z6943,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z158,Z3560,(R Z7233 u88 88),Z158⟩,⟨Z999,(R Z4919 u78 78),Z999,Z999⟩,⟨(R u45 Z1892 45),Z5432,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),Z6294,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3829,(R Z7595 u92 92),(R Z299 u78 78)⟩,⟨(R u23 Z1155 23),Z5046,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2060,Z5642,Z2060,Z2060⟩,⟨Z2776,(R Z6472 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z478,Z4452,Z478,Z478⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5168 u78 78),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2227 107),Z5819,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2952,(R Z6781 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z724,Z4788,Z724,Z724⟩,⟨Z1591,Z5296,Z1591,Z1591⟩,⟨(R u109 Z2363 109),Z6030,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u96 Z3300 96) 128),(R (R Z6972 u88 88) u92 92),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R Z3311 u124 124) 128),(R Z6978 u88 88),(R u1 Z9 1)⟩,⟨(R u80 Z752 80),Z4795,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5302,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6044,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z163,Z3581,(R Z7250 u92 92),Z163⟩,⟨Z1004,Z4925,Z1004,Z1004⟩,⟨(R u109 Z1925 109),(R (R Z5440 u60 60) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R Z6304 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,Z3847,Z7630,Z309⟩,⟨(R u23 Z1161 23),Z5052,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2065,(R (R Z5650 u60 60) u124 124),Z2065,Z2065⟩,⟨Z2781,(R Z6482 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z489,(R (R Z4460 u60 60) u124 124),Z489,Z489⟩,⟨Z1361,(R Z5174 u78 78),Z1361,Z1361⟩,⟨(R u107 Z2233 107),Z5828,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2968 u60 60),(R Z6796 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3373,(R Z7041 u88 88),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4838,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1777,Z5348,Z1777,Z1777⟩,⟨(R u49 Z2492 49),Z6086,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z188,Z3635,Z7420,Z188⟩,⟨Z1042,Z4953,Z1042,Z1042⟩,⟨Z1975,Z5476,Z1975,Z1975⟩,⟨Z2670,Z6358,Z2670,Z2670⟩⟩,⟨⟨Z354,(R (R Z3962 u60 60) u124 124),(R Z7673 u88 88),Z354⟩,⟨Z1213,(R Z5077 u78 78),Z1213,Z1213⟩,⟨Z2088,Z5696,Z2088,Z2088⟩,⟨Z2827,(R Z6562 u92 92),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z525 43),Z4685,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1412 u95 95),(R (R (R Z5191 u60 60) u78 78) u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2269 107),Z5852,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2999,Z6869,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,(R Z7115 u88 88),(R u65 Z66 65)⟩,⟨Z931,Z4879,Z931,Z931⟩,⟨Z1837,Z5369,Z1837,Z1837⟩,⟨(R u113 Z2517 113),(R Z6132 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3713,(R Z7451 u92 92),(R u65 Z233 65)⟩,⟨(R u30 Z1100 30),Z4990,(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1995,(R (R Z5503 u60 60) u124 124),Z1995,Z1995⟩,⟨(R u113 Z2718 113),Z6406,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u80 Z381 80),(R Z4160 u78 78),(R Z7804 u95 95),(R u80 Z381 80)⟩,⟨Z1296,(R Z5101 u78 78),Z1296,Z1296⟩,⟨Z2155,Z5736,Z2155,Z2155⟩,⟨Z2853,Z6642,Z2853,Z2853⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4728 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5215,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2316 109),(R (R Z5870 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3139 109),Z6906,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3500,Z7200,(R u65 Z126 65)⟩,⟨(R Z988 u87 87),(R Z4905 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1878,Z5402,Z1878,Z1878⟩,⟨(R u113 Z2550 113),(R Z6194 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3794,(R (R Z7568 u88 88) u92 92),Z277⟩,⟨(R (R Z1142 u88 88) u94 94),Z5032,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2049,Z5623,Z2049,Z2049⟩,⟨Z2759,Z6442,Z2759,Z2759⟩⟩,⟨⟨Z455,(R (R Z4303 u60 60) u124 124),Z455,Z455⟩,⟨(R u30 Z1318 30),(R Z5137 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2205,Z5797,Z2205,Z2205⟩,⟨(R u128 Z2880 128),Z6718,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R u30 Z1540 30) u32 32),Z5262,(R (R u30 Z1540 30) u32 32),(R (R u30 Z1540 30) u32 32)⟩,⟨(R u45 Z2333 45),(R Z5998 u95 95),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3198 128),Z6956,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3322,Z6988,(R u65 Z21 65)⟩,⟨(R u96 (R u80 Z813 80) 96),Z4802,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1742,(R (R Z5307 u60 60) u124 124),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6052,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z174,Z3586,(R Z7254 u92 92),Z174⟩,⟨Z1008,Z4933,Z1008,Z1008⟩,⟨Z1943,Z5446,Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z6320 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z330,Z3866,(R Z7641 u88 88),Z330⟩,⟨(R u23 Z1165 23),Z5056,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2069,(R (R Z5660 u60 60) u124 124),Z2069,Z2069⟩,⟨Z2785,(R Z6494 u92 92),Z2785,Z2785⟩⟩,⟨⟨Z501,(R (R Z4544 u60 60) u124 124),Z501,Z501⟩,⟨Z1381,(R Z5179 u78 78),Z1381,Z1381⟩,⟨(R u107 Z2237 107),(R (R Z5835 u60 60) u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2979,Z6812,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,(R Z7083 u88 88),(R u1 Z38 1)⟩,⟨Z905,Z4848,Z905,Z905⟩,⟨Z1781,Z5352,Z1781,Z1781⟩,⟨(R u49 Z2505 49),Z6096,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z192,Z3642,(R Z7428 u88 88),Z192⟩,⟨Z1077,Z4961,Z1077,Z1077⟩,⟨Z1981,Z5484,Z1981,Z1981⟩,⟨Z2677,Z6374,Z2677,Z2677⟩⟩,⟨⟨Z360,(R (R Z4040 u60 60) u124 124),(R Z7679 u88 88),Z360⟩,⟨(R Z1227 u32 32),(R Z5082 u78 78),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2094,Z5701,Z2094,Z2094⟩,⟨(R Z2836 u87 87),(R Z6608 u95 95),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4698 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1427,Z5197,Z1427,Z1427⟩,⟨(R u107 Z2277 107),Z5856,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3037 107),Z6884,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,Z7156,(R u65 Z70 65)⟩,⟨Z936,Z4885,Z936,Z936⟩,⟨Z1853,Z5383,Z1853,Z1853⟩,⟨Z2522,Z6148,Z2522,Z2522⟩⟩,⟨⟨Z247,Z3733,Z7475,Z247⟩,⟨Z1107,Z5000,Z1107,Z1107⟩,⟨Z2020,Z5590,Z2020,Z2020⟩,⟨(R u113 Z2726 113),(R Z6418 u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u80 Z390 80),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z7812 u95 95),(R u80 Z390 80)⟩,⟨Z1304,(R Z5122 u78 78),Z1304,Z1304⟩,⟨Z2177,Z5741,Z2177,Z2177⟩,⟨(R Z2862 u64 64),Z6664,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4748 u60 60) u124 124),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1517 u94 94),Z5235,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2321 109),Z5958,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3147 109),Z6933,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z139,Z3536,(R Z7217 u92 92),Z139⟩,⟨Z992,(R Z4912 u78 78),Z992,Z992⟩,⟨Z1884,(R (R Z5409 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u113 Z2554 113),Z6206,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3811,(R Z7573 u88 88),Z289⟩,⟨(R (R Z1147 u88 88) u94 94),Z5038,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2053,Z5631,Z2053,Z2053⟩,⟨Z2768,(R (R Z6454 u88 88) u92 92),Z2768,Z2768⟩⟩,⟨⟨Z466,(R (R Z4357 u60 60) u124 124),Z466,Z466⟩,⟨(R u30 Z1324 30),(R Z5147 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u43 Z2214 43),Z5807,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2921 113),(R Z6736 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4771,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,Z5267,Z1584,Z1584⟩,⟨(R u45 Z2337 45),Z6008,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),(R Z6963 u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,(R Z7012 u95 95),(R u65 Z25 65)⟩,⟨(R u80 (R Z825 u78 78) 80),(R (R Z4810 u60 60) u124 124),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1756,Z5312,Z1756,Z1756⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6062 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3599,(R Z7399 u88 88),Z179⟩,⟨Z1019,Z4939,Z1019,Z1019⟩,⟨Z1959,Z5453,Z1959,Z1959⟩,⟨(R Z2650 u60 60),Z6334,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z344,Z3875,(R (R Z7648 u88 88) u92 92),Z344⟩,⟨(R u23 Z1171 23),(R Z5061 u78 78),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2079,(R (R Z5684 u60 60) u124 124),Z2079,Z2079⟩,⟨Z2795,(R (R Z6538 u92 92) u95 95),Z2795,Z2795⟩⟩,⟨⟨(R Z508 u78 78),Z4636,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1385,(R Z5183 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2241 107),Z5842,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2991,(R Z6823 u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3405,Z7100,(R u1 Z42 1)⟩,⟨Z920,Z4858,Z920,Z920⟩,⟨Z1807,Z5357,Z1807,Z1807⟩,⟨(R u113 Z2509 113),Z6112,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R Z7432 u88 88),(R u1 Z200 1)⟩,⟨(R Z1091 u87 87),Z4979,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1986,(R (R Z5491 u60 60) u124 124),Z1986,Z1986⟩,⟨Z2681,Z6386,Z2681,Z2681⟩⟩,⟨⟨Z369,(R (R Z4112 u60 60) u124 124),(R Z7685 u88 88),Z369⟩,⟨Z1279,(R Z5086 u78 78),Z1279,Z1279⟩,⟨Z2100,Z5707,Z2100,Z2100⟩,⟨Z2840,(R Z6618 u95 95),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4712 u60 60) u124 124),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,Z5203,Z1466,Z1466⟩,⟨(R u45 Z2307 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3045 107),(R Z6893 u95 95),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,Z7165,(R u1 Z89 1)⟩,⟨Z970,Z4894,Z970,Z970⟩,⟨Z1866,Z5390,Z1866,Z1866⟩,⟨(R u49 Z2526 49),Z6156,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3759,(R (R Z7502 u88 88) u92 92),Z262⟩,⟨(R u30 Z1112 30),Z5008,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2035,Z5603,Z2035,Z2035⟩,⟨Z2742,Z6426,Z2742,Z2742⟩⟩,⟨⟨(R Z402 u88 88),Z4232,Z7837,(R Z402 u88 88)⟩,⟨(R u30 Z1308 30),(R Z5126 u78 78),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2195,Z5746,Z2195,Z2195⟩,⟨Z2867,Z6680,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z609 80),(R Z4752 u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u30 Z1526 30),(R (R Z5244 u60 60) u124 124),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2325 109),Z5974,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3158,Z6940,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z150,Z3550,(R (R Z7228 u88 88) u92 92),Z150⟩,⟨Z996,(R Z4916 u78 78),Z996,Z996⟩,⟨Z1888,(R (R Z5415 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2558 113),Z6220,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3817,(R Z7578 u92 92),Z296⟩,⟨(R u23 Z1152 23),Z5043,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2057,Z5639,Z2057,Z2057⟩,⟨Z2773,(R Z6466 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z473,Z4364,Z473,Z473⟩,⟨Z1342,(R Z5163 u78 78),Z1342,Z1342⟩,⟨(R u43 Z2224 43),(R (R Z5814 u60 60) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),Z6758,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u30 Z679 30),Z4782,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨Z1588,Z5290,Z1588,Z1588⟩,⟨(R u109 Z2357 109),Z6016,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3263 u95 95),Z6968,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3352,Z7024,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4834,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1771,Z5325,Z1771,Z1771⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6074,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z183,Z3613,(R Z7413 u92 92),Z183⟩,⟨(R (R Z1037 u88 88) u92 92),Z4947,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1967,(R (R Z5461 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2661,Z6350,Z2661,Z2661⟩⟩,⟨⟨(R Z350 u87 87),Z3883,(R (R Z7664 u88 88) u95 95),(R Z350 u87 87)⟩,⟨(R u23 Z1205 23),(R Z5071 u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2084,(R (R Z5690 u60 60) u124 124),Z2084,Z2084⟩,⟨(R u23 Z2805 23),(R Z6552 u92 92),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4664 u60 60) u124 124),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (R Z5187 u60 60) u78 78) u124 124),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u43 Z2246 43),(R (R Z5847 u60 60) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z2995 u124 124),(R Z6842 u92 92),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,(R (R Z7110 u88 88) u95 95),(R u65 Z62 65)⟩,⟨Z924,(R (R Z4873 u60 60) u124 124),Z924,Z924⟩,⟨(R u107 Z1827 107),Z5362,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),Z6120,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R (R Z7445 u92 92) u95 95),(R u65 Z226 65)⟩,⟨Z1096,Z4986,Z1096,Z1096⟩,⟨Z1991,Z5497,Z1991,Z1991⟩,⟨(R u113 Z2708 113),Z6394,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4140 u78 78),(R Z7695 u92 92),(R Z377 u16 16)⟩,⟨Z1286,(R Z5094 u78 78),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5727,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,Z6630,Z2846,Z2846⟩⟩,⟨⟨Z559,(R (R Z4724 u60 60) u124 124),Z559,Z559⟩,⟨(R u30 Z1471 30),Z5209,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2312 45),Z5864,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3115 45),Z6898,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3491,(R Z7190 u88 88),(R u65 Z116 65)⟩,⟨(R Z983 u87 87),(R (R Z4901 u60 60) u124 124),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1873,Z5398,Z1873,Z1873⟩,⟨(R u49 Z2530 49),Z6182,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3763,(R Z7526 u92 92),Z270⟩,⟨Z1127,Z5022,Z1127,Z1127⟩,⟨Z2044,Z5607,Z2044,Z2044⟩,⟨Z2751,Z6434,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4244 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1312 30),(R Z5132 u78 78),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2201,(R (R Z5751 u60 60) u124 124),Z2201,Z2201⟩,⟨Z2872,Z6694,Z2872,Z2872⟩⟩,⟨⟨(R u45 Z625 45),(R Z4759 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1536 30),Z5252,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨Z2329,(R Z5982 u88 88),Z2329,Z2329⟩,⟨(R u128 Z3185 128),Z6946,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨Z159,Z3572,(R Z7234 u88 88),Z159⟩,⟨Z1000,(R Z4920 u78 78),Z1000,Z1000⟩,⟨(R u45 Z1904 45),Z5435,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2579 49),Z6296,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3830,(R Z7608 u95 95),Z300⟩,⟨(R u23 Z1156 23),(R (R Z5048 u60 60) u124 124),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2061,(R (R Z5644 u60 60) u124 124),Z2061,Z2061⟩,⟨Z2777,(R Z6474 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z480,Z4456,Z480,Z480⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (R Z5169 u60 60) u78 78) u124 124),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z5820 u60 60) u124 124),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2956,Z6787,Z2956,Z2956⟩⟩,⟨⟨(R Z746 u16 16),Z4791,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u23 Z1592 23),Z5298,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R Z2381 u78 78),Z6032,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 Z3304 128),(R (R Z6974 u88 88) u95 95),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37993 ok37993)
