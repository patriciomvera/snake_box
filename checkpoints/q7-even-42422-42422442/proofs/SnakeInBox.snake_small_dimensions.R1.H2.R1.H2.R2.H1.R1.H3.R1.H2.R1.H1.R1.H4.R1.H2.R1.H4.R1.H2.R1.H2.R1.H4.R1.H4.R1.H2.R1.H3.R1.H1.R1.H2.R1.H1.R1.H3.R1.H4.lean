import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s19602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009266760155220) (lf 57349) (lf 57349)) (node (lf 1126004372998078634) (lf 7379562420672666271798) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 12986944728738600517712) (lf 141304224751809)) (node (node (lf 927828394321764490) (lf 1116994971833925690) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 125908377247941) (lf 950363986791481392) (lf 125908377247941) (lf 125908377247941)) (lf 108807751456828358694338600) (lf 3539279)) (node (node (lf 30239724216359) (lf 7822284261949826400280) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644899552838074382) (lf 1153052358302613552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129856913489) (lf 136352529252472)) (node (node (lf 7583834161) (lf 1144046255204073518) (lf 7583834161) (lf 7583834161)) (lf 581655) (lf 13872496543863466033208) (lf 13087801408))) (node (node (node (lf 1597587) (lf 10201727000) (lf 1597587) (lf 1597587)) (node (lf 69823350956063) (lf 7600959383852160712768) (lf 69823350956063) (lf 69823350956063)) (lf 1925351) (lf 3178761)) (node (node (lf 10671546515) (lf 927853683088670796) (lf 10671546515) (lf 10671546515)) (node (lf 57729796874311) (lf 140748494503948) (lf 57729796874311) (lf 57729796874311)) (lf 15906726091) (lf 3162467)) (node (node (lf 57728185999397) (lf 9371900836136794882072) (lf 57728185999397) (lf 57728185999397)) (node (lf 62127843434569) (lf 1153052359644790852) (lf 62127843434569) (lf 62127843434569)) (lf 141303419347121) (lf 1144021517937393688)) (node (node (lf 133603213631667) (lf 116560715481146) (lf 133603213631667) (lf 133603213631667)) (lf 5973385289) (lf 8523833403) (lf 16644595832))) (node (node (node (lf 4764803079) (lf 11275468840) (lf 4764803079) (lf 4764803079)) (node (lf 9371810785588751548574) (lf 9372026958916594040896) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7852564517) (lf 3195173)) (node (node (lf 10551960982613777399830) (lf 86871619387416) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262142083443769480) (lf 7010591488410552565774) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104396091621) (lf 3408249)) (node (node (lf 8560081976655523119240) (lf 136350046027806) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 132505178579145) (lf 66528306045013) (lf 1135014319085289502)) (node (node (lf 9076653868811560468630) (lf 123158724870216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14564270233) (lf 14020088513050675347548) (lf 918841538850160698))) (node (node (node (lf 110512261177481) (lf 13825605710) (lf 110512261177481) (lf 110512261177481)) (node (lf 12953526449) (lf 950352989393338382) (lf 12953526449) (lf 12953526449)) (lf 16040927463) (lf 3375425)) (node (node (lf 12953264273) (lf 123155503644696) (lf 12953264273) (lf 12953264273)) (node (lf 100344827939109294114947140) (lf 1153055656032239652) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 69826438094895) (lf 3506559)) (node (node (lf 34637904994343) (lf 13422362670) (lf 34637904994343) (lf 34637904994343)) (lf 1728659) (lf 8523817079) (lf 112163272884270)) (node (node (lf 106115288604825) (lf 136353669906516) (lf 106115288604825) (lf 106115288604825)) (lf 6510321749) (lf 9445881521099734106334) (lf 927851487487967304)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080987068958376032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2072769) (lf 9371810780636921724982) (lf 2072769) (lf 2072769)) (lf 15101272273) (lf 141303419248833)) (node (node (lf 14027202705) (lf 927847086018904128) (lf 14027202705) (lf 14027202705)) (node (lf 8412634141899923931268) (lf 140752455073840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789388489) (lf 3424599)) (node (node (lf 88859811120682653817520134) (lf 7822320290746845429784) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405532717199) (lf 1153035866164822072) (lf 131405532717199) (lf 131405532717199)) (lf 13577312605488510992464) (lf 107212584632344)) (node (node (lf 132504104607889) (lf 112162400469046) (lf 132504104607889) (lf 132504104607889)) (lf 1827033) (lf 141303956283577) (lf 13691805772))) (node (node (node (lf 1409359877) (lf 1080947483117223960) (lf 1409359877) (lf 1409359877)) (node (lf 34638576082975) (lf 9371846814931498893376) (lf 34638576082975) (lf 34638576082975)) (lf 1990891) (lf 3293461)) (node (node (lf 12282159239) (lf 1144026465202847820) (lf 12282159239) (lf 12282159239)) (node (lf 57729259970569) (lf 1062946276330831884) (lf 57729259970569) (lf 57729259970569)) (lf 16040943787) (lf 3178857)) (node (node (lf 97318121824421) (lf 10603577374) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192781) (lf 1153055658985029712) (lf 62128917192781) (lf 62128917192781)) (lf 9445818464107209818288) (lf 13087522846)) (node (node (lf 8929061901273685835922) (lf 138550948364346) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 8120967257) (lf 16980598971) (lf 16913031292))) (node (node (node (lf 13355835527) (lf 1179694) (lf 13355835527) (lf 13355835527)) (node (lf 1441187619047669808) (lf 9150539933640156676168) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241477) (lf 3211559)) (node (node (lf 12819095695) (lf 837753097467314200) (lf 12819095695) (lf 12819095695)) (node (lf 7181262859) (lf 8781505941087655018510) (lf 7181262859) (lf 7181262859)) (lf 1135039063399416036) (lf 3539321)) (node (node (lf 128654337392778) (lf 11274666024) (lf 128654337392778) (lf 128654337392778)) (lf 132506252353737) (lf 139104664576213) (lf 878304193193394216)) (node (node (lf 66524816023607) (lf 116561923440716) (lf 66524816023607) (lf 66524816023607)) (lf 761931) (lf 141304224719085) (lf 900827140743299136))) (node (node (node (lf 7379454317793297612932) (lf 16644178040) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 581699) (lf 950356289807319082) (lf 581699) (lf 581699)) (lf 16040911047) (lf 3506497)) (node (node (lf 417827) (lf 139648178307096) (lf 417827) (lf 417827)) (node (lf 130306155323589) (lf 1153051258119880742) (lf 130306155323589) (lf 130306155323589)) (lf 132507192058063) (lf 107212988088350)) (node (node (lf 61027123585067) (lf 15033172014) (lf 61027123585067) (lf 61027123585067)) (lf 102762974726248130400632852) (lf 8523800679) (lf 136352529055790)) (node (node (lf 864792845495894168) (lf 136354475212896) (lf 864792845495894168) (lf 864792845495894168)) (lf 8389369941) (lf 9408965512754617893054) (lf 1117002671837872200)))) (node (node (node (node (lf 1335429) (lf 1117024662070427760) (lf 1335429) (lf 1335429)) (node (lf 35738356244527) (lf 7600923351756606799930) (lf 35738356244527) (lf 35738356244527)) (lf 843877) (lf 9482770504547611443392)) (node (node (lf 46730922074117) (lf 1135012668878323776) (lf 46730922074117) (lf 46730922074117)) (node (lf 98531217785703672605851654) (lf 140753462091886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132506789159081) (lf 3318163)) (node (node (lf 1035927981061849222) (lf 9298077831044803428376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125297806) (lf 8781587032269226901566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13577312604388730732592) (lf 900827138058944536)) (node (node (lf 1080969475564830864) (lf 131953610063926) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 1728711) (lf 9445854497302812229816) (lf 14228676692))) (node (node (node (lf 2483200005) (lf 837756401773658142) (lf 2483200005) (lf 2483200005)) (node (lf 69823216607263) (lf 9150512907644345892928) (lf 69823216607263) (lf 69823216607263)) (lf 1990819) (lf 3490073)) (node (node (lf 10330573028832560988180) (lf 1135020365459718222) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 99135754527527676485877768) (lf 140753461166092) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 68727060930667) (lf 3359083)) (node (node (lf 97318121824393) (lf 102265185058846) (lf 97318121824393) (lf 97318121824393)) (node (lf 132505178595533) (lf 1153052362329145452) (lf 132505178595533) (lf 132505178595533)) (lf 16846332147) (lf 878307491057238046)) (node (node (lf 93696104730989123407855638) (lf 113262583201856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8120901657) (lf 16846315707) (lf 918841538581725238))) (node (node (node (lf 40134926082057) (lf 131951059927086) (lf 40134926082057) (lf 40134926082057)) (node (lf 1441187619047669808) (lf 9372081009808703979598) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15906676901) (lf 3277107)) (node (node (lf 1581215) (lf 1143997876691910680) (lf 1581215) (lf 1581215)) (node (lf 15772278987) (lf 140753326931988) (lf 15772278987) (lf 15772278987)) (lf 1957999) (lf 3391869)) (node (node (lf 7315267627) (lf 123156577386536) (lf 7315267627) (lf 7315267627)) (lf 8855446076609906966728) (lf 139104664461525) (lf 376867)) (node (node (lf 66524816023577) (lf 138552156323916) (lf 66524816023577) (lf 66524816023577)) (lf 1007691) (lf 1153060609606975724) (lf 954870336271843392))) (node (node (node (lf 13624500363) (lf 927841588460765238) (lf 13624500363) (lf 13624500363)) (node (lf 1613893) (lf 950367284923760682) (lf 1613893) (lf 1613893)) (lf 1908841) (lf 3195205)) (node (node (lf 1466531) (lf 9371765728147973521432) (lf 1466531) (lf 1466531)) (node (lf 129756131049668) (lf 1153051258388316202) (lf 129756131049668) (lf 129756131049668)) (lf 9372026984762366017742) (lf 1597584)) (node (node (lf 3288719401) (lf 17046683694) (lf 3288719401) (lf 3288719401)) (lf 134154915848402) (lf 16712130743) (lf 12214255651)) (node (node (lf 11584834533905444192282) (lf 138554572243056) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1040479) (lf 141304359002305) (lf 954875282128011340)))) (node (node (node (node (lf 1335431) (lf 1144050657881211000) (lf 1335431) (lf 1335431)) (node (lf 35738356211743) (lf 9371846811632964010042) (lf 35738356211743) (lf 35738356211743)) (lf 1925349) (lf 3285391)) (node (node (lf 3691192343) (lf 954873081829687368) (lf 3691192343) (lf 3691192343)) (node (lf 15503843527) (lf 855761998686830604) (lf 15503843527) (lf 15503843527)) (lf 7449976939) (lf 3473761)) (node (node (lf 57727649128487) (lf 9371873814539030609944) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523156041) (lf 1153055657777070142) (lf 44535523156041) (lf 44535523156041)) (lf 132507192074449) (lf 1080953530968047640)) (node (node (lf 11289920815357227327522) (lf 105565599039546) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 2023575) (lf 2056315) (lf 15033983072))) (node (node (node (lf 13221568645) (lf 1080950781652107294) (lf 13221568645) (lf 13221568645)) (node (lf 140200551866551) (lf 9150539929242110165056) (lf 140200551866551) (lf 140200551866551)) (lf 7047258149) (lf 3473695)) (node (node (lf 2080595979) (lf 1144030863249358932) (lf 2080595979) (lf 2080595979)) (node (lf 8560262142083443769540) (lf 7010528438015769264142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7584194637) (lf 3482023)) (node (node (lf 128104984289445) (lf 113260301500446) (lf 128104984289445) (lf 128104984289445)) (lf 114912858284177) (lf 68727597867123) (lf 1008913529518686238)) (node (node (lf 9076653869361651925158) (lf 136352327729216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564368537) (lf 14020088513050675347548) (lf 1135014320695902262))) (node (node (node (lf 84122371432583) (lf 12483428410) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953575609) (lf 950352988990685192) (lf 12953575609) (lf 12953575609)) (lf 7449944167) (lf 3277113)) (node (node (lf 1843353) (lf 109961363914776) (lf 1843353) (lf 1843353)) (node (lf 59928820162629) (lf 8707655926492527198244) (lf 59928820162629) (lf 59928820162629)) (lf 69826572574767) (lf 3383707)) (node (node (lf 3288637453) (lf 7822320299542938452008) (lf 3288637453) (lf 3288637453)) (lf 696403) (lf 1135041812513980628) (lf 107214866432046)) (node (node (lf 136902151184567) (lf 136353267253326) (lf 136902151184567) (lf 136902151184567)) (lf 1728715) (lf 14093884496544365527102) (lf 1116998271643877440))) (node (node (node (lf 113810124972175) (lf 1144014370574942262) (lf 113810124972175) (lf 113810124972175)) (node (lf 97926681115943859833552900) (lf 1071972721200316458) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 66528037642281) (lf 3539273)) (node (node (lf 1026913085091496068) (lf 9297996766251510611992) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100949364644900102929465414) (lf 1153029268558086192) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144046262788341966) (lf 109964250185800)) (node (node (lf 62125695688745) (lf 1144016568389681198) (lf 62125695688745) (lf 62125695688745)) (lf 729111) (lf 2039929) (lf 12483584058)) (node (node (lf 12819325099) (lf 139654889193596) (lf 12819325099) (lf 12819325099)) (lf 2089183) (lf 141304358904033) (lf 1144026468625399884))))) (node (node (node (node (node (lf 90119) (lf 1117009268907638868) (lf 90119) (lf 90119)) (node (lf 1581243) (lf 7600923349557583544374) (lf 1581243) (lf 1581243)) (lf 1585320401457348696) (lf 141304224686305)) (node (node (lf 927828394321764486) (lf 1135009370343440442) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 117111747289221) (lf 950373882396278832) (lf 117111747289221) (lf 117111747289221)) (lf 136905372803303) (lf 3391829)) (node (node (lf 88858040197222780681601030) (lf 8855301930079440338968) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131405666967755) (lf 1153055656837546032) (lf 131405666967755) (lf 131405666967755)) (lf 62129856913457) (lf 138551552508028)) (node (node (lf 62126769446953) (lf 102266795671606) (lf 62126769446953) (lf 62126769446953)) (lf 974871) (lf 13872496543862660726840) (lf 13423108168))) (node (node (node (lf 7158066364012550996100) (lf 864774701003046936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638576148527) (lf 7822320312737077985344) (lf 34638576148527) (lf 34638576148527)) (lf 1990887) (lf 3211529)) (node (node (lf 12282159251) (lf 954875280852942924) (lf 12282159251) (lf 12282159251)) (node (lf 44535120453641) (lf 792726996127137804) (lf 44535120453641) (lf 44535120453641)) (lf 15906726059) (lf 3195235)) (node (node (lf 31339370061833) (lf 9298239960631389061144) (lf 31339370061833) (lf 31339370061833)) (node (lf 62128917192783) (lf 8781695128555888640080) (lf 62128917192783) (lf 62128917192783)) (lf 141303419314353) (lf 878294296917508126)) (node (node (lf 837769598262853778) (lf 123157785346106) (lf 837769598262853778) (lf 837769598262853778)) (lf 8120901717) (lf 17114833147) (lf 16912449571))) (node (node (node (lf 2617368583) (lf 864783497096069160) (lf 2617368583) (lf 2617368583)) (node (lf 1144019871287689374) (lf 9372081002112122585152) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 6778560549) (lf 3309861)) (node (node (lf 10551960982613777399822) (lf 92369177608216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8560262142083443753096) (lf 1153022669206519822) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057823949) (lf 3424633)) (node (node (lf 8560118009301034123400) (lf 138549069316126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 114912724066449) (lf 13724936101522781798484) (lf 1144021518340046878)) (node (node (lf 1515577) (lf 138551887888456) (lf 1515577) (lf 1515577)) (lf 16711884953) (lf 1711436585663037532) (lf 1008913531397734458))) (node (node (node (lf 110512261243017) (lf 14228258900) (lf 110512261243017) (lf 110512261243017)) (node (lf 17248559289) (lf 116009885581332) (lf 17248559289) (lf 17248559289)) (lf 16577798375) (lf 3408193)) (node (node (lf 1008911880251703440) (lf 131951596797976) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 100344237589254090412032012) (lf 7231979452087373643814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203907735787) (lf 3539327)) (node (node (lf 26941189316623) (lf 13690830894) (lf 26941189316623) (lf 26941189316623)) (lf 1744981) (lf 8121147495) (lf 116561319460910)) (node (node (lf 136902151184553) (lf 138552693194836) (lf 136902151184553) (lf 136902151184553)) (lf 6510321741) (lf 9445881521099733975230) (lf 954873085252239432)))) (node (node (node (node (lf 1106053) (lf 1117015865977405536) (lf 1106053) (lf 1106053)) (node (lf 16913006778) (lf 9298059833138968330294) (lf 16913006778) (lf 16913006778)) (lf 17248821465) (lf 9482770506747171700928)) (node (node (lf 936845489248256136) (lf 954868683783176256) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8412670170696942895236) (lf 936849883133509688) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835899561) (lf 3490135)) (node (node (lf 819747502366670982) (lf 8855337958876459368472) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 131405532684431) (lf 1153051259327840312) (lf 131405532684431) (lf 131405532684431)) (lf 13577312605488510992432) (lf 10939990040)) (node (node (lf 105564995911824) (lf 113261912113206) (lf 105564995911824) (lf 105564995911824)) (lf 1777863) (lf 141303956185273) (lf 13825761358))) (node (node (node (lf 2483101701) (lf 1134990678645768216) (lf 2483101701) (lf 2483101701)) (node (lf 69823216705567) (lf 9298077853035035983936) (lf 69823216705567) (lf 69823216705567)) (lf 1925315) (lf 3375385)) (node (node (lf 6715326495144419672198) (lf 954876380364570702) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57729796874249) (lf 140749299908620) (lf 57729796874249) (lf 57729796874249)) (lf 16846250155) (lf 3211625)) (node (node (lf 101716168335525) (lf 819741997224280094) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192777) (lf 1153051262549065832) (lf 62128917192777) (lf 62128917192777)) (lf 9445818464106941382832) (lf 819744752982736926)) (node (node (lf 1499191) (lf 139650460008506) (lf 1499191) (lf 1499191)) (lf 6510288921) (lf 17114816755) (lf 17046986878))) (node (node (node (lf 11208417415) (lf 100065222246446) (lf 11208417415) (lf 11208417415)) (node (lf 1441187619047669808) (lf 9372026963314640552008) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638241445) (lf 3457327)) (node (node (lf 999903581552427150) (lf 864774695634190360) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893214411) (lf 1153025967741452302) (lf 13893214411) (lf 13893214411)) (lf 1080994218402152652) (lf 3187075)) (node (node (lf 1053944578863022218) (lf 105564391079976) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 123709085524113) (lf 139104933028069) (lf 1008898686447255592)) (node (node (lf 66524279136281) (lf 123158993305676) (lf 66524279136281) (lf 66524279136281)) (lf 1007709) (lf 17249050869) (lf 918841539252813888))) (node (node (node (lf 1006739467) (lf 16912613500) (lf 1006739467) (lf 1006739467)) (node (lf 1614019) (lf 950357389318963242) (lf 1614019) (lf 1614019)) (lf 16040911015) (lf 3522881)) (node (node (lf 1351843) (lf 7379517368183718068248) (lf 1351843) (lf 1351843)) (node (lf 1062963875027697860) (lf 8707655929791062081578) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 140203907735759) (lf 13087408174)) (node (node (lf 61027123585039) (lf 16107044910) (lf 61027123585039) (lf 61027123585039)) (lf 134704738771141) (lf 8523800631) (lf 138549404860462)) (node (node (lf 1116998273120780440) (lf 138553498501216) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 8389369933) (lf 141304359002361) (lf 1135017070347386952)))) (node (node (node (node (lf 1597573) (lf 1135039060579942512) (lf 1597573) (lf 1597573)) (node (lf 35738356244511) (lf 7822284280641524072506) (lf 35738356244511) (lf 35738356244511)) (lf 942183) (lf 9482761497348356702400)) (node (node (lf 1243039678052057092) (lf 1144019868133081152) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 13893181639) (lf 7231979435594699227144) (lf 13893181639) (lf 13893181639)) (lf 136904835670185) (lf 3375457)) (node (node (lf 1384489) (lf 7822347312344609701912) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 9002947961154144174142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507192107241) (lf 918841536568459288)) (node (node (lf 1080969475564830864) (lf 136351656640566) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 2023635) (lf 9187586568371679461560) (lf 15033172003))) (node (node (node (lf 4630683653) (lf 864777999537930270) (lf 4630683653) (lf 4630683653)) (node (lf 140200686117051) (lf 9298086860234290741312) (lf 140200686117051) (lf 140200686117051)) (lf 8929278100447367282850) (lf 3522841)) (node (node (lf 10330573028832560988168) (lf 1144027564714475598) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135754527527676485861384) (lf 140753863868428) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 68726792478797) (lf 3285391)) (node (node (lf 128104984289447) (lf 105563719991326) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912858316945) (lf 1153055660864077932) (lf 114912858316945) (lf 114912858316945)) (lf 16443662515) (lf 900827138461597726)) (node (node (lf 93696104730989123407757334) (lf 116561118134336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15101272277) (lf 16846250171) (lf 954870335600754742))) (node (node (node (lf 9740061028098481635332) (lf 138548129792046) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 175926222979120) (lf 9372026969911710318676) (lf 175926222979120) (lf 175926222979120)) (lf 16443547845) (lf 3359031)) (node (node (lf 1843359) (lf 100065759117336) (lf 1843359) (lf 1843359)) (node (lf 13893197963) (lf 6494019616045590200356) (lf 13893197963) (lf 13893197963)) (lf 62129856929871) (lf 3416479)) (node (node (lf 2885984269) (lf 136350717116456) (lf 2885984269) (lf 2885984269)) (lf 8855378520966094717072) (lf 9298276040563618513108) (lf 1335342)) (node (node (lf 66524279021593) (lf 139651667968076) (lf 66524279021593) (lf 66524279021593)) (lf 614427) (lf 2089087) (lf 1008913531800387648))) (node (node (node (lf 111062084075659) (lf 954863186225037366) (lf 111062084075659) (lf 111062084075659)) (node (lf 46734412161093) (lf 950373881993625642) (lf 46734412161093) (lf 46734412161093)) (lf 66528037642343) (lf 3293509)) (node (node (lf 10773348921001831055364) (lf 7379535382582227583000) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 129756332400836) (lf 8707691961886615994416) (lf 129756332400836) (lf 129756332400836)) (lf 1144046262788374758) (lf 107214598701110)) (node (node (lf 4362477615) (lf 918834384642424878) (lf 4362477615) (lf 4362477615)) (lf 134154714497220) (lf 17114783987) (lf 12215148598)) (node (node (lf 11585104751532957909034) (lf 139654083887216) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 778271) (lf 141304358969585) (lf 954875284275494988)))) (node (node (node (node (lf 1597575) (lf 1144052854756982908) (lf 1597575) (lf 1597575)) (node (lf 69823350956087) (lf 9371873833230728282170) (lf 69823350956087) (lf 69823350956087)) (lf 1990885) (lf 3293443)) (node (node (lf 3691241495) (lf 1080973871396290632) (lf 3691241495) (lf 3691241495)) (node (lf 8486430125394151096454) (lf 765702099425329164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 109412288176133265261412394) (lf 3490145)) (node (node (lf 31338833174537) (lf 8265096191712208519192) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412365) (lf 8560226106682844512324) (lf 53331750412365) (lf 53331750412365)) (lf 141303419363537) (lf 1080971123154092056)) (node (node (lf 11289920813158002606098) (lf 109963645616186) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 9076798002143725928598) (lf 8523849851) (lf 16107462768))) (node (node (node (lf 13221798021) (lf 1116979578671136798) (lf 13221798021) (lf 13221798021)) (node (lf 140200551866527) (lf 9298113881832055013440) (lf 140200551866527) (lf 140200551866527)) (lf 7852630117) (lf 3490079)) (node (node (lf 3959676955) (lf 1135039057157390448) (lf 3959676955) (lf 3959676955)) (node (lf 7969930299079227113608) (lf 7674611224670521081870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8389501005) (lf 3506545)) (node (node (lf 128105521160357) (lf 116558836432926) (lf 128105521160357) (lf 128105521160357)) (lf 132506252353743) (lf 66528306159701) (lf 1080971123556745246)) (node (node (lf 9076653869361651925142) (lf 138551351017536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15101272265) (lf 1711436586065756268) (lf 1144021519950659638))) (node (node (node (lf 84122371432581) (lf 12886081600) (lf 84122371432581) (lf 84122371432581)) (node (lf 1581241) (lf 116009885581324) (lf 1581241) (lf 1581241)) (lf 7047274567) (lf 3359035)) (node (node (lf 1581201) (lf 112160387203096) (lf 1581201) (lf 1581201)) (node (lf 44535388872717) (lf 1153018272636338212) (lf 44535388872717) (lf 44535388872717)) (lf 62129856700463) (lf 3408255)) (node (node (lf 7315267621) (lf 12214255662) (lf 7315267621) (lf 7315267621)) (lf 1745107) (lf 1135043461982748884) (lf 105564055535662)) (node (node (lf 101717107875993) (lf 138552290541646) (lf 101717107875993) (lf 101717107875993)) (lf 2056403) (lf 14093884494345342271550) (lf 1135012670153392192))) (node (node (node (lf 113810124955787) (lf 864793392700719162) (lf 113810124955787) (lf 113810124955787)) (node (lf 117111747322053) (lf 1098994318964588586) (lf 117111747322053) (lf 117111747322053)) (lf 66527500509225) (lf 3391821)) (node (node (lf 1026913085091496068) (lf 9371783742546483036184) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100948774286038799349235726) (lf 1153035865627951152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144045712696983758) (lf 112163273441356)) (node (node (lf 62126769446959) (lf 954868679756480558) (lf 62126769446959) (lf 62126769446959)) (lf 974931) (lf 66528306077753) (lf 13087752250)) (node (node (lf 12550824107) (lf 7084387493895012302902) (lf 12550824107) (lf 12550824107)) (lf 1826975) (lf 141304358904001) (lf 1008919579315667022))))) (node (node (node (node (node (lf 155655) (lf 1135023667417153620) (lf 155655) (lf 155655)) (node (lf 16980123835) (lf 7822284278442500816950) (lf 16980123835) (lf 16980123835)) (lf 1585320401457348688) (lf 141303956250849)) (node (node (lf 927828394254614662) (lf 1144016569598197818) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 125907840311429) (lf 1062965522348212272) (lf 125907840311429) (lf 125907840311429)) (lf 136904835915945) (lf 3490133)) (node (node (lf 88859811120685952419553314) (lf 9298023787849274884120) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405666967695) (lf 1153051258925187122) (lf 131405666967695) (lf 131405666967695)) (lf 62129722695761) (lf 139651064135806)) (node (node (lf 106114751733905) (lf 105565330604086) (lf 106114751733905) (lf 106114751733905)) (lf 103367511432038938879508502) (lf 13872496542763149099064) (lf 13423370312))) (node (node (node (lf 1089541) (lf 927825095786348568) (lf 1089541) (lf 1089541)) (node (lf 34638576148511) (lf 8855337980866691924032) (lf 34638576148511) (lf 34638576148511)) (lf 1892547) (lf 3293449)) (node (node (lf 10671546503) (lf 1080976070419546188) (lf 10671546503) (lf 10671546503)) (node (lf 57729259986953) (lf 1062942977795899404) (lf 57729259986953) (lf 57729259986953)) (lf 16846282987) (lf 3260771)) (node (node (lf 57727649128457) (lf 9372080980121890029592) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750395977) (lf 1153051260938453072) (lf 53331750395977) (lf 53331750395977)) (lf 9445818464107210014896) (lf 107212987285534)) (node (node (lf 1089971177395601554) (lf 131953878499386) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 5973385241) (lf 16980599027) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 954855489643642920) (lf 11208302727) (lf 11208302727)) (node (lf 1144019871287656606) (lf 7822338331533634011208) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15906709733) (lf 3326245)) (node (node (lf 10551960982613777367054) (lf 7822176175558769311768) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663051) (lf 7674701296663068655630) (lf 1663051) (lf 1663051)) (lf 139104396091597) (lf 3449251)) (node (node (lf 3959808043) (lf 139648580960286) (lf 3959808043) (lf 3959808043)) (lf 132506252353741) (lf 139104933028083) (lf 107213658374184)) (node (node (lf 35737953558569) (lf 139651399532616) (lf 35737953558569) (lf 35737953558569)) (lf 9150593986187708924056) (lf 139105067245805) (lf 1080971125435793466))) (node (node (node (lf 6198790635083801870468) (lf 15033565280) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1597507) (lf 950352990869733412) (lf 1597507) (lf 1597507)) (lf 15638257863) (lf 3440961)) (node (node (lf 303139) (lf 136349643374616) (lf 303139) (lf 303139)) (node (lf 114912724082885) (lf 1153025969352065062) (lf 114912724082885) (lf 114912724082885)) (lf 132507192090831) (lf 13086605347)) (node (node (lf 25841409253391) (lf 13825065006) (lf 25841409253391) (lf 25841409253391)) (lf 64327135043605) (lf 8121147447) (lf 123158389325870)) (node (node (lf 136902151184537) (lf 139652204838996) (lf 136902151184537) (lf 136902151184537)) (lf 8389402717) (lf 9445881521099197104318) (lf 1008916280780783688)))) (node (node (node (node (lf 1138821) (lf 1135030264486920288) (lf 1138821) (lf 1138821)) (node (lf 1564735) (lf 9298086854736732602422) (lf 1564735) (lf 1564735)) (lf 17248821457) (lf 9482770506747171569856)) (node (node (lf 3422724115) (lf 1080969473349779520) (lf 3422724115) (lf 3422724115)) (node (lf 1630279) (lf 140751649882174) (lf 1630279) (lf 1630279)) (lf 136905372803273) (lf 3359067)) (node (node (lf 1035927981128999074) (lf 9298059816646293913624) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8781650092566125297862) (lf 1153055657374416952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13577312605488510795824) (lf 13087473688)) (node (node (lf 131954281685160) (lf 116560447045686) (lf 131954281685160) (lf 131954281685160)) (lf 2023641) (lf 9445854497302812360920) (lf 13826023502))) (node (node (node (lf 2483134469) (lf 86871082647582) (lf 2483134469) (lf 2483134469)) (node (lf 34638307647519) (lf 7822347334334842257472) (lf 34638307647519) (lf 34638307647519)) (lf 1925283) (lf 3408153)) (node (node (lf 1253401) (lf 1008919575893114958) (lf 1253401) (lf 1253401)) (node (lf 99135754527527676485877828) (lf 140751447654412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15772246187) (lf 3309929)) (node (node (lf 128104447402149) (lf 837756396002197534) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912858317001) (lf 1153052362060709992) (lf 114912858317001) (lf 114912858317001)) (lf 9445818463007429755056) (lf 878301993499017246)) (node (node (lf 31339772796967) (lf 109964048269376) (lf 31339772796967) (lf 31339772796967)) (lf 8120901705) (lf 17114816747) (lf 17047249022))) (node (node (node (lf 13356032135) (lf 105562780467246) (lf 13356032135) (lf 13356032135)) (node (lf 175926223028280) (lf 9372081006510169096264) (lf 175926223028280) (lf 175926223028280)) (lf 16443613413) (lf 3162419)) (node (node (lf 1302681) (lf 954846689523777560) (lf 1302681) (lf 1302681)) (node (lf 15772262603) (lf 140749299908628) (lf 15772262603) (lf 15772262603)) (lf 1135039063399416012) (lf 3219847)) (node (node (lf 3288686629) (lf 112161460944936) (lf 3288686629) (lf 3288686629)) (lf 132505178546321) (lf 139104933028053) (lf 1008913530189774888)) (node (node (lf 35737953443865) (lf 131955086458956) (lf 35737953443865) (lf 35737953443865)) (lf 761883) (lf 17249050861) (lf 927847087293972544))) (node (node (node (lf 11476787339) (lf 17046831230) (lf 11476787339) (lf 11476787339)) (node (lf 1630403) (lf 950360687853895722) (lf 1630403) (lf 1630403)) (lf 16577781927) (lf 3547567)) (node (node (lf 1368227) (lf 7527091320773662916632) (lf 1368227) (lf 1368227)) (node (lf 114362968260804) (lf 1153018273038991402) (lf 114362968260804) (lf 114362968260804)) (lf 140203773485263) (lf 1179683)) (node (node (lf 91277957943850287122137102) (lf 16643981358) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1098997070630109380) (lf 17114800375) (lf 138551552344110)) (node (node (lf 1116998273120665752) (lf 139653010145376) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 794719) (lf 141304359002353) (lf 1144024269602144328)))) (node (node (node (node (lf 1138823) (lf 1144046259834699888) (lf 1138823) (lf 1138823)) (node (lf 69823350956091) (lf 8855301948771138011194) (lf 69823350956091) (lf 69823350956091)) (lf 106994141370981130044981282) (lf 3162371)) (node (node (lf 1237015) (lf 918844284810657864) (lf 1237015) (lf 1237015)) (node (lf 15503794375) (lf 7674728314962298044424) (lf 15503794375) (lf 15503794375)) (lf 9150666052579048063176) (lf 3408225)) (node (node (lf 31338833174565) (lf 8855364980474223640600) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 9003074061943710777406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419363565) (lf 954870333587488792)) (node (node (lf 1466419) (lf 138550679928886) (lf 1466419) (lf 1466419)) (lf 1728663) (lf 9445854497302006923448) (lf 15033720928))) (node (node (node (lf 4630814725) (lf 900806796556959774) (lf 4630814725) (lf 4630814725)) (node (lf 140200686117047) (lf 9371873836529263165504) (lf 140200686117047) (lf 140200686117047)) (lf 7852597349) (lf 3359007)) (node (node (lf 972878684850667656) (lf 1080980468466057300) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 114912455598217) (lf 7010510423617259749390) (lf 114912455598217) (lf 114912455598217)) (lf 68727060930637) (lf 3375473)) (node (node (lf 101716705222821) (lf 109961766567966) (lf 101716705222821) (lf 101716705222821)) (lf 123709085573321) (lf 9224480056519836713138) (lf 918841536971112478)) (node (node (lf 105015777091763) (lf 123158187999296) (lf 105015777091763) (lf 105015777091763)) (lf 14564368585) (lf 9372081034555501134010) (lf 1008913531129298998))) (node (node (node (lf 9740205152082650513412) (lf 139647641436206) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12953575609) (lf 9372081013107238862932) (lf 12953575609) (lf 12953575609)) (lf 16443547813) (lf 3424567)) (node (node (lf 1253521) (lf 102264782405656) (lf 1253521) (lf 1253521)) (node (lf 8634004080183119200394) (lf 8707628904894762926116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856929839) (lf 3506557)) (node (node (lf 7315218469) (lf 139649252048936) (lf 7315218469) (lf 7315218469)) (lf 8855446076609906966672) (lf 1135043461982863588) (lf 548910)) (node (node (lf 11511308765289750265880) (lf 123159127523406) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1007643) (lf 14093884496544902529118) (lf 1080969474624847936))) (node (node (node (lf 1171471) (lf 1080963975791640630) (lf 1171471) (lf 1171471)) (node (lf 97926681079912863791333380) (lf 1044951123436044330) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500738633) (lf 3162439)) (node (node (lf 92370051022980) (lf 7600896311467144855576) (lf 92370051022980) (lf 92370051022980)) (node (lf 1695823) (lf 1153022671488221232) (lf 1695823) (lf 1695823)) (lf 1080995317913796814) (lf 107214867136570)) (node (node (lf 7583703087) (lf 954863182198259758) (lf 7583703087) (lf 7583703087)) (lf 729159) (lf 17114783975) (lf 12214362166)) (node (node (lf 11585104751532957843482) (lf 138555109113976) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1843423) (lf 141304358969569) (lf 1008918479804039244)))) (node (node (node (node (lf 1204363) (lf 711652313672171544) (lf 1204363) (lf 1204363)) (node (lf 35738356146207) (lf 9371900854828492554298) (lf 35738356146207) (lf 35738356146207)) (lf 1876163) (lf 3318163)) (node (node (lf 10671562903) (lf 1135017066924834888) (lf 10671562903) (lf 10671562903)) (node (lf 1646665) (lf 792723697592205324) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 3514795)) (node (node (lf 57727112241161) (lf 8855392002071987912728) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434573) (lf 1153035866970128452) (lf 62127843434573) (lf 62127843434573)) (lf 141303419363505) (lf 1134996726496591896)) (node (node (lf 11289920815357025861650) (lf 112162668904506) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1777753) (lf 8389615723) (lf 16107724912))) (node (node (node (lf 1006706695) (lf 1134993977180651550) (lf 1006706695) (lf 1006706695)) (node (lf 140200551833759) (lf 9371900858127027437632) (lf 140200551833759) (lf 140200551833759)) (lf 7315693605) (lf 3522847)) (node (node (lf 1302559) (lf 1135043455203901560) (lf 1302559) (lf 1302559)) (node (lf 8560226109437932765320) (lf 1153018271159943182) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091627) (lf 3309941)) (node (node (lf 128104447385737) (lf 123155906297886) (lf 128104447385737) (lf 128104447385737)) (lf 132505178595473) (lf 68727597867109) (lf 1116999920575774750)) (node (node (lf 9076626847213796245654) (lf 139650862661696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16711950553) (lf 1711436586065756252) (lf 864793393975787578))) (node (node (node (lf 92919001391241) (lf 13422952520) (lf 92919001391241) (lf 92919001391241)) (node (lf 1581233) (lf 17181597708) (lf 1581233) (lf 1581233)) (lf 7047274535) (lf 3391803)) (node (node (lf 1843345) (lf 113259898847256) (lf 1843345) (lf 1843345)) (node (lf 59928820162573) (lf 1153035864822644772) (lf 59928820162573) (lf 59928820162573)) (lf 69826438324303) (lf 3441023)) (node (node (lf 7315267597) (lf 12482723886) (lf 7315267597) (lf 7315267597)) (lf 1728707) (lf 2023543) (lf 107215269134382)) (node (node (lf 136901614297257) (lf 139651802185806) (lf 136901614297257) (lf 136901614297257)) (lf 2056395) (lf 115457101795695841518534718) (lf 1144021520621748288))) (node (node (node (lf 711647915559436422) (lf 918836588229263418) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 125907840344261) (lf 140751649718314) (lf 125907840344261) (lf 125907840344261)) (lf 108807751488355205487820840) (lf 3359055)) (node (node (lf 125355399856260) (lf 7379562404179991855128) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644900102929465358) (lf 1153049059767681072) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1974385) (lf 123158389719136)) (node (node (lf 4362477609) (lf 1144024264971190318) (lf 4362477609) (lf 4362477609)) (lf 778263) (lf 13872496543863466164312) (lf 12885426211)) (node (node (lf 16845856947) (lf 7379535399074901999670) (lf 16845856947) (lf 16845856947)) (lf 1843297) (lf 141304224751857) (lf 1008922877850550356))))) (node (node (node (node (node (lf 155659) (lf 1144030866671910996) (lf 155659) (lf 155659)) (node (lf 2072763) (lf 9298023804341949300790) (lf 2072763) (lf 2072763)) (lf 1585320401457315920) (lf 141303956250817)) (node (node (lf 14026940553) (lf 900825488254632000) (lf 14026940553) (lf 14026940553)) (node (lf 7822338331541218279556) (lf 140751649767472) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136905372803301) (lf 3359063)) (node (node (lf 88859811084653856798556166) (lf 9371810764144247308312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 113813078204559) (lf 8707800052675719594040) (lf 113813078204559) (lf 113813078204559)) (lf 62129722695729) (lf 878288798956634136)) (node (node (lf 132503030800529) (lf 109963377180726) (lf 132503030800529) (lf 132503030800529)) (lf 1777875) (lf 141303956283625) (lf 13691543628))) (node (node (node (lf 872488965) (lf 954846693550620696) (lf 872488965) (lf 872488965)) (node (lf 69823216705591) (lf 9298059838636526469184) (lf 69823216705591) (lf 69823216705591)) (lf 1892515) (lf 3178773)) (node (node (lf 12282224791) (lf 1135019265948090444) (lf 12282224791) (lf 12282224791)) (node (lf 57729796874309) (lf 140748897206284) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819) (lf 3309923)) (node (node (lf 57728185999369) (lf 92369580261406) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843418185) (lf 1153052360450097232) (lf 62127843418185) (lf 62127843418185)) (lf 8892402629997261095088) (lf 10940039198)) (node (node (lf 1089973376418857106) (lf 136351925076026) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 6510288969) (lf 16980599019) (lf 16912449603))) (node (node (node (lf 13355786375) (lf 1144006673993547816) (lf 13355786375) (lf 13355786375)) (node (lf 1581121) (lf 8265096218100487585864) (lf 1581121) (lf 1581121)) (lf 16443580645) (lf 3162407)) (node (node (lf 86441664369572064459407374) (lf 10200924184) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5302231115) (lf 8707718964792682594318) (lf 5302231115) (lf 5302231115)) (lf 9298240007368016167116) (lf 3506553)) (node (node (lf 128655344099490) (lf 6863008537417445982238) (lf 128655344099490) (lf 128655344099490)) (lf 132505178579089) (lf 136905641320661) (lf 11275624488)) (node (node (lf 35737953558553) (lf 113263388508236) (lf 35737953558553) (lf 35737953558553)) (lf 761939) (lf 16980599021) (lf 900825489529700416))) (node (node (node (lf 7379454313395251101828) (lf 16107307120) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 565315) (lf 950352991003951142) (lf 565315) (lf 565315)) (lf 15638257831) (lf 3473729)) (node (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 8781587019075087368230) (lf 130305886871749) (lf 130305886871749)) (lf 140203907735783) (lf 107212585435160)) (node (node (lf 61026049810471) (lf 14227767342) (lf 61026049810471) (lf 61026049810471)) (lf 102762974726248130400632900) (lf 8523800691) (lf 131954482479150)) (node (node (lf 136901614182553) (lf 131956428636256) (lf 136901614182553) (lf 136901614182553)) (lf 6241820749) (lf 9445881518900173848766) (lf 1080973874818842696)))) (node (node (node (node (lf 1204357) (lf 1144037463741677664) (lf 1204357) (lf 1204357)) (node (lf 35738356244535) (lf 7379562422871689527354) (lf 35738356244535) (lf 35738356244535)) (lf 1153045214564909264) (lf 9482770506746634698944)) (node (node (lf 46730922074131) (lf 1116998270368809024) (lf 46730922074131) (lf 46730922074131)) (node (lf 5302198343) (lf 140752455336016) (lf 5302198343) (lf 5302198343)) (lf 136905372803241) (lf 3440987)) (node (node (lf 1035920284480454790) (lf 9371846792941266337816) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8191291231262545068174) (lf 7674728344649111994430) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13577312605488242360368) (lf 878307490654584856)) (node (node (lf 131954281685136) (lf 123157516910646) (lf 131954281685136) (lf 131954281685136)) (lf 1777815) (lf 9445854497302812360888) (lf 14228414548))) (node (node (node (lf 4630618117) (lf 10604380190) (lf 4630618117) (lf 4630618117)) (node (lf 69823216672799) (lf 8855365002464456196160) (lf 69823216672799) (lf 69823216672799)) (lf 1990851) (lf 3424537)) (node (node (lf 31337759285257) (lf 1080977169931173966) (lf 31337759285257) (lf 31337759285257)) (node (lf 99135164195684672269221896) (lf 140753326931980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1941613) (lf 3342697)) (node (node (lf 101716705222823) (lf 100066161770526) (lf 101716705222823) (lf 101716705222823)) (node (lf 123709085573325) (lf 1153055660595642472) (lf 123709085573325) (lf 123709085573325)) (lf 7852679219) (lf 878304192522305566)) (node (node (lf 34638441930791) (lf 112163071557696) (lf 34638441930791) (lf 34638441930791)) (lf 5973286937) (lf 17114816699) (lf 878307492667850806))) (node (node (node (lf 1122313) (lf 116557896908846) (lf 1122313) (lf 1122313)) (node (lf 175926223028272) (lf 9150539936938691559502) (lf 175926223028272) (lf 175926223028272)) (lf 15906676933) (lf 3195187)) (node (node (lf 1302673) (lf 1134990677302951960) (lf 1302673) (lf 1302673)) (node (lf 13758980235) (lf 140750239547412) (lf 13758980235) (lf 13758980235)) (lf 1135039063399366860) (lf 3375485)) (node (node (lf 3288686605) (lf 116559507521576) (lf 3288686605) (lf 3288686605)) (lf 132506252353681) (lf 136905641205973) (lf 1144021519011135528)) (node (node (lf 66524816023593) (lf 136353133035596) (lf 66524816023593) (lf 66524816023593)) (lf 679963) (lf 16980549869) (lf 954868685058244672))) (node (node (node (lf 13624270987) (lf 864791193677463606) (lf 13624270987) (lf 13624270987)) (node (lf 1663171) (lf 950363986388828202) (lf 1663171) (lf 1663171)) (lf 15503777959) (lf 3178821)) (node (node (lf 1400995) (lf 7822239225953552613400) (lf 1400995) (lf 1400995)) (node (lf 129756332400842) (lf 8781587021274110623786) (lf 129756332400842) (lf 129756332400842)) (lf 140203773452495) (lf 1335440)) (node (node (lf 1450033) (lf 16912449582) (lf 1450033) (lf 1450033)) (lf 118761551708356) (lf 16712130791) (lf 139651063988270)) (node (node (lf 1531963) (lf 136355548954736) (lf 1531963) (lf 1531963)) (lf 778319) (lf 141304359002337) (lf 927853686511222860)))) (node (node (node (node (lf 1204359) (lf 1135043458626453624) (lf 1204359) (lf 1204359)) (node (lf 35738356211759) (lf 9298023806540972556346) (lf 35738356211759) (lf 35738356211759)) (lf 1892581) (lf 3195139)) (node (node (lf 2080579607) (lf 927851484065415240) (lf 2080579607) (lf 2080579607)) (node (lf 13490512007) (lf 1153051256106614792) (lf 13490512007) (lf 13490512007)) (lf 9150666052579048063144) (lf 3440993)) (node (node (lf 22542605918217) (lf 9298086838244058185752) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 1153051259730493502) (lf 1712209) (lf 1712209)) (lf 132507192107217) (lf 1008913529116033048)) (node (node (lf 11289668611578869858322) (lf 139650191573046) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 2023623) (lf 9445854496202495295672) (lf 15033172035))) (node (node (node (lf 11074084997) (lf 927828394321231902) (lf 11074084997) (lf 11074084997)) (node (lf 105015911309471) (lf 8855392024062220468288) (lf 105015911309471) (lf 105015911309471)) (lf 7047258181) (lf 3408159)) (node (node (lf 2080595987) (lf 1135023663994601556) (lf 2080595987) (lf 2080595987)) (node (lf 128106595131529) (lf 1153012773601722382) (lf 128106595131529) (lf 128106595131529)) (lf 8389533805) (lf 3457393)) (node (node (lf 97318121808009) (lf 112160789856286) (lf 97318121808009) (lf 97318121808009)) (lf 132505178595529) (lf 2007157) (lf 954870333990141982)) (node (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 16711885013) (lf 2072701) (lf 1135007172595253302))) (node (node (node (lf 79791760605869319544422404) (lf 12214992950) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1581247) (lf 9372081028500401651824) (lf 1581247) (lf 1581247)) (lf 15369543845) (lf 3506487)) (node (node (lf 1581209) (lf 105563317338136) (lf 1581209) (lf 1581209)) (node (lf 1679437) (lf 1153014974101405732) (lf 1679437) (lf 1679437)) (lf 69826572574799) (lf 3359103)) (node (node (lf 7315218445) (lf 7084369471799921393704) (lf 7315218445) (lf 7315218445)) (lf 8855446076609906933904) (lf 1135043461982863572) (lf 1597486)) (node (node (lf 106115288719529) (lf 131955220676686) (lf 106115288719529) (lf 106115288719529)) (lf 104576584825608356753915930) (lf 14093884496544902398014) (lf 1080971125838446656))) (node (node (node (lf 43433863667727) (lf 1135007171320184886) (lf 43433863667727) (lf 43433863667727)) (node (lf 97926681115941660810297348) (lf 1062965521945559082) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66528037642313) (lf 3424585)) (node (node (lf 125355601207458) (lf 8855274908481676066840) (lf 125355601207458) (lf 125355601207458)) (node (lf 61028331806735) (lf 8707718983484380266544) (lf 61028331806735) (lf 61028331806735)) (lf 1144046262788374734) (lf 107215269789760)) (node (node (lf 35737416622121) (lf 1135007169977434158) (lf 35737416622121) (lf 35737416622121)) (lf 974937) (lf 17114783927) (lf 13087719478)) (node (node (lf 12819325107) (lf 139654620758136) (lf 12819325107) (lf 12819325107)) (lf 1827023) (lf 141304358969537) (lf 1080976073842098252)))) (node (node (node (node (lf 1597579) (lf 83572547764248) (lf 1597579) (lf 1597579)) (node (lf 69823350956079) (lf 9372080998813587701818) (lf 69823350956079) (lf 69823350956079)) (lf 1876131) (lf 3547567)) (node (node (lf 12282175639) (lf 1144024266179592264) (lf 12282175639) (lf 12282175639)) (node (lf 57729259987013) (lf 1062939679260966924) (lf 57729259987013) (lf 57729259987013)) (lf 16846266603) (lf 3539297)) (node (node (lf 31338833158153) (lf 9298113859841822457880) (lf 31338833158153) (lf 31338833158153)) (node (lf 53331750412361) (lf 1153051260133146692) (lf 53331750412361) (lf 53331750412361)) (lf 132507057856689) (lf 1135014318682636312)) (node (node (lf 102816619585683) (lf 113262180548666) (lf 102816619585683) (lf 102816619585683)) (lf 6510288981) (lf 8389615675) (lf 16644333688))) (node (node (node (lf 2617319431) (lf 1144001176435408926) (lf 2617319431) (lf 2617319431)) (node (lf 864796144299327646) (lf 9298239982621621616704) (lf 864796144299327646) (lf 864796144299327646)) (lf 7852564549) (lf 3178789)) (node (node (lf 10551960965571011592206) (lf 1144052853481914492) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8560262138234951729288) (lf 7010564466812788293646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057873101) (lf 3375481)) (node (node (lf 6789194545579406164104) (lf 131951999451166) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 123709085556937) (lf 68727597867093) (lf 1134996726899245086)) (node (node (lf 9076653869361651826838) (lf 116561655005256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16711885001) (lf 1711436586065690716) (lf 900827140340645946))) (node (node (node (lf 110511187435657) (lf 13691387980) (lf 110511187435657) (lf 110511187435657)) (node (lf 2105537) (lf 17181696012) (lf 2105537) (lf 2105537)) (lf 6912794663) (lf 3350935)) (node (node (lf 1843393) (lf 116558433779736) (lf 1843393) (lf 1843393)) (node (lf 59928551661581) (lf 1153051257985663012) (lf 59928551661581) (lf 59928551661581)) (lf 69826438291535) (lf 3473791)) (node (node (lf 7315169293) (lf 12885426222) (lf 7315169293) (lf 7315169293)) (lf 1990867) (lf 8121147507) (lf 109964249595950)) (node (node (lf 136901614297241) (lf 123159530176596) (lf 136901614297241) (lf 136901614297241)) (lf 137453853360330) (lf 141304358887615) (lf 918844288233209928))) (node (node (node (lf 927820697673220230) (lf 1080966174814896186) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 117111478853765) (lf 140752455024682) (lf 117111478853765) (lf 117111478853765)) (lf 108807456308923179341512744) (lf 3457359)) (node (node (lf 1368103) (lf 7600923333064909127704) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 1153051258790969392) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 62129856946281) (lf 131954482741360)) (node (node (lf 7583703081) (lf 1144030862041055278) (lf 7583703081) (lf 7583703081)) (lf 974919) (lf 13872496543863466164280) (lf 12886237248)) (node (node (lf 16845856939) (lf 9371783759039157452854) (lf 16845856939) (lf 16845856939)) (lf 12986944728738600517712) (lf 141304224751841) (lf 1080980471888609364))))))
set_option maxRecDepth 524288 in
private def p19602 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6a20d2c0f10349068e07881a28bc70fe42f145e787f2179a616c23717e92ff62d18bfc8be308d42f84bad8ae62eb2256c0ef09592d361dd8b4c81970fec0654c2b817e0f4c17d4c2985260ce41604b3587560fb40598bd9166930961d58c251675309e16582ee984b187c34f4c23891a1632610c09903652e2e2ba8b8a8aa315442a48bba983f12f45f44c1d846e029c0dd469b87ea1a6a607c3b103a6014423d8c0e88070fb42014c1b837216f25bec09716f930661f9809701810ac618f82b08b4f198412745a58b4e169421946778d8a19da607cc0f01652fc61f885a117e11b5e36c83f10dae175a60bc1c30b21089e2d083f1044e15ac2eb4b8f971e30561bc83771691304e2b881df0b2930461fc84eb0bc217942bb823e96db15942c1439787f608f45b6431387f613ac03c85e1072e0c4a5f7c3f317dd303e1c1858285630a3c1584371876e0dc25b7c56d0b21186e1fc85eb16dd002600486910c352e761f98b9c981b025c0584b3787e608bc59b4c0b87f22dba604c3f3045a2cda5e8c29317a11a1634e86848cfb1b6433e4c078c0619b2602c58d175a2e1a601c62f0cc90dc61ad837096e70d6c5b94c018d3e1ae633582528d6f1ae435b4399871e0e642c84bff898a17425fec3f90bd615b42f143718a9a0dc2325c6b90c952df62cf856117ed1b461f98b7c837306e43684bfb8426025c1268b7b17212fe65c9866297ef08ac5a4c3f116912e6e1f88b9a97eb0fec05380ca97bb0b2c1ef4bdb87da0f942cd8bda83731b4c36041b7836e0e640dc4b49969203022f8c57707f217c45ee4bf386b214fc1b44b6f84722dba5f8c561042a2e6a5f7c0c116f6094202dcb79049d016602d805900452e261f683a907ca2e225b1c35b16c51976369865c97db0d6413983668ca71b643294beb8d821602343c6d90d0e0e125f4c5730aea10ca5f3c3d5173d2f9629b85808cdb0fd41a483bb081d19ae336866a97c71b7c33fc6b90cfd2f862628bdf868e0bba5eec5a30bc52f6e2eb8ba708052f0623b858297730fc41188bb887ff0e9c19583fe8d670d7c1ef4313867a0c4a34dc345081d196632c84150d661a9231ac6610cd21b6434e86350d362f040604b9d973a025c34f80c10c7b19b431e46558d8a19525ecc6970c5f1b143174b7d96fa03025ebc6d30da216fa5eac6610cd21b6434e86350d3603041e6840297a7086c5cccb9917452de65bc86d697a313ac1864bb587da02ec20086930db2025c1148bb4976f2edc31a4bcf8b5a16ac2194bad86be16ac29a463b8c762eb41274bcd86b60dc25e5c33305960bb25e4c09b17212f1e22284c886db0d6c1b64b6b8d3a1a6a289c49d0a262daa5e2c09717212f0e2d785a304152e1e2438b8697830de42014bbd82f609422a2c5f30ada0fe42a2854b0b462ef25dfc59f0b792ef62f08bbb89c6139c2194bb989b217625c7c3f1171d2ede36c8692976b18d40604b8f88061a4c36c86350dae2e3a316c3a506b218b25d9cb3b176309345d7c69b175b1a743344bab877e12342ca4ba98b362cec5cf8ba78d262e9636c86d697470fc42b5821b0bad2e863498b3a973f0fc42b5822f0bad2e761d584029737175c5ccc6d70db22e5e330824c8d0708841f983e516ee1a0c36883770da61a542014b95969e16f25c9c6d30da12e461f9821301760302341c3f10b362ddc2eb86d10da61b6a316c36901621a0c369862c971f03041c185d6971b16bc2b683f90bee08cc2f14b8b88c217825c4c5bd08062d3e5a786d0970f15b41fc8483086616b427185e0970b0d6c2a784a708652e0e2a2854b08652e0634e863a96ff1a6c34e86c696fb09345bdc63516f31b643304b778b3616f25bac3b506dd2dce13d836e88df07441d880b288db11bc236839a96e312a42794b6f8b5e2db62bb85e2829303bc5ae81488c631a743184b6b888a132a00ac46b0952005408844098946051a1c5c38b071a1022064c0c9047d2da61df84930b2519ce34886728d7b099c1b282768b2f0ed41cd458f8b1e0e342cb464d893a132230ac6150011066607381ad0331185e30b8008887f1144264427984ce10fc1b2827885cf0b9c1ef46338d96193230fc0b30c3b187c31945438a86024c30e86bc81f703ac07d4b678bbe13ca323c45501ef03ac07b44cf81d6133a299c6cb0c8d0c2e1368049061611a414d40fd81d6115429980fd001e0692328c08d032d186630c86508c5303ac07e445784d600ec22b828a8c3b18743144b6581d6112c07b464f8c921b343274015802a05225b1c3b506e12d8629981a681eb03ac07a40f981d600ec22b80f8895b12b4038814a899f115429981a7001e03f2266c4cd0832133a041c6d90c690206040801501052d7e01f845d020d2d7603883de96b709445acc6c30d8a1992204c3f5081610242f083dd06190b0e2558148852f16cc2d88432852b0a5414b8110857b0b0c1c582bc96af03ac22b80fc894f129c25283de96ab0f0405a4b538d2a2d463698682969f1b4c34a437d87060df42eb432d87ee0a4c165832d061d2d361fa833f081d13e616582ea89ef13e421084f6969718d436c862a9693175c5a3c63b0d3a1b825a2c149095612b41ef4b43888e12525a0c7a10f3e10ca59fc3b10396160259ec219166d2cee1f6839f07c2100a59cc8e51372071c4c94b378136030259ac3ab07fd) (ReplayFast.packedGroup 6 0x1ac65a82e313a105065ab8140854f0a340f081d70a7e333c06d885685430eac201423384660a3606d8862846707841d581d70386044c1f08b3b0d2a1a5c5a88b930d2208cc29f8b5f0b020d9c1b485850ee21dd41c1855f0ac6024414682a705522cd2146c43708fe1aa4355868f0ce2167413a84b30b7108ce59d86970d221a4c5d2808306b207841d583ed0412075c0e1899513e2159404c8b6d0d0e334c146838d01a2250c6348b37135227e42d782330bf6178a146c28d08e20f8423289c30542327a669c9f107c2334c4e1834d10d5334e18b8c9f854a2cd2232c2c1009e30920f0c1e30412037c0f081d70386239447088df11a6239c23285650a7e327c2c04cd18b4232ca667cc9f167d333649b831b12710af603082bc99972edc61746ad8c4a1ab2182c30506a9332616382fc814b026404b892e814302940504cc793e611dc4e24cc585aa0f7a652c07712d9031e65280c6998712ec2df42bd89220d3415e4cc18a7e277a65fc4550c5111961d4846491eb135c47a4cbd8796100a48dc5db174e1002232c3a30762246a231c46508c60e6a659ccb308012dfe2c08b7f080132ee1e683cb169132e610c809b196f1a9c1264cb58686022a13fc27f16e932ce36b869299632edc64d4caf898a0baa656c53f0b0132ae1df848d05712d1e11884d9168e3062654c1a10ab1329e5c985bc887f128c21f4ca598ba0bfa651cbe70d2532861988310993f2dfc59d4c9d8c0e2eaa64dc3e108013266275830c992f2edc59d4b47968e176a230c461088e10ca618c22501761a4c0418c30992b02ec11585a1171d2be62fb8b6e8d1b1a3433982748c6318c4059400b81f6002c0874acd95f20d945664c93891e163a648c4ef09da10ca340c5e10bc61344106868105fd2e1e04d8b868d13167c34446818d0218f40614c6f98de02fa647cb6b08053236298855499171a442c04c898b5e17a2643c29306191b4e5e6836f0a6e09c43694c858d2219dc3694c1f8982307a641c4530515188e147862299030f0c24781e70b2931fe5e582cb18fb0a2c22782ee89f30cc427c4c7b847217a263cc5f30ada165263bcbb7080131d62f585a318e715b42f04535834214d2245c48b086531c633f869898df0e0417d4c6d8636188a635c07502de022a634c225017630c2633c49d0995313619b8c4485670ebc29b837304e20acc62682ae98cb15dc11e85e8970f02ec5c34c63847631862d785e298bf178c2f0820d09a2031417e8c5d8cfe18e22d2c5a507bd316e1c1858098b319f45d282f918af0f442ea4c5587aa175a5f3c083174a2cde5f38b3698a70ecc2074c5185a213941864c4f89ca10ca61bc22f186e2e7a626c3810af602ca625cbe90bc131262b085d6988f14dc5e64309894e0c2416a4b6d83962db2622c293061d310e1398b52988302640e580b2987f0a3c17d468b88fa1a2c3554c3d80720a1a61dc44d099130e616683de8d6302a43584c378dc230ae5c080c498230ef4302840e97d70ef42ff840e96a70f8429f8b3b16a60d9a2e3c5c707bd124e030849297ab2e9c2014493877e124c61440a18142008a5e8c561176b166c2eb428988a60a222adc2cb0619155e2ad841b0aad18b61d2853f07d20da43168b5107062faa5c3c5a1044a2d225c2c5770bc51b6615286868da71b642be46cd8d221b34369827116fb14dc1b946278c26302a30ac6150c4d2d7e29f8b3e96af00ec5ab4b458b46178a36cc37f05591b4e23b85848d9b19dc3488477055a0dfc2c146cb89d61b162d185e08c470b1c17c46178b362ee2047c029011e015430b86228d8700e41b740478152011c1cd46b18146008a357c54717090fbe1f78c2a86270c4c60846a787da2f5231ac3ed0c691a960778b448d4702ec5be46a187562ed234ec5f3170d194619b8bd0881303bc204401581de0052074c0e90ca1047608e8b5e81870fcc061410381ce040a203c3ed080d066e074819a833b03a40ce419781d2065a083c0e7020d0416073810484eb099c13a427784ce09da17dc3ef05f50da61ac836886cf0d641b3440587da10122ebc3f10bad031e1f980c6817f0fcc05f40c587e603122ecc3f10bb117561f885d48bbb0fc42ee430187de0c0217fc3ef05fd0be61f782f885fb0fbc17e40f381ca03ca33ac69d0ce91a2e366868a8c2f1b3430b46718d9a19c2320c6cd0c810e1636283848d231b14361467b8da619ea24dc6d909351a2636c86888cb71b6432d465f8cbe1aba312c6910c491a3e365868e85231b2c14846158d96185224dc6b10935105635284148d1f1a8420a468d8d4e1052345c6a308290f5e34783d68d131a341eb43858d120e1233ac68b07090a4633a8290986b15845fbc5a101762fda619c45d0213039c08443ff87da0ffa618c09b01830fcc0604c2f875610061f684008bb70fc42ed4b3f8aca2cfa59ec3f316792e2e1fc8b8a98270f0c6094b7586b62dd213cc03304f12d860788b60852b03b414a42c381de0b0a145c26b051514d61af8534822303b4088440f87ea103a087c0ed021d0436076810c821703b4085437386b60dca1b7c35b06dd0b5613782d4850f09ac143428984d60a22187c3f7061d0a6e136829a828f03bc0a3414b81de052a188c3f706210c361fb830c862b0fdc18a45e987f217a22f0c3f90bc117961fc85e4834f03c40d341a981e2)) (q (ReplayFast.packedGroup 6 0x2be26a3c41d084a12526a2c53f13c913ce212826d085609bc27943d7974a176a1c2c38507ad132e0e589948217107c21684ca8097042c086804b08d90a261d98bcd05123422038c0710295350e10484cc898f350c22783df0b66131a6a1c44f0942131a298c5310b69323629885b5083232326a0c2351709312e20c84290aa52fde5fb88e0814706dc0df80a3034d08ce06f823287130e241ef4373889a113c1b94bf78396263a344c3f30d11291e1d183ad148d1b7e163831b09c21b7c2ed4a5f8636134a035c5fb00d5194652f88d48b2f30d44c1445f867a0c4220ac1b10366067422f841480d713ac03544898ac22fda168c3f70526165a131c263179901ae328806b07ba0b442448c4a9a7f05145764d3d81b6208269dc229027934e6192885c9a5f34e45ed422b845634ba69cc231109134de29f88629a6b17ec6054d338a7e2632698c59f198534be2b08c4917a2348c2d088f897cb070c5f24d2d897616ea695c325113534a61dc8bcc9a4f0ec40598583009e11c40a14d25828a07d2691c76b0bad33461f182a0981b08ac6684bd9981a2f641504d2181b6219a0dcc1b90afd347e0e888d897ef025c5fb4bf984962fe42dd4d1d89b6332262ecbf9049d0bee62e82fa9a2b020c5d28d149a37088436883d51735346605d821317dd1b5e2b0822104a22fbc33083d50dad345e25a85ba9a2b08845a5cc4907aa3062583c213012e04f45a5846e881b2c2c2068b069a27020c5d280c307aa3122688c3b103a2160a5a2c5ef168928262b285611411343e4dd853f13653316136835d0735007600e83611989343666f83b91a170a245e648ad81e203b40de461984420854498458586520c7445644158c3210522bfc57f06ee1612344c0bb0d111cae395872d00451cfe39f87410045311619c8c4499f306041254c43874e310a61bc09b186d2d4e1cf8b5296db0ec45b64c41876231025d1c3f919f10b4e2cd8ba280e70b4c03940f5806e03d2328c3f90ca134261d9836e9a0f168410a8c489a0b0d2427a4d038b3608845c74d0187fe0cac34c86b70a2115d62ba8573179e2eec2f2459786b6165a67fc31f051e0be267ec35b06130f7c037830899df09ac217841d19dd33ee1638b3499f30d7413683c30ada0e6a67bc3ab074a1ff23c8c7910a7e1ea224bc26b04de0d1c176434b84d609b4212841d07760d2c15c82bb00c2125a67ac53f165d33ce1a18cd699e309ac217841d077233be2aa836c95f316d41ef41e583ca0f0c57c42f184d609bc1784ced87ee32ba5a0c41d085e10ac2128b4099d70d0c17644f389e60c5255dc1451575185630a880899d30d3466b4ce7845633962eb8ce387060302670c3f906ba09b4600c577180132be137835d0b520f7a3f7c317195632bc3f0c7ef06360c943f047ef8fde0c7c3ef4caf84d609bc6574cdf87720dba66ec5a319b70fe466cc26f06ba0f7a66bc26b04da017c1e082ba99330cf464c4cd584d609bc26282f0993309bc1368c98995709ac1368caa99a70edc1b74ccf87860d7413685711803027c1cd453b8a760302544c7cb04e61f422e1c7f90fda09cc403448b83a20a420f9c5f318e507c60f983d503e11216242848a8b7716ec1e585c28edb12dc286476b87960f545ce411d8ed61db4219400b88ce04a4225800a81cf039c08e4a7f8d4e094252fc3e319291d366008b3a8e972a2452f814f14fd01663a6874b00b104f605d8c1881f7112c09e803701f532ee321862500a532d6163859b0ba932c6235810c99470114233810e970f15ac5c34c9f87ca325264dc3a7012532161f08c9498ef04c4022846b021d316601f8108984b0e7c64d4bb7976e03125e0c3e318ed2dce1e1859496bf13842ec4b35851e0c7c17d4adf89b60c8c17e47f18fe61fc4011454d876e15341b644e989d20a64186407b85960cc4261828105d501ce03d8072856f0adc22480390515270e222844d0b191fee1d3831f08010a9e1d382a68f4f0e9c20347a3874e0a3c18f84e1080e3164349477586ea0e042008bb701811dc61d684771909175619184d70dbe17541bb837f080231c417c46df8dbe1b8433f8b6b05f20dd420046a9874e0cac659468f8d6e1a6230ac80b08ee1f922a0c5410c2a1f9c19487de8c2b0cac19287f68a8320243f283210ff514ee1cf8cb08447089411144a995b62a840ae8ade826f12a40a340f5826e03d2295c2fd07921002111c2231251134e1f1840089670f8c194840088e70344232c0db105d0da64a08565125d00ee01d836e86af109421584f486ab08b419bc07701890b8e13d82bc84d3036c435422f81b621b205cc09b0aca0ea41178cbb0127328c201403d8052306406283cf017202dc01e8385012609a430a42c987ca0f8c4e842c1896e12e44e842a787ca1002148c3b101610a36226855484c71554229836e84b30d3424882c08467036c43241e186ae0d540ebc3b516e506165f485e68083037c02089df03ae263c0f189e9041227ac068855704b2098c49e853f163208b44b4404183c60104047c0db10d101ae19b84eb0a55010615382090386078414681d7132a02642b287a30f4e0f841ac823307560fb40898ccf1676309429d85410d261a5434b804f0cfa1a1c33d86910c5e01045b68bc1016211cc4e1809106ca21ac02a808f030a188434782910592134c19182fd00ea) (ReplayFast.packedGroup 6 0xbf2520c07b15e528be19882cb09d20fdc1498c510f9a130c13e84f88f9b10cc14b86b28f7b15dc11a85e68eb71a4c617452b8c72020c33f86930a550c4e4d7877f0f022f841668be880e3168c1fc835b09c601c406d8a13017a28bc5ff834717c2154416780190f9a1ef43ad81d7010a01dc1898aba91930ea42b085db181a136446449038656240a36fc3e30dbd28f65d68bba946b11c4284497b947a28dc2b08b4712f5284651a8c351421284e2d18d36941f35644de42e186ca0b822bac5750bc51f5651e8c3514251f1e5148c35141d0c4e2d187c70faa0c7c2f683130f9928be24b87d692070c7c5174489920629042448a14888b2e2c2228b430ba131ee2bb8c7a9b53334405848fb9b5223ea6e4c6930106371e5c889aa9b8b06041274dc38c6a093a5f7c32b080d1b1e0b988c68d7f1afc5f786c69a17342c1b74dc1851e1e9c349867d18d9323e64786689b7f084c4bc4c7f866631fa6dec1cf03a2230a6dcc3a91b7136ee04d8219018936e6330866917df2e945b58bee9b6f03c407681c09b6b02c44e54da5934a36944ae4db382ee09426d8c3cd191d36be4ae89a1134a2cec5d78da49b5b13141a385289b57084c1108a189b531a4c5d28d0711d1369e13d8bca9b4b08745de4bff8bda168c5ff4da38b3e0fa46534907851e0c641574327864e241a063c321051e01dc0634da1889e1322691c5610462348a6cfc31b00ee3322656c57704722eec644442188421322063c22909b6031a5ebc69301062f5a5cec3e51739148e291861298fb0c941704bd987ca2f621d1c3a319592fbe65e8c488caf0bdc48b464f98fa0bb224ac85302f622ea0cec21901362fba0b1c3e9023314fc5df41079b2e0ea46bf869f0cd61a5c34886930ca6020c2b281c90432026c32b8495167a06cc2c18251018a14e405b804308ba04640b1819d0c9e041a6cbc3a91afe1a7c335869517261a4c32d83e50176084c6cb4d9d87ca12dc680c1811a01366e165833305dd366619586cc9b2f167c0fa824f1b2b05442df4d9380ea030a601cc0304a536460b7824e9b1f0604129463b8c7603026c0c5990b7d188e18c86229a2b0ea41108561012e34543b58b498d2636045a44d8d875235fa6c5c27b19bd36261c883de96b72d6c2bf45278a4e0adc1794d878b3e31742de49c780ee271a6c1c17b10cd195e2b2809b0362195c5b58b811b0536161e68b3c91a3093433288d10d4d125624a86bf0d8e020c5b58d83967a36061e684029aff0f942014b7f87522dfa28dcc0b0a36184a4bbc21d043225da364c21d02f62fba35cc6b90d9135f60c0876c9af708845ed48d186f223426bcc21d12b535de0c182529aeb166c5cd4d5f8442357a6b9c8e7178a26a26b8c1c91adf07444694d45958635126b5c3a9039232e267ec4eb1aa502c605880d919f935961098219130535560bd884e9a1b08744b446c38772343436180b48a37183428d8d538aee08e46444d4b8772343436181db813e076c05a4d378bda0c4a68dc5a30bda33e611f85e29917341c5bc8cf896ab08842b08d1b049a0de4645866480c7027c03181db16a933f616c80b099870fac66142d981aa2192156c3ad07ce09cc1b3857b055902c611980b105b1316e03b881e866b0eec19a840e88f311e42bf4af796b61602465c22111952bce14b83de958708845e848d18d22316a465c21d11a102c605885e981ba2082193cbd10462232a058cd53040e354c5fb80b1064e15e456181eb0bd233f406e884902f6074416b8d4b099a063c5794ac39aaa08e42f48cfd01ba08740bd82d7099a12e40c78af68bd333f46b343279aca2fdc2bc8ac30bd207ac193440d9a6e21aa193c4fd03a20b5c2668d4b081a0c9c06e885c9a970b5c16045e99586354c05885af17ee07442bb82390bd2134406e8849043a05ec12886670d6e352c42e4d698a7e259a561c0b117ee15e46b481eb1ace074405e85f9071603746b58d5500ee2b0a6b6c3b3179935ae1c580dd10c135a60588d53181617e46b3c0dd10cd02c60588d65840e354a6b1c21d02e60942058cbf701ba21ac43686ed0161358625785ba9abf08744b84d5d839626126adc9bd158a3566118895e9aa7354c06e88589aaf158468d4d5581ba21226a9cd4917ed2b0e0408ac29aa303744354d4f88ee14424bcc221043a25e26a6c1d117f621621c5c5f909d60cec1c5840e9a632eec2fc85e09a3b15dc2f04cfd8bf219b25fbc0dd10b52f5e4cc8b5d827a2d2e4cc8b158452257a589cb5d0d4912562b281c90b0111162228494958f0fac698465583a21a44317865516da2cfc245846f036206cc297808d033a193c07349df82fa094a36ec53f0b7918ae33183d517ad0b6647082d917ee34744c78207046626d410c809713d60b761f5824d0da2198c1ea84bb17ad0b664708d1d040e08cc4da8793012e0ec42bc89eb016227b411c8577181616bc6448969043a184c1fc89eb07d615e428a851b09d6275403b80c505ba18dc2ab89df19822d4458a8b1305b20d9a058c1d1012e0ec41f985610442166c2eb8ac50dba1b8435f862b1702160423780b10a7e00f2562c083174a2d2a54cc5ed18150b7616b8cfd158e2b1416e8a989a3b34744d14d4b88ee0c9c2874d1d846626d46a488e0863b0c7403b8d1c80e301c41ef445f89d6117a6a4c1d117f52be6217842b04de))) (q (q (ReplayFast.packedGroup 6 0x101c234834107f20ea41a18407062e2cec6bf822f07fa02f4071807100f628ec3e787d1146e168c5f78323144628b45e582cb190e09f43598c9080f70fe42e984071afe0d6c03d85a303ae12245ee890289130d6c512832312ed01ee6bf8a3f03ae23ba038c0bd07fa08bc07181d306820ea41a18407167635fc4d9849707f20c5c1ad80710fb6075c513831f14662f2c16584e900f62f7c5e782e686830ea41a18407167635fc117834108d303544488469098a0b346c5888a88d30c5c17982ef059623c4475888a86830d0c11783a906821f1c244820708d112261d48403079a2cec4bd890088d311a45f7848888d308bc0eb84688f8f0ea46bf89ba868302f41fe822f01c60ea41a18407167635fc24b8341040e2f8416587c7063e11a40eb8901012e1f523e3c8ff012e2842234c8fd012e1f1a1a0c9051476290c04b81d7186a286450b42cd8682221a14dc5e1059a11a427a40198b4617b42f084eb09ce0fe41ad83b90aa20e6c00c829a91e30c7c444434186562232175c4c506820baa475c27b110d0d0e11783430c4f035442d40718b4615dc27e85ed153201c42f04343868608bc4dd88d7040e08bc5eb43d18d26020c58a813c868708bc3498083068607bc5ae88d6868725d42db83fd045e074c2bc89bd068613f430988ea868702f41fe822f01c615e40e985b712ea0d0c4de83d10c4e28521e8c3e50d2a2e4c349867d068e261c4fd84d109d623c41e889fc91e30f9434a8b930d2619f447882ef058a27f667f89b093f731ec4cc49878b320f744788bde92eb08bc1d485611ab22f6a478c4af0b7d23ae6058998868708bc05e83fd01c625d434a89ad06860dec4d946d38cee1a441dc86d286230ccc165831086f72e4c29f8b5304e2358417941d391d635ac475822f03a60dec06a88f1167626cc0e983a9045e23ac1bd80d511e22fbc4ba49779452289c51083f90b462f72478c6930d2e020c3488c6911e225d44bb8d0f040e26624bbcb3f11ad25d60eb89ac91e311dc5b688d683a7074c11789b691df2fbc51348eb845e215c06a81d3130a35bc2bc81eb07fa264447588ef12ee23c4103898291e315e4309855711e22c32475c3a903ae261c5f78975040e23aa4c3c69f0cd6234c0e88d8e92eb35fc5f78a0a91df0ea42018b3b079a23bc04b81d10d9225d2475c9fd1a9223aa4bbc69f0cd6084c6e24957843a212a478cd3313291a261658d8906291a1e05d821307c2370a159c2b307bd16e62cf8313896e16fa159c18f150d074e1598d6b0566074c262822f10ae03541a38be1092e0bcc166820706261a1c5ff84530b711a1e4ff8d4911e116e605e89971a361dcc5f443139a2a234a159c1d3098a0b5c11780bd056602e41bd834705e6081c4de8bff1a36114c18941d3845e074c2dc80d511ce235c08388d28b7321ac1bd84cb820e215a1bdc22f10b50ace1178984854b0b2c19882ee83a708bc1fe80bd015a038c0e98565132a074c2b282a5056635244c142b3875235fc34a856505660dea0e9c2a5068e13f40e989bb08bf35ac4ca41d3812e0b5c1d483f31afe074c34986970d2218bc22f8d49020e260a22fc9b303ae1a1a1bdca0513f614fc6d142b383ae0ea46bf86970c5e19dc348869517261a4c04183e50aca0dec1a38097141228044fd8c0f0176167c3448957017e0b140c3807517be022c22f84af009e280c2dc831f05650a9624b8347012e0ea41528565130e132c5038977196d261e1a38497054a15941d48d7f0d3e19ac4c281d10f6f35e412642a589fa0ea415287b70996265465c89ba8f6f025c16b83f303a626cc6b5898c854b0ea415281d7130e101c50c8d6b0f6e282c22d831f141928663ed8a2708b60c7c5194987812e0a9426581d707520fcc34986970d3e1a44317866b0d0e25dc12642a5815a15e40f5809707520fcc6bf86930d2e1a4431781d70d0e35ac0e88d1108de0a944c34687815a15e40f58d5d135a160c05982a585560a94545868689170ea46bf86970c5e025c5ec848b1ab9209662d882491630ed415c422f841208ba134c491057108be06d822f0ac20ea469782688afb01d413ac2cb1941074e1d48d7f0d2e1a4434a8b510d2614fc2be858103a609d222dc35b07ee0b2c19884e9148108be117845a914f0fdc5ee489d8cfa020c1ea83d118dd1b36141836e8d4305742dd45f183ae2862117c0db045e21b2112c229044a256a117c22f01b60824101886b10b202ec5ce8229044a212a117c22f0bf6036c69a8577046a17c42f384eb10b202f404080bb109208a45ce8acb00ee22c2117cd21045e116e06b8d3c845f1a8406d822f109215841d48d23168e36c4370429f87522fbc19586cd0d2d08ae492822b11f109d61f283a906b22fcc5a98687006610dc22d829f08fe09d4338c6710d551a8610180d701b6208406d8bad186222743508c0d0752082443b88a718d20ca45e046a1975a036c618889d0be2220c45383e306521a844294c31841222ea44ec0db18a231c410483a9113a30c443b4c7198a2036c1d485f118e2227659d8bef116e075c44e4c718be202ec3498083183208a44294c5181b630361048882975b2eb41d48d7f0d26020c09e822901b621225d6c0db10b12e2e1c082fe96870fdc27487cc95e701dc42a4abb83ae227a17ec5e10bc61344106852b01860f341e9840118e2) (ReplayFast.packedGroup 6 0x52603881491b2e21aa0a4c0bd07fa08bc071807b03a60ea42bc82711afe220c6058613080e0c5c60585770472322428a82ef07b2138c2d78d7f07f2052410081a107ae0b8a138c3fd045e074c03d857904e2184c605885884e302f41fe822f01c601ec03881d30d3e19ac2bb83f90af20ff41058c0b047216bc28d8c890a2a0bbc17983d9059e09c4352820103420f5c1f7821d06850fbe4b38b5312dd0f5e1dc826286f7025c0e88d18868705cc12740c189d609d203dc0c1068201ea0f6cc9510b1030603880c100f603540f683430d2608aa1a1cba51a0e21620f6c20703d908ae59d886283db030403d80d500e2074c1d4822b03da0d0c3498697174a1a444fc8d4513e60dec6638d9d13890dee4f9837b00c625521bdc1cf08f10d0e6bf8b3b14a908ae038807b01aa0304115834181aa21b2115c3a90ac208845ed822b05c72cec45b422b84420ea42b08bdb0d262e9468985db00ea134413a89db00ee214a060c07b01aa030466f82711a5214dc1d482e304562fbc433422b8d2e219c1958770818301ec06a807103a608ac4368d290a92337c138826b08a614dc6c583b9013e0ea42b082210182100c20383cd07960c5c2eb86e11702030c03a82e3063e218437782cb09d2313c13a42e39b162172060c2210ac20ea4349869701062e9468986910cee31242ed80750b020f5426881c3018209d405a8381009e2174157831f10c108ae03d80d500e20ea40f6822b1afe22fa115c07100f603546c58d2903a607b444f835b05c608ac1a083f705960cc417784bf0a620f7a115ccdf04e208aa1a0ca1b1b2e2942171c07100f603546c58cdf04d6074c0f6889f04e20ee42bc82630862116c4ee822b8d2e19dc1dc83a9063e0a3c36982af08f6013c0ed884683db0ea42b0822117b621aa03dc071045e0ff405e80e300f608ac0f682e30682248459d820711f50d061d4834106862cec5f7891c868708843498ba51892341c1e5820711ee0cac4644341844215841d4834108062cec20383cd0796247448483230bae244c37082cb188a2e046c94341844215843498ba51a26341c2ed8075040e23cc47b832d11e90b8e038807b045607b468a81d1012e0ea4171840316760f3452986c912fd0b8e1038d15012e37220f6c1ed11d20b8c34f866b03da0744129818113e50b8e1d48d7f16760b8a0f6c3a91a2a15841108bdb05c6248c59d81ed05070f5c349422b80f608ac14188e900f608ac141807103a20d0414f89f2868301c403d822b040e0a0c1d4834108060f340eb81d1012e292c364897c8683025c3498083172217c2141c35b017a0ff411780e300e20ea468a856104420a0c2018407079a0f2c18b85d70dc22e04061807506822fbc18f871b0e3224541fb8bcb05960a0418782990b490d0603882211b7234540eb8dc512150a0e68a8693174a341c10388d484570a0c474828300f601c41d481d1068235fc52b829f04550d0603881d1050601ec1d486970d3e19ac0eb824d04a608741a08d9913010d060c08a4a850701ec03883a91a2a15841108bdb124607b42ed86e116d62fbc11541ed89b2233a03dc0bd07fa08bc0718071075201ec6bf8b3b05060b8c5f082cb03da24840e8820717f628720f6c3a908060f2c1e68b3b1a2a08844898c490dc22e040f680c285c7247c68a8a5485070ea403d8407017a0ff411780e3068e01c41418be1098a0b2c179820704f60b8c1a08919063e243a1a0c3a908060f34203809703a21b445fd87d51b550b8e1d484030796101c68a856104422e6c68f831f11b90a0e1d4807b1afe01c414182e3124a352450f4283875201ec2038d7f017a0ff411780e3092e0d04038422b83ae0d0a03dc0710d26020c5d2807b040e1acc47d80971b8d07b603b88cc80f707b434f866b0d262e9434a80bd07fa08bc071834700e215e4306822b00f60fbc4fc8ba51a2a15841108d130bb601d42688275122e1e8c467422b974a08ac561837b0506352450e43ef845e01c405e83fd01c60d1c23485790c1a07b434f866b0d262e9434a849707de01ec4fc8ba51a2a15841108d130e3a176c517865680f72e4c2bc828303a2155c6a2807b15650fbe2bc83fd045e18345d280710aae2ca46a282e313f10a0e561837b124107b634f866b0d26020c05e83fd045e038c1a3807103da2f8426282cb05e609ec10382830f8e23ec04b83ef17221f5618f8a1a87df1a7c33586970c5e1a4c33e8083012e07442378b9104a6013c1f78a1a8f8f1a4c5d286b39a2a341c46a42839a3e36ac12641ed8d2602f41fe822f01c6125c03881ed050608ac1a0c1d706860c7c1a08d151036116c52843418e3a116c48b428383da1a4c5d280bd07fa08bc071849700e22b0c0eb8341063e0a0c47d84899a9226aa141c7ab08b627720f6c57907fa08bc306869f0cd61a5c31786930cfa020c05e80e3092e0d1c03881ed08d20a0c11582e31036249422d809703a211bc5288253009e0fbe1478c6b07dd0b8e68a88e684572e94041822b012e34545c88a1e850702f41fe822f01c60d1c5568a8f06b61a545c983e505c60f7424482f3164a0a0414186290d43057c56e448986b612bc1738b7d0b750b8e5ef83df095e36020f6c3470af20b8c0f68dbd161111a61a08343949a345448643418d262e9456189c480f71a841294071845e0ea41a18d7f1676)) (q (ReplayFast.packedGroup 6 0xc4c0ba83d50ed602fc03a816b00ee1db44d8832b059631144d642cf8ada16bc2f981f318c213ac106833713610ab613e804707fa02f40718b8d10d109f6103827c85372dac5c082a1079a306213ec27d01b626ec46b89bd07ca166c04b82a10d26020c5d2895f0462185c06285d916be26dc03a84d104ea26c2140c3b7179909f605e83fd0406038a138c407080a0eac1f288e683db2e9404181ed01362cdc1aa885483db21dc43c884b0b36074e1188b5e839f28bc22d8a48834316cc272807a80fb006c00f826d00fa0c3a0cfc097018902e61d58d7e80f70fdc165833100c736242ad4047827a035405c803d00f6011c1d48327039e15dc04f81d310be0f8c20186930d2a1a5c34f808316a21a4433b866b10b202ec1098b9101860e041c188491b0601dc0d0825110ce21844208329033e218c156806310b9074e2bb85a30bda178426884eb10be0f8c20186930cfa21246cf8860833f0b440cf41cf9ad6215a09ec0b900f600f4023822f07fa02f407181cf064e15dc09e81d311b6231c46a83e3043a02ec31a834283a7025c0e881d319a21a4c34f80830cd62e446d241d3933a27344b180bb0d9104f62d183a90bda284c2f085e309a2083409e82cf133a2fec46d413d87c6100c34980830cfa04f414d88c6827b025c09e80c5133e01dc4ae41cf817235ac6b78047075226241f184030d3e19ac3db40b9845e189c193822f008e26644d788d707a2334203dc0b901aa01ec43640b980f60c9c13e804707520a044e983e308061a7c335824d07520f8c2018693010623ec04b8b9112f101ee193827d008e074c06a81cf008e09f419381d30ac20ea4110830b00f6035405c85810a6e34a413840b98172073e1f181ec817302e40e743c587c2272203dc27d044236e403d824c83a7345432888da80f709f4110830b0ac20c9c02383a9078a03541eb819f03a60f8c69c8403192a32cc34a8697133626841ea8b510cee01ea1ebc0b9012a027c2cb43c59a2a19441674327840e00f2185c3a90d7d073e0e7898900c62532167c1d111b50a060e888e884fb08bc313822f04fa235c4de876b012e0ea42b08ac5169109f61178a0e84e322a40e9c8a307c2325443e410781aa21aa038c0d511ad00f602383a903a6035401e8071020e09c448888f907c60a04201427193a209f46d4410780e200f40e980d5008e08bc473857907fa041c2d7845f181631ec30984eb020e16bc22f8c7b09a227446d486930cfa09c2142c21d018909c64b78d9f13b5041e68a89f880e300f40e980d5075235fc6cb869f0cd601c446a81d11ac62572038c3a91afe1a4c33e803d020e074c06a8047045e15e41fe82710b5e01c414288d3118e302c63d861309a213ac14dcd9f11b90a16117804703a6035401e827100e20ea46bf869f0cd6041c0e88d630b5e0ea46bf86930cfa15e41fe895b181631ec30984d109d60a1429b8d6916c625943118960850b07441d48d7f0d2e1a44349867d0b020dfc636896480e316bc1d48d7f0d3e19ac083857907fa01c46058c7b0c2613ac46d83a91afe1a4c041809712c608744e380c484e30ea46bf8693174a2b0c47483a91afe1a4c5d28ac30d3e19ac0e88d6312e101c6476897303a2358a01ec22f13760ea4117804700e21a4c04181d301aa00f45a588d7027a266201ec271075208bc02380710d2619f4041869703a603542bc83fd0b5e0a144d782cf0d220ea446b848b007a343c59f8984807b0d8c04b862f1aba02cc1f9877d130a159401e428584e216bc1d4822f008e01c4349867d0af20ff4142829b059f302c63d861309a213ac4af8d9f13610a6e4af822d13090a161178047135d09c61d4822f008e01c43498ba503a603546ad832683a7011c11783fd017a038c435885b075235fc34f866b1092087426581a110be2104031885d1a96310c43141a1839e36ca0cfcd2917ca1b0a0a4c1c90432094203dc775055901c66bf840307c628aa023c07100f6052406a804703a6081c2bb8271033e06840eb83d71676352446f41a183420ea46a488e317de23620d0c2130535067e0cf81a084e3168c1d48bff0bda2f8429b85e3095a083446881d11b7a1b1c46388d5030e34fa023c14901aa01c41388046850307bc13ec693010635ca138cd971a92239a023c07b045e011c2d7820a834323540e88dae833f075c1384047829203540e9807b0aee01c411783a90af20ff402386131816178c106895d033e0f34201869f0cd6093c0bd89a4833f26a45ce88d4808f052406a807b03a608bc2bc83fd0342155c1058497068e15dc1fc8c0b047231ec29a851d0a2a2f7c17983d9059e2c4c10080f1033e32b413e8285078a1ac4011804707360c2c04541a1892e0d1c105835b07f2302c11c8c7b0a2a2c4c1798201050203c40d08cac87af0524038821301aa0a6e349869f010619ac09e8dc511c509c64d288d51336074414f414987de01ec0a485a303a602f41fe822f01c6027c2bb83f900e20ea41388b3b080e0c5c14d82cb07be0bbc1ad85cd109e0acc0bd88b485370a6c45a83b9864622aa14dc5a307f20d6c69483b907be172c14d839a84e301c4138821307ad0fbe0388271042601ec0a485a303a602f41fe822f01c6027c2bb83a917fe17b429b85e119aa23440e188ad0aa208ac1ebc69f0cd6093c171c173109109c60a4820710b1) (ReplayFast.packedGroup 6 0x21bc5d4888a83230f946c582cd080a1a4c5f3898482d727d44dc809313c22cec34989ef174a0cda049c30b1a5101ee1fe860f017a0bd443483c300f6024c04f857103be304c2c88447137605ac65481bd09ee12540c88b0109ae22ea0c8c133032105ae17a860f03c2020427b818f092a2af458082f715f5024e44888bb062221da03dc3e50b3607a423d8d0307a61754428404580c6041c023806301aa035c03d816b013e21a41e1857103be304c0498c810b22120c2438ca9037a043c02280b482d7018c06a886d00f6018c06b80d5008e05ac0d083c303da11e4110859b039e2cec22d41cf87ba0e7c1e841a182d606840e7869317ce264a0e7cb3b1afe200c4008a4f074e073a0d0c3631a5233c429b868304e105ae0f684be80f7018c06a807b10d501f606180c507aa0df203dc06301ae0ff430680d500f605ac24581df0ae2027c45683c3017a22cc1658331034201f45a184870986164c22984f889170c4c03180d707fa183403d816b01aa024c110859b09160e7c59d8d7b0d260e0c0418ba5018a176403a84d104ea2182245c2210b360f7422dcd7f06f20ddc1d385d70dc22e0445580c5059613921eec2210b361a4c0418ba506fa176445580c509a215f2189c06301ae189a0b5c06301aa21b403180d503d22122049c1df0ae2027c45683631a52337c29b826b08b6024c44486831165024e1f2847b0d0605ac20286930d2a2e4c2de8af3113901ee03180d701aa01ec2cc83dd03da0c4c245886d07ca132c5d48093186e0e9c272c0751156313444c44cb844221cc1cf8b3b1af61a4c1c18083174a03142ec807509a209d4265448b912611e61f2848b10de2ea43e787d1145e11e2189c06301aa035c0f684bf10d907b6694853710b61a0c436407b80c6035c1fe860d01aa0c4c03d81ed1166132e4558ba910e107b625f88b903da2cea25fc1e9109e2ea4425407b85960cc403d851505dd122e2458a2c83db07b4349448b9752280a23cca051936288a189c35b114e018c06b80d5062634a429b8d8b07ca11ec23c86830ff6271223dc9bd03d2257a189c9b10626277223cc69517260f945bb886c85fb01dc17e4469864635f222fc6d1049a0f54653866287df123c2ca43d781062e942ec85db07aa338a1e8c6830a6e08845ed839d0aba305c126439d8442198433486a7174a2dac65e837c85a307dc0df42cf889a156205fc67d010601dc05f83d315bd0ab62cd85be84e31f6451c845b146107a611882d082d70c7c55d88b881170d841af81a480c7022c05e83fd02d6091c0718047059e07a447188c7043a081c2d783f9055a09c403188dc84e3136c13842ad8e161344138839d11b909c6191807704e21a4c041867d171603120f4c09707560ab40f483d107ae0fbc10e817b0d4e093a1f7c96f0c3625b21ebc20713290f464f789f10c3626420f4c2ad0756025c1fc85af1afe1a4c34f80830cd60f440f483d718f60fbc10e834687df1d4c1ce896487af256c4c5821d06660b2c06283df00ea0e4418741e9875635fc34c86b7055a16bc19181e912b631ec2688d7c83d30eac04b81e887a316bc3cd896b1322087463d80c500ee275c1cec333059613b4277835485031abc140435587f216bc66c82ef05da113c3e642cf811602f41fe816b048e038c1678355040e239a1aacd5f012e1dac14d86e106aa081c4fc43558bb213441ce8bb909ae25bc4b285a906a90e764b589f104fa16a44eb835587ee018e19982cb00c50c462b5822109ae0c8c2ed86e116d62e046c28404859f022c05e83fd02d6091c07183e5059e23a447188c70c2e1b845b58b3b07fe237c0eb88d8859f357c1f2809705421a4c34f8083174a19ac167876b173a03141e98075062225c41a3c17b049d0c465dc85d90baa13441888964866f27dc30b896c859f0f941508693174a020c04b89f312d608842cd85d905a2031426889d700ea0c420f4c21d059d030659d8ba70c2d022e05e83fd02d6091c0718497008e022c2d78337068e07cc2f98c0b040e239c0f483e1018107a627383f90f4a278c1db81e8868f081c4fa4337866e16bc1fc8497048e0f9406088e50e16231c0f985f309ce13ac60588dd11a601dc04d80c501061a4c59d8d7f11be0e740f4c6af03d1030619b809707560a8435386930106031403a80c1068e17cc60582ad049e05cc4ad41e98be615b45b7858d091e07a21a3cca513b10cde10e821912da256c193c5f318150a1603b82848117081c0b580bd07fa091c0718497068e011c04588e90e16239c46588c705a20c9c46e42d18b362d7c13e86e106f22dac6bf408b892e0d1c04b808b13f21e944b782210ed609f419389da84fb09f45af408b8756025c24b83471afe1a4c04182d101161eac4b8821d018a01dc4ee832797960b2c0d08b43089e2f7a045c3ab1afe1a7c335869517261a4c5d2808307ca025c1108d9101150b461d58d7f0d26020c04b849705a21eac4b8845b043a0cdc4ee42d1875635fc3498ba50106025c110859b0bb20314268807504ea0b44189c281061714dc34142d192da2d7c4ec408b868e08842cd85d9018a16fc2688075095e149c04542ad8756071c65c427d8dc201dc615416b808e09f415680db1372235c0b5895e859f0c8c03b84db0a5603120b5c3ab012e081c4dd83e51afe1a4c34a869901062e4c35b82cf136e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad41098bc5010618f434986e30d8e1b0c36986d7101e2cec40346d78b42135c2ec46d3978a020c34986c70d8633dc3cc8b3b080e2014368c7ef0ffd1b260e68bfa8d8f09ac2a687a88d7f09ac406854d0ff91ad635f86b5042602ec5ce86c58f321b0e06e86f08d6b1ad439446c184221c9235ac6b50eee01fe11e801f0036029c03f46b581a61ad435fccdd0f511af628d87628d7707346bb46b589061e62359c5af0d5b0fd466c45a98ae21ab2065c5a9077101fe067807f01951ac61d1853f1b461b02357c3f5195d1ab61fa83bd19891aa62b883fb014e3312158c3a7056100ce21a82a900651a9e1de85f50b191a96266849d0992105c2278bcb09e91a365b5819086ef35fc1bb8bb485a7071c169468982f6016a296c187091e14b2222c5a3088919c62b881dd07dd195e2b8848f03ba165232acc971a75194604c856516da1b64620461b87ae2e821f7c3bd0c0a0fba2d3c0930b4d016e02d85d8807700ec65f460f834e06ea306c0bb01360c6c29d40ab803600840558cc48be30edc2ca4527845a11ea1edc56d0a4e2dca025c3f91962012c1ed8c728bcf013c583403380661af2231c08d08c5150e24086ad00ad0dae2bd88e4862332fc2ac831106d600ea297c08d0a5e150a01ec5b700790f5e11083d6814302841cd45df844214d22edc0bb0c7517562b68c048a2b0f8428a41ed839207b22d9c571037916963fd84e10d2619f45d28c5719fd165e2b68c608b2315b45b4457d84922dec5e24555843e1b7a2a4c09703a21b5a29ec3791afd001e05d8b9c8007001c00181ad0336104c084416595de05945734539808e02c229ac59b00b631221a1c211068514662fc820d18c212c226ac93504e624ea233c4671285134e3c887a080df01bc03f44b19aca12c44a38211125512c610782171259129e1fc8c0082af055c5694421882e108224dcc4b18751036206886888cf14fc49d42d5894e0c0c16a44159816051c09b85e087e714642934277805210d4154836504ee19c424041ff83fe2c4a07bc13501ed0f3e0ec8571037506ce20b84670ab2164a0cec3a7064a2b1c5a784d28293323c12740b7812e0ec40e883f3043215940a4819d15ee19843328669079e0f4c1ea80b70caa14f429c80830ca619d420a80c5036613542588165093514c661c8432809b0134087452b842e09245bd847a8a4f1a742d581f289070f941d58c8f0905146e0bd8211049d14561d48bd51a0d0e76330839d0c6a2e941bb8c548a0f071c5e945038ac207445cd41cf839e024c34944f997d21b1227bc22107ae169a274cb9305591396133868c899715b42f344c3904e21140288898897f112414540f3888200c40794495887203ca231c1ad08c5122e08a80f28907071c0f6447b80ee026c06242fb840e284a0dac077043a030c3ba82fa834706d40d144798a06141c59844638a6618cc62c84130335116e0808ae488a7263c4b4810112a10ffe57e857b16050f762d185ed072d0f4632080f280db01b40a543b987f633621bac363174e341a1b1c3a9080d0d1e1d881d10b0105b6080816c866f13ac2d181f286630ef4207431387861642188c55919a61552185c2471ae22ce20a3c4ab028d0c0635a86bb0cfa2dac202840707920dd417c42ff8b46174217bc35b06be1562169c21717790b3606280c307020e0c1e983d506022f8c2ee42b38b5e1782140c00f001a07ec0a58429034d09c610d805b05a507b6107824c83d315b42f98c8080fb088403e41e18a8a2ffa0e7c0bb0b423054203407d974a020c03e41a18c7214ac33f837505fd06461f2840482d70ea4523410d87ca340a02cc05d00b103066d082ec817f0a6418a409381762e9404185a119cd0116103804480f7088426b83d680c711ac5b8404580c6041c022804700c60354434856d0b5e0f94189807b013e08e463d81df1b6e13440df846b0182024c16584ed06aa0c5c20286990d6e35f2049c0c1008a16bc03d8c7b008e018c06a88690ada08e404f81df037e11ac2688db706260f941fc8cd9050202fc34c86b7012502fe2028b3b0771024e6be832310c101ee1898045008e018c06a80d700f621a42b685af07f202fc16588a706b60304049810d02d6177c0c88b3b1aaa0aca0c8c10d0d3e19ac1a3884882d7035c06a818f03022a02049c3e50126026c42b40c180c6035403d8866817f0f9405f80c0821b08644ab40c187ca21d410c80c0817f02fc2028b3b07fe0c8c4558d8b112d02fe349884910ae026c05f8860818322bc43a8851013601dc06280830d262cec3fd88b51b16226a049c5af07f2322410688a707221a242ad8075062e2edc202407b808a16bc1fc8cd900c6035403d80930ada17cc6398c811816178c273820d0182215c04d8863108221241cf81c502ee29fa060cd290dde1aba049c06301aa011c434407b808a16bc03180d701aa02f403d856d0be631cc6408c0b09ce13ac086808110de2224426884300ee040455b407b80c6035c06a8047111d0116031804701aa035c022807b0682018a03dc07b02d621ac1e183fd0c1e024c2b881df0b2214dc34183c307fa183c049857103be164460984470322223444580c11099064604f88ad06b6337c135888907ee229c231829681270644110809303422ea442b41a18b360f9443988b5115615ac61b86a900ea0cb444c41918322) (ReplayFast.packedGroup 6 0x2e2429b853f0692218a153c26b04de0f7417582a70e090df63c0816b00ca1e340b2817707fa038a0bbc26b092e33a415e80cf008e1c1c39a83a914be1b0434f866b0d26020c0e88bc504a21c8c0bb8724854f0dd418d878880cb059403282a702c908ae0b2822b00ca0a9e06c8ce90df901963cc80dd00c908ae0b581650f021e34115877704d609bc153837d06361b9c37d848305d61c0a1bec20f03920ea45d88406869b1c7c66e872086930ed41b642a7839215941d4826b00260084136801f0036125c1a681ed0cca19a43488b6b0b062cec52f847111621fc2134c1c9049908ae0b581650f0209ac66f8ce90de607b43348b6b04550196135801304da006c1dd8269069201920b5c09d168105963c0809d0f1a176c33b82a702d6059440587e9074e0df45f7416582ca15743c085db0cee0a9c0b285b90f1a02740b583a90646101c3c6809d02d61a4c5d28d070e1a074414f861482d71f9c4088809063e0dd434541658bb61e7433b85db02d615041a88781054e134c04e8d470f1a154c0b284db0ebe09ac23b8b1b0ec209cc3b14165813a15041a88d4702ca11dc1ab8b2282cb15041a887e50fc61f7c61286930cfa1e3466481ef0856007c212801b02961d7c27a8211063a05945888733047a04422a9c54106a21e34135842b084a13c43088b27163a135c2e1416b8f02176c33b82a709a602746a3878d085610940b587e30ffe11dc34b84f10c22154c403469799ba0a9a0b5c2a70f02176c33b84d30f1a05ac3f287e7064630943498ba51a0e185666e87ec82d719dc3c085db054e134c0b5878d0b720f8418f84010d262e9468386150d17337440a461588ee0bc42578d008b730a9c33b809d0bb6351c30a8cdd08561094404878d101e13c4308855389ae2cb2269c09d0f1a202c4088803064630941bec693174a0df466e8818854f02743d0842f083a19dc04e87810bb6184c15385531a8e134c30a880d19ea1ff2269c42f083a19dc3c6809d0f02176c30982a70b72154c6a3868b0fd611dc2698b2e8d171e3404e87810bb619dc15385b9064605ac1f284010d2a1a7c5c9866b177e14fc35e45b98fce204440488130ffe0c7c612853f1b461a52153c79d013a1e34345880b0fd2205c19182a707ca1a545c985b88d171a2c04e8cf10e191a2e0e88799053e1e1233bc78101ba034c06c809d0ced176e36185da8cef1b9c3808d490dd1176e3c287990cee1e341f182c7063e1e0404e86f10bb61a2c067873c8d1702ec0da87688bb7033c1d38a5f0d262e94683867d19f601d434f866b0a721d0c0f687770bb61ca233bc7990cee1e3418f83a70f02101c34f866b06861baa33bc4970f1118de1088d2480cb019415d40c78176031a30ec3b319dd09a6135826d07760d2413445db847a2fd22ebc7ff05621f8a04ec09d0de11716135826f19d516d61ab8c748a4b1a4c52f44df87d60f9c35f409d813a036c3c0422784d6004c010801f00361cdc2a6873e813b089c04e870c891f15b467c409d81b20272157c5f50c0a205204ec799013a0abc394437d842a1b5a157c78d013a0abc1be83c3048e07bc135835d04da123c3d6856d1746129c04a8b910c72020c33f86931676137c2da84050a9a346c36f44df84d60f241f18cdf100a218c3f98c7519e6134467f87e2891f084c3c6809d055e0df40e78c950646137c1f0848e86fb167c1f2837d0e52084c05d8b8f0f590df65d180950e520f942cf821301762e442ed86370cba2e4c6ca81f4855f0274113878d0e0e0abc1f285250ff60df420245258176084c3498083018601dc38442af844e027438382130f1a09ac38f85250a9a073c38a8721073e15b42f585a305fa1c2204ec227055e0274386437d8e220c5c1918cab0e350abe0f7842b085e0df4157455d84d6337a157c1ef085610bc2ae82ae8b6b1e343fd87eb080a0c5c19184df19ae22ea2aec2270f1a09ac2a680cd0e421c542d082150a4a30943498ba516be1c22292c78d0646137c38d409d813a2e8a26fc78d063e0c5c3f78cab0fd5123e13587ff0a9a204a132c3491955089e35a878d044e123c3d682150b3e137c1328097017609f45ce876484cb167c10a8739075609946bf44df86ba089c2db81ef0d6a0fd457c44dd877a181434d448f885e1ad40f7842b044e0df62db82ae85630d3465542278d6a07bc215842f0d8e089c3a082af8b6a0ee2113c6c7044e1ca2132c693174a2d7c392422784d6153436982150b421e340698cf704ca1b8c34f8b5f044e1b5c15782b10f6a1f941df86a8856309ac2a68b3b0da2101a157c26b0a9a034c67b878d055e0c7c20342af81a61d92132c61d0f1a09ac2a686d3042a16842ae86d904ca1f8c59d8693174a2d7c3af426584d615343c680d319ee0ee410a85a10af2099418f84070d261a5c5d286770bb22d7c2eb86d706fa134426f84dd0ace0ac437287670bfa0abc02887450dd607740c3848f1926171429242af851e0c7c15742b184d615340698cf7063e101c3498ba5044e1c62157c2b101660abc21b81cd0d151c6606786f28db3034c3cc455d8c3a09ac2a680d319ee0efc354879904d6153410a85a10f1a157436c86e116d62cec20386df86461ffa36cc2270dae26422aec3bf04d609b42fe87ef091a101c15f8693009e2e942eb837d0aba02cc0e18baa8da71ad43d646c78f1a)) (q (ReplayFast.packedGroup 6 0x962061c5f10ab102ae05d83e51b85015e0578056813b2b345814087955a1a8459240858b4617b42f2407b86460c04234406980ee0874061406580f6019403480df010901ee043807b0fa6037437b407b810e1e6406c80dd02d61ab42d780690af2027430e816b00ca01a437383f503a201ec5aa8704813b081c0b5408780ca011c0344085845e036c37e4065810a01943cc408581a61ca203dc8630a7e0a9a032c72900ca1dec04283fb195e01a42bc8cef076a01ec04380cf0e09021e1fd8caf00d21e342b0808707ca04642d280cf0df1021e215842f084a10743f587a3023902160658085019e1c0a042c17707721664034853f171101ee2d783b880d301a4043872880d301a43c080df00f501a603d806500d2037437a4069813a1e8403d80850f1a01a427e80ab0f5901a61fa8ccf04d6004c00d82af18161c8440a84dd04ca19c43fc87ed0e9e01a418c80510e0a0d3c62985c315290276110807b0f4202142d4809500ca1e3404e86f50d5e1c0c2cd827d0dd5027606e807a810b01ec042809c815701ec3d0842b084a15b42fa84f50565027606e86f2810b1d5c00d84250222007c04380850432091c3d0807b077a0fd4032878d085610bc0108077013a06a411f814b157e2ad455c81ad0202059c56087491592079c27d856d015502763c680770432091c03d86b300361094088801f010e021403d842b09f609145648ab502ce1ab41618ab880f701ec3cc408780f61b6203fc3ab05a62ebc259407b8de2033c378809d0f4201fc0c8807b0ec21e343fb832300ca1f0426d82bb06ae1fe403b856d1aa632243d8820d044d01ee3d0809d0de201fc0c880650f1a0f8c18d808700f61014349867d063a1d6203dc7a1013a1bc403f808700f606445c6856d0f1a0d5c644820d0409089e0d0847a840b0c6c1f184050d261a7c33e866b063a37143ae408780f61e3418d83e3032201943e28b8d0fae1014349808306ae1d9c6a980771b76264203dc78d0636064403d881505761d9a03dc78d0322021c18d83e3080a1a4c33e831d040a01ec3b7420586360f8c20286930cfa0c743ae408788561094278878d06360f8c0c88087080a1a4c33e831d0edd021e217841d085610943c6831b0506135c1a483fd0f1a0c6c135826d0c020c045908b27010e0d4455883bf05be28d415f419180ca1e3421584250e6a1cbc39d8191171a13c43a1828309ae1d043008a91195d064601080130036007c0c8872b0e761cd43c682270e86081426d8724844f1cec18d8283045508160c8878d0e6a1cec1fc856d0b6a0b3418d826b04da370418087330a120efc23880ab00be0afa0c8c42b084a1cec3c6873500ca1cbc0c8873109ea0c6c6a987430506135c1138c250d2619f4636837f0aaa1c920c8c73b0f1a01943978b8d0e860a0c102874080ff1bc404e87a100ca1e3415887e103220bc403f872f067e0bac3a1407f8f1a01943d0809d0de20ac43f0819105fa0cfc158834d0ff21fb43d386930cfa01fc67d434d85761d5a17ec2b10f821efc1d38a5f0d2619f467d80770eb10bc6158834d06ea0df41d38dc105e20bf21bec2b1067e1fb415d875e86eb0ac41ba419185621f84032878d09a20d340c883758e6a37043994191856206443ef83a70fc21e34215842505fa174c27d42fd8ff215b42d787610be60bf21b1c7a707ae1a4a0c8c2b10fc21e3426882b106c609ac2a68cdf07c60644349867d0c461e120c8cc2f03221c7a1b1c4fd06c619f43498a5f184a0e9c2eb436389a20ac43118d9f0ebd0d363e087bf06970e9c311867d0a490d2615d811c867f15b42f982b285e30aec3b042eb89c21c92166c735096a1d0215dc07709c208c40d082cc854f32bc381428387c632d204ec6f1013a05ae032877a813b033c04e878d04d609bc06d849705e212bc1768045062e1d0c398873b09ae0c040b5850c845715ac398873b044e086c26b8283184905ae0bd872482cb15b42f98c62813b16bc66d406580ca05aa03fc0770edd019603f80650f3101fe023807e80cb037c032407f8e520344032c07f00ca05ac0b28781013a08ac1538739019e1bf2153c34b01a61ba2115c26b04da02c411583bb06961bec19f80d90576179c373422b8dfa17143fa4119819e1baa03fc06502d605943c0878d075201fc153822b0232033420386930dd2020c63486f2823308ac1d48119080d0a9e03f816b07521e0403281650f1a011c2e282a702320d8c52f83230fed04661358693174a341c08c8b7505d504663498ba51a0e1a545c983e102320d341a487bb19ba1ee21a4c1d1041e2eca175c7b30e2a201c66e848310090a9e066872880ff01940b581650f021e3403f83c119c2035411583750e0901fe15386e702d60ea43c0878d00ca08ac203869301060dd40e88bc500fd08ae19186fe80ff08ac032807f102a3374409407f82d60ea43c0878d0646101c34f866b05d61c943c0816b07521e3419184070d3e19ac175807f0edd0a9e115816b07521e0403281650f1a011c15381d10b8a033c39d873509661a7c335872505d708445de42a78e360d341918374845705ac0b2803d0b3e09ac5c485370a7e0d2439b8177819e218a032c16b02ca1e043c6835d04da08ac0328177054e0f04253826b19be218c28a8704854f1e343c0816502d608ac032817704d60df415387030b3e) (ReplayFast.packedGroup 6 0x49e2b281cb1a4d049610d83ab049a141c1e58c8e818313640bd84f680bf017c060406f96d602e2024c04907220f7c121806e824701941fb8cd8824328f427c411584de045208fc26d04de0c34032411787ce096208ac26d00ca0cf418740a38506028a084cb570211043e5b2858e821300ec1b64105821203cc0db84cf020904262b8858f0b2a133c1c783ce820b15c41cc81be820705340ac8aa681fb03f456d40a38146040c0af815682072a740aa8aa281fb2bb40a98aaa81f32bfc07bc15f155503d65508adb029e2b5a079c12d16c903a60b784a902b6056455740e784be097457f403980722e12072c56d0bc503262b28d1081830f0461440b38a8a0152054c5af0401028e1418ad915d6054c554408d87d2166c0e885610a7e306c1d1408b849e19843348089974a2dac1bb4067843e14d202bc0bb042618d41264055877e15b42f98c22809f078c242858e8087300c05940418446089449740398b5616bc2bb80a30f7a11ac08780170152183a01ac5ab0b5a2eec0c24033876e00cc2a7858c80671124223836c801f003c0334031842225ba016cc5d0b7d00ae10888488053360c42440278766098a005c0c109990026014852e800b173c61d400386be0d74230400180060004532800514d2296c2288026800700045328003006e18a2001c00114ca0024536800302762d92001ca75000229941c8838716ae0afc015800314f6002c531402b94b60014534802782ba29da005ca59000229940048a6d16ae29c4154800514d204941ad8365006625643378041025614cc5118a6702e6039a004c00114ca2d5c52c800914ea070c53180af070e0e5405a839114e20afc15488d8801329640008a6514c6296c004812d00022d94532400994ce00fc013800514d2048c0e180af00a61884004846314d500261af836107260e540d382d1034900160008a650012191c0028a59000229940048a630052044c09481350272299c5368a75007e11740058a710552015c3108533021206ac0d680fd14d5002e0008b5714c9002653d800114ca0024536800b14ea112c07b400b94c60004532800914da04d407c8a7106ca002c1ad80d510c5002e1c88387000a11c415f8a5914e20aa41ec835b0986022452d8a7305da0b6c5224009800a29645318029000229941ad8395070e070c05780b50012044c094813914ce29d401f845d086a15ec13b8a7108ae0a742a14009800a2964057800114ca0d6c07c8a7106ca231408d812714ce002c53a4005800203d45324001805a00d4000818f14fa00d4290802a800303740008a7d0b9a00aa000c02b000229b401a802d14fa00c453a85210c2613342bc803905ae00145388009009e19cc3218042809f09e4531400594fa00d42908039099a00140008a6d005a013c0048441089e0ba42648a73093a29e4280847d07a21aaa027c45d08b2299c53c812f0a3a0632021c0f314c500e6016803502260632018c58b0a4500b601a800104c229b2004c02b006a002453d800114da00ac1ad8a7d0b12172424d402b94ee057c52d40098a4229f2000c0350012296453180310002299c1ad8c77026229e40168a750872048424a84590c8a197c01c800314ee13fc23e85790056155a01cca7503860e4c1c38a7b0b2615ec4a9402d8262328a004ca630002299c0e18395070e013c08f80af016a230c004802d026600d6534815914b500b653d81c307260e1c53a859306d5002652d8003001100ae2e58a7c8013057c53b40038b9e09f2000c11506b600ac32186250002110c21c8a7114ea0adc52d8a59005a00fc02980af14c5000608a8001005618fc29986330c8600e4538803501ca099c12b8a6300aa03fc0e18393072a06f453581ad00060234074800903de010c0648a6080ab0d7c1b081f7034d00e601c86450cbe000408a835b00aa022c52c82b7056a30f453a8c8305160ba422e8a7b082e106453b857b08fa29f427e84ff16ce29e202aca5b005a045402a803980722964045ca63007e045a02aca730c8a197c321862507b20d6c02a8a7508ba022c14e864f050d022e23f848109fa1414280857b14fa29dc53c8a7b0b961134326405586b60adc25f8a59053a00fc02a402b80560d6c045400186b60004045c43d088210e453b8a7b14ea296c0ac8a690a3e173c24d858714f9000600086490c8200ae24580058062298a000ca6f035e04541ad80050c6618fc0008c33021229d4208848b006a00ac53882b714b1000608a835b000200fc245849514b2110c53a82b714e1001653781af022a00140828161032e29a2002ca6f035e0e4c0e1839501fe06fc08a8413011629ac0cd8199000a040c0b0821114d209744c2408b8726070c1ca80ff037e022a0cbc25d14de06bc1c981c3072a03fc0df811506be0d840828109000a0abc53781af0726070c1ca80ff037e065c1088984855f069453542a7870e0e2208bc117005602bc65d848a85070a0c0ac815d029e2b52141c151153e0534552415182a2056c54d427d889a0bda132c35b07bd09661d08bec80fb01f43494251808e24ca121c3f707220c1c1ef422f84a22de42ec422b847e3474121422786763042102cced00c9079e110839c839f084c0e741e18aee10520d4ccd503c106461f184de82d715b435341678bda1b2a0a5c4f300c9047664c806482330e9c5f740cb80c2))) (q (q (ReplayFast.packedGroup 6 0x21c414804301a620740c08080810f009c26e808710ce0ba404b820700860cc41978b4d10ba218442c80c71091021e013808709ba023443582c30ada010c1de8331065e034c18b84dd169a20d44188837051e20e4157882d0422136c0dd408d8086034c26e8597041a21ac433882f012e05ea043c02700861374198832f10d6034c43681fb10cd0206040818f104a2af2013c82110d20234013820701a6010c5a68087050611140c08d4d057e063c57e408783a2168c1728043169a0d1434d84c517fe0e341798537168a115c106808701d209f41268b5b07061994317846f05562172013c0d3011a010c5a6802701220bb44318869074a353429f81d107d220d441881bd0b3e058c36a81b90d0a0aa41b3409183ee22f2013c0431816009c2ab840d05d50236069808d040e0244141818102ae074410b428393de20e46a4887e8123081c0218b4d068a131462982f3056a21b422b82830122055a046c2f105f60be4178886305ae21a46a4808d11090b5e16b883a85f7009c4318869011a21b2178c2f111790be61728c8d1ad9009e17285b1004d0bb617285ab004d0b9602183f518a60ecc13282e506dd0bae0f5830b161906ee12786610cce19f435b82f90a1e0f2423881ba85d3034c4174163876207440b186b10daa0e0c31842df90be0aee058882e8087037412f804310b506e60dc82de852f159461041b596f60a120bdc4b70302371431d83cd0c5500b604b817b07d6087401683d50c75055e44081e11075019e11082ba8087037406c882105d2034c021886910b23524417404380ce055c17482eb05da034c2db81b510d21bb4417886103a2060425b82530086199c43186b703ae0a5c42e42ed81a60bb217bc99d1a9224da176c869105e14e442f42eb80ce219a174c2e90bea21b20dac3f5065e0b2c61382ed001609ac21681b485d3037406980d905d10ade25a82b685d3019c0ab828b90ce20bc4108221030212dc04b824f0c76198c1e684e883f7166c41788610442135c0fd418b97260ada0abc0d90316019c14585ff0bde081c4f789f7134e16840ab896c8517034c0c5828b0bea27d2145c28b13f2037406041b58596309c17682b30842002c22781b5093a0b6e1c8855a818320f406088528517019c4f8421790da216410a8c8a83ef0a2c41e418b831617bc6a8418b8af2091c033860b031615e4123860b11d2034c10382f683c3025c0fb418b840e034c2f481d117e202440c080dd10fd02460e88bf10a9224c2033c605012218244dc80910bf218244de80d901ba034c048860905d2019c04886091265019e04880670c1217e4302860307ea102c4dd81e103160d6c10b82631a1207fc2d882e70145062e6ac82ea81230244302818a851720ac6a488828123036406982da80870744316809107d214fc1d8825300860a2c33186650ac6157c5a88b930d220d9c16f8d2d0afe10dc154859d09c90bde244894485b70bdc06e85f90c060b6c43681d101ba166c0998503044220b216dc8e901ba207416d8173103d0bde2fc860301ba20ac178c1d1107a22fc177c0971aad0bae5e8859b0db62e4c16f89b285d30ff449980b1135d062e06e886880cf18240c5818700ce216a16fc3e90db9019e0c5818702de17e4302860301a621a406c806705b621b2033c82d107e019c41e40438762074404b804285b71524110853510550b5e41f808d1079078644888931066208c351887a83170374304818a825f0cfc09740a187f6028200ac1e10029030e2c78c730ada16ac06142d58d1e12ca169c51718cd0af615e83291a550af6452832b1129050647081c7131d018603082bd09220502168cb51022d0b36067886480db12ac03642c3812e216401481f7817607da15fc835107611dc41c41b98a7e06e215dc21510610ade1f582ac856b12b417742b3883610a426442af905a05ec41c41db9abe076c4a2414b82e625a203cc06500f204540a5429d90d60f7443342978642353a145c6b90b0106f64188163107901a60348077037a18e2143c1730a5509f61268b59068d02ae10980aa84f30f6416a415d88ce25020a8c15d02a109de06d8a1284df036c17d41538b5e054a133c4e709c613ac032843284c331d427184e7066e01945c142598762194205bcd49016d06ce21181b2848717cc1ed42398be6175208dc11b08c5089622a831084470eb42c041bd8cfe06f210dc1c9125d085e5ab8d08840316bc61683091aa507ee0c0805a837b0b1c0de41f989a214a2095c26d04de04aa0fbc2130c7507be032833d023d078e1db854f090e16320edc21f125106f618c8c3e809b077c1db835b013e15b41fc8239037e013402e81da80930fec02441bb9b0e14dc2c641b789d607ca024c571009106d614b8530835f07344ef41ad865635f209ac4b50269069e10e81730291069611085a6833707e40fd81ba809301246164199809a06f20cbc857170e20ba092c1c7024901361cd846d0099061610b8970827f03b4075813e82c305ec0a4415b89b2087c2cd868882af136410f868882ab0b1c18d81b482a708ec100414d972a35fa0a3c9c30a96174209dc2c700ee1a041c08c5e827305ec194850e826b0ca4286402d82f612d401641338ac2087c6ba404980920e6a098c61f0cf100d601a8574825f051c639412d83be15c4189412b862a0192094c68d0da9) (ReplayFast.packedGroup 6 0x4403c87ab00461c9c0e78c9506520c8c19583e10dde1e1c3c587831b4e1e3a06ec0c7014e15c445681dd0e8e1d4c0bc84d9045d031e066870b01da03c40e181c70ee6029c2d94091840e1de2008c01101221c9c062c0cf0ddd0246023807880231e7c0098431085a109c20f8c7509ea0bd40088207024100463a9805906e231d4213842d09ea17ac07780eb002205cc0a28aed031e06342498c7f02160244578407d8aee03b4078823d014e070203cc79501ba1bba02cc0db0ddd008e0108d6713cd008643380231a4226dc4b580cf127e05cc69089b7004207844d2402190ce008406d89b68043219c01183ab00b20f940104059840e27c2011c0d511c500860d3896a803f1984334808316d614f4062401b9a52362c29b82231381002604c81cb0011004e36280590026008400f801b0de2011c067802280cf0974063405980b21e82032c2d502690166088878100ca01643ce40658eae1bc409d86c50f120034378819100ca0e9c03380cf0e510196194800d0322101434c86b70f0a1bc403283bf0672051c09884d108e204e202cc065044e0404070807d00b21bc43ab811500ea047403c813b02221f4c39887cb046206441928ccb033d044606d86f082030164378811d01b61f72070c0590de2040438b80e10fa5040603e805900ca1bc43ab811d00f20cf41fb826b027604046678cdf01c209143d787cb15120c94587822d0e610406378805901b61c3a03ec0590de20ac406d87c880b31bc40f784d1023a01e4158826b00b21f9439987ed00fa186c3888cdf0fc50166378811d023e016406a872080b3047c12386f10eae087c02c811103de134408e807902760402088c247023e01943788757043e01641d381ef09a2047403c83f703220c941b1891b0e0e15ac667872c820309ac389873519be186c4e4405987e20194378875703de134408e8079067a0fdc1358021003e109400d87170e72333c66f813b02c61ed40b08111048a1ff43fa809b0bba0d6413983a10dc22b8c587867502020a8c02c8a92823f1bc43ab811500ea07bc268811d00f20ebc08f821f02561ce40cf863d0dc617640b1c59b0b42203410287c282571bc43ab821f03de134408e80790026008400f801b00fa04ec39a819108061a4c5d285d90b36168439f82050e5d047e3788757022a01d408e8079101e1d0c09d821d033e1fe40418191064a1d6a03ec3ab04420a6c3b586e10bb2134408f812b062e01d403e8406818f097c06341618f6a15ac407415f8432117a0aecbb11afd055e046824c80af0f9402b415593ee02344a0414d912e075c45040238e4e1ca4011414780ca0ce408f413b84d62f2c0324137857a2192094c12910b104c6136826b057104be1f183c48253065c4364127927a36d44f44123808e2302081c103056d003e5b0800f016904863bc8c91133d005e29b8050801f005c007410586b6229a081c329025103f60b8816c81f302640934061830e018207bc1cb052d0126053804881eb076408240e987c6055201cc2350071037e2b781b281b30fec10040d38bda173c26084bd0241009e2f685a3004d0236110808c80130a446208b3b0011031e25480e901ee039a060c0a5081202c607480f90951029607e810301e9022636780890da90246553815f15ad023633081e701062e941e683cb19c9021e14d8669049d02161e683cb0c6d01a60e3874c80cf08740b0405187ca0532021c5f3026e04ba019cc250d1e1db2016c4bb07d61702006c0df17ee003406c85e8804f08ac042400d801a019c01385a3008600cc028802d077a15b419880dd18ea051c1a982d309da13bc09185d10dde2e0a016c027040e014406983fd01ba219c0c0802c80a3081c033802701a603741c5885f105e218442e8859017601a44244033801a081c033802701a6168c02183fd01ba0eec6038335081e219c18b8181005a15b442f82e910c2216405d813b109100b60468937139e0dec4ce400d81ba216c6a88027001a034c06e80d91042219c417885f005a2122006c0dd10b6019c1c58065008619b4006856d004e01440198d6d0512151c0088bc31a610146021806701ba0cc4336802701a6217c42e80d910c60e2c032856d077a1bbc02883f30cae0fbc0b58519038614dc060824c801b003406e8086801b010c033802707ea0d6c62983b304c6108c21485730b5617841ef830304f200346828d0a810f010c03380d9004e0ff404381eb01a6216c434885f0616155c058815d1619021e06c83fd1816034c043808d857621a2043c9cf135e0bdc46d4081842615f2033c0df01ba21b4046820701a60364043885b01020dc443183e717d60c5c1de804307ea019c04888670972060412786630cce19ec35b851108e202941208a8d159e2c5c2e785c716320b1417040a58ae216342ca85cf03ba064c57f409186e2218c5f58c070676024441083e706b20e941f8882f10c2217442c8857014a02ec163828f0b4215ac1c2409197d6301c19d867100a32084417886110ba210404b8273039a014404840c185a2198a046c08d01b22082048c3af0262241a046c087011a216c43680d3015a0a2c06088ba811b21b442d808101a621ac2cd850710ae20bc3388221012e21040e682dc810f009c42f408181ba21a4069802707fa037416f402781b2037406f885b0086009c19884dd065e)) (q (ReplayFast.packedGroup 6 0x60078177001e0004016c203002b033c42d4001801e2cec34f866b002a00042b8869f0cd6005460e81fd048e1a545c98c2d001a081c06780cd104221ac42f81af198634b4420859b0a6e21b45b4884918ca0c9c06c82bd02e60c140c78a82802b070c0ee825302fa033c420400196761a4c33e8c2d00ea15c460e81fd040e00040678387077e0a9c453885d058a2cd443040018ae230740fe80a7046e06fc0cd824707c20e7c00880df019e21ac424804902e60f64000814902d2087c4368c65064e008c0c784b700662a1418b849d06a9003e01a8014800715dc1fc809f002207a41e181df00d617cc63c84e3025a2eac001800f03310056417802d12861194499800d127a230405c86990d6e1a7c33586951726005405089410ae20f9401f80230d76249c0ee820b096e371415685bb041a251429b8c890b2213440d68934807f00b44a184651266003449e88c101721a545c98693174a02844a083e5002a082c19389450b360ab466184af126e366c49c892903b62d7a016c209005a24cc1038931007e1a7c3358343125100fe006893d12660eac1038b3b0806101c49d83cb07c624dc01f89450c32140c1b88940807f081c006893d1786075c49a8119063e20bc0118d3712710056006893d07da24bc01a88c10756119449981c7024a251400a80411286081c01f84b10cc219943348bb30d2218bc5b5893b08060dc40eb83c7013a2502020c92f001a24f401a88c108ca24cc0928945038e16dc05c820b01421a7c4a0866b049a094c10681810b2e17cc011403f802a24cc4978011040e24c425881ed1b8a25040d48022805b00d44604015805a080c00a402d926e2f0c020803f0976250c10385ed091e00b2020c92f0046003449e8933105e24a403f80d5118100fe4998bc3126e24bc01f856d0be603940db81f319f2083449c892909a2081c0b98943008207140e3892703d22302020cbf9049614dc33080550cfa188c49a403f801a24f44a0802d014200d606a882e805b24cc4a0821b001a24f41b48bc3126e0f8c00882070bda346c02c85d1105e14dc1378ccd16fd0056498800d127a24dc1f18011002a08244a1802d12820ea40ce8ac7126a1b545b58401199a20bc0c4805c805b24c410489430b3e0054006893d126e0f8c2b68929008205140318695015214dc01686d50d0a00d449d8117126a096c64e40358ada17ec00881e30a8e00d4133803f04aa030a054c015126e003449e805503ca24d44608325185d018e2cf84bb001a24f41f280110cba19ec5c981f503e200b41e981950a6e018c02a83b7126a135463e40a1814204f44a140a18246028409e8932814304f46c6869f0cd6074412981731251027612c8934807b080c006803d137226d442d80cf04a100f6103800d02e625bc424896d12d2033c01e8928812b05d40c0895e8123081c10188d7137626f449983e5008a0a844d786950976062a047c00d028226d2044cc1303be027c09683c30b9e035405a80fb031e02c2005cd9b06660b2c044849f001502266cd8333114e1a9416d408580760412009c01301a501f600980a0809f004c0274079802602ca01ac013006901ae009824280c7004c11c405d802601aa02cc013183d015e0098c9080a7004c2a8403f80261a7201dc013179d00de1ad82e7098d00be00689a3126226a44ae88d5130608b45ce40258786164a002c25f04ba0acc012828d000a0b3c1db84a300760292012c02504ba036c05284a3178e13242c7844f06e600dc017840d15c100de2c78af5013a0ffc4f0402f82b21034559402584ba10fc22884c9093e1284012874b07bd00960008a87029e297200cc01304be082412d82570022039426584a50b560894027810e802b082401182c100ae350c00c802f0c8e32fc089825b004a00dc029825f155e2c2c0a78af1007e2cac0a18479002a018a029c2090582039a017cd4300ae008c12f8209058200645ab8aff163e2abc599817f005e053c578825b161600fc595858f0af6023a01fc44b01f603cc3148a9715d22b44140803f015e2c14029811b0c41015e6a18066803305bc073401180b21dfc03c80570ef200443d580190e4e02ec64a810d07c21e943c78371008e1e7a00cc0570ef200443d5821500f2033438583ab00ba057400c87a480bb033438580c703a21e7a00cc07900ae1de400887ab042a09343348db916d61e7c59d83710f1d004600880570ef20d0c3a9401180ae1de400c87270426004200cc66916d6198432d80570ef201e4066870b0756100c04287528023004c03c866916d62cec3c786610106015c3bc801101760a6c5c88bc90c6a1c2c04a877307c60f946948cdf0aee1e1c3d2827b0031015e008807901de03c410387a5018a1c9c01e879f00ae1eac2d780a9036e1d4c106878b02e601dc00f824e80af03ac0778079040e1e940628727044202241f282ad02a2022a008c02300221de4070807900ba1c9c02b87ab020601143c3405d804600443bc80e101de03c40a987ab02b61d4a010c3e50041015e1f280ef01e202a4106802182f606041bc8148802300443d2859f004201e401180cd0e160eac2418d7f0ee61a4c03e8ba50f56341c10a80dd0f3d008600880790e4e024407080ab00ae05bc0e180210e16060c377874700ba04fa070c0110f4902461098079000e1e92008c091018a) (q (ReplayFast.packedGroup 6 0x240008371011226cc32a88d6800f00240098229000a00044dd80070c4e235a001c00900260004002895f045202f400889bb000e235c1e180d503d2000c025894b130a08fc22d40118ada004463a8167035201e426889b1135e0d2c4d64005800a181c00e804304ba0064052401d800a181c009825704ba036c06080bd003d0016104801d0042096c00240218032019a00ec209002602f406d801d000a097c0338257003f03d4094401d83b204a200bc0cf001d004e00780cf000211cc42d400980022664239800901ae2352004c3ab015a25740008999041226a41f280bd05421a4c34a8083172600244d58013130600bc29383d510b2267c2df84af0976366c4ce40138bee00440ec8d41007216642d585ad002e013a004cba5041226a42cd861703a608c41568023133e21642ec84af0c0e0cf40c481f880030094000800f0012004c1f2801d010e093c0a488c70cc6007c31a83a7172601d403b83d511b2330c46e832d11b500760098009004a00040078173118e001c14d876b12ba1b54661804512c5004e004801312de239c0128001001e05cc04340098026041c0128001001e008434f866b049a093c34a8b930d262e941f280ad001200a400e811302e625c43aa87510b361a0c5da85d9173e0ab42b485670932075421d8658804300040078b3b004e008434185371a5205cc4b340218682009c00ec025003a0004007802903d20082014c17302fa2522013c001001e35fc1d3837916760f94012801d0116093c31d866307aa2e4c2de85371a5227944df8055004300840114025803a004c000800f0432087410981db008225744ad856d064e354c01184d1030212dc03d8965004e00a446380251676259c0268848804b1a5434c8b930d6e16ec285853708e20092014c327004606046a984d1075601944b1800b1091009e000800f042608744ae801d0432256c0ed83270046060402081c303be094c463806f0cd10076009800913ea000400783e5003a0eac01340138002003c00482070026008c0c080290056278434389a68057081c000800f005608345fe8dbe805700a400980230302081c000800f048e093c3308669011a020c5b5829b1676237c4d089e518d217ac044898c80530dc400980230302081c000800f0012269c0f0802791ca03544344013840e000400780090022004c1b88029004e131402c81670059009e00980290bda0044103824700020bfc029802680530004103800900260dc44d38155007d004e0098029098a0a92014c001001e081c097802913420e7c0d3895c805304bc0048001001e081c0098029006232544e9886d00560c944e28493091a255402f86c911d100ae00980090002003c10385b7005600a44f280bb0a76025c06a88e8805309dc19b8868802700a401a85ed002500d6014812f0002081c00780351356267c4d0861b09c2257201ac0010b6e00ac00780bb192a18d41a189708053081c000800f0012131401480310bfa00d44d089e5034a073c0be831710c614b44a740358bfa00042db82070056003c1cf83e11676069c0a4869302de25c4049861b10b213446d6403193ee278464289a6805300040078009002206a44f0839f07c200760d3896c802700042db82070056003c004824700220fe42d180290aee34742f184e3003a00b413085d10026144c0d1858e805b269c4ec89cf12da02ec07440299a3615b44f089a713b2273c3068992800302f400080cf001221a40168247005205941b8820a805300b41b88023076e0fec1238011001a033c1b78bcd005214dc2a78547006e00d402b803b00e6014413f86cd026e0b240188049133901461db8bcd0a9e15b41ad807d05260a640428d0a807712b4132803b00da02fa01ac00d006a014201bc35b0b5e07fc01b8109031e028a028c85900920f944354049880a1a5434f8b930cd62efc28d896e80630f8c20286950d3e2e4c3358d17049e00c44d4403586561614191814c805b00b412380350b6e082a01fc34312d900d601f80bd000300240008034807f033c004886906e221aa016c207005a033c435402d805a02f42cd803f00020edc02e83ab188e014201fc009006b033c434402d819e21b2015c049001d002601f80cf00d2018c1d48859001200ac0ae4009805a21b406688210012215c031886b053a168c0c083970e9a172c4318b6300690026034885900c60264241820f0aca07b413e8bb30cc21994334853710c62d8c32986910c5e2dac42e81b1019211d4004406980c6081c023800f019a033c410886b01721a7c33582e304a500b6023800f019e00b4103806310d604cc424402d80c600b403480cd001e18640ab402d80c634545f8802d001d01a60318bf111a9018e0e8803f00bb0334067882080930874109804192de081c4ae403f808e003a01ac29f10b900060078001019e00d4068885a806b0334067802d109200d41cf83ab11bd00d6108817302920f84431402d819e2162000c00f000200d401680cd007e0104024817312b604944634049840e033401f804100920174066827111a5017601f804107c20e7c0928149043e256a024c8e7024a2652020c0cd11d2265c0e38185176500fe066823b0ada31842f980230302033c42b8069104100d64c68203040e03344d989e311be071c09280b913ca1a7c11d856d18c217cc3358d8f0045) (ReplayFast.packedGroup 5 0x800d00060b644704003800a008c000800d000e24f400189b50016263c10c80ad011e025c5fd89a3040e05ec4f5400580020034003893d000626d400580ad011e001410389a302960202002c001001a001c49e8003136a002c4c78219015a023c4f5800913da166c00240098006082c05680010016023c006898f136a001c49e80090b5e06dc4b4828713a9002e005800d0002000c0a589b4801700040068007127a025c00189b503c2268c10389eb001627b4110859b00b6093c0bd84d10cc2198c01180831726067c6618075139609d44ea828512d1002e0068001000626d4003893d03c2268c10389eb0012025c19380231a1a05ea004c001001a001c49e8003136a1e5c3c989e90012008c00788e11a92268c10389eb0c2606042ef80b713da302c4c74009800200344f48007127a000c4da800f11c2074400482ef13d90026000800d000626d44f48009131e002c00788e103a2001c49e809712d200444d1803d19fa09240da89d4802300040068003136a0744003893d02e60202007c001001a0b62005c001001a001c49e80031a1a26d2004c001001a27a4003893d000626d410c81c9001223841268001001a27a42b28003136a0724003893d0136198433280830d222e4459e89a3079a081c4f5815f024e006c6604009800200344f4800b000626d4003893d043206ac07b80ff001e1994317800908a5003e000800d13d2001c49e8003136a0864134400b8002003400189b50392001c49e82190ca62e5a004c001001a27a400189b50392001c49e8219049a000400689e9000606ac05681eb001205bc332869101f100260568001001a000c4da81c9000e24f410c82490cc2199432986910c5e03dc07f80e3030e03e2003c00d00020b32002c001001a000c4da8b9913d9000e11980018002001c42d80cf001e00040018005017a03540484005800600040038bc3000a033c0078047137206dc193833f1362257c4c284d100ee08b429386390342192c18f80fd135a252c1df80cb052a0182002c017000e0004001820713760f9400282a100e1001601180070006000410389bb012a257c25b8bc307ca1a4c34a869901062e4c35b85bf07aa30244c28d5309a2001409a876d136626bc19181051361001e1018002800b008c1cf89bb0066019419189af001626c2001c003000e21a406d8004800f00140238472800b00140078001002900160008003008e26e2001c0010012004c0028003000e26cc00089bd06e2327c4dd400787c200040028003137a004c64a80088007001400185eb0415000e0098001000a257c05e8003000e2ff411f80050026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19602 : (runProg 6 (evenMask 217) (s19602,get4 s19602 0) p19602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h64 h78 h80 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u80 (R u78 Z700 78) 80) 94)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u86 := (R u22 Z1095 22)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4682,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1518 u77 77),Z5663,(R Z1518 u77 77),(R Z1518 u77 77)⟩,(R Z2457 u16 16),Z3303⟩,⟨⟨(R Z350 u87 87),(R Z4856 u8 8),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1774,Z6462,Z1774,Z1774⟩,Z2652,Z3688⟩,⟨⟨Z941,Z5015,Z941,Z941⟩,⟨Z2022,(R Z7686 u64 64),Z2022,Z2022⟩,Z2846,(R Z4040 u8 8)⟩,⟨⟨(R u22 Z1216 22),(R Z5583 u87 87),(R u22 Z1216 22),(R u22 Z1216 22)⟩,(R u43 Z2223 43),(R Z3075 u64 64),(R (R Z4432 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4738 u8 8) u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1582,Z5754,Z1582,Z1582⟩,(R u113 Z2511 113),Z3351⟩,⟨⟨(R u107 Z551 107),(R Z4876 u8 8),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1843,(R (R Z6945 u64 64) u70 70),Z1843,Z1843⟩,(R u113 Z2713 113),Z3765⟩,⟨⟨Z1004,Z5046,Z1004,Z1004⟩,⟨Z2055,(R Z7831 u64 64),Z2055,Z2055⟩,Z2881,Z4120⟩,⟨⟨Z1293,(R (R Z5602 u26 26) u90 90),Z1293,Z1293⟩,(R u43 Z2244 43),(R u45 Z3121 45),(R (R Z4460 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4786 u8 8) u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1621,Z5785,Z1621,Z1621⟩,(R u49 Z2531 49),Z3489⟩,⟨⟨(R Z747 u16 16),(R (R Z4924 u26 26) u90 90),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1888,Z7129,Z1888,Z1888⟩,Z2771,Z3859⟩,⟨⟨Z1038,(R (R Z5244 u26 26) u90 90),Z1038,Z1038⟩,Z2087,Z2960,Z4248⟩,⟨⟨Z1412,(R (R Z5620 u26 26) u90 90),Z1412,Z1412⟩,(R u107 Z2277 107),(R Z3183 u30 30),Z4524⟩⟩,⟨⟨⟨Z186,(R (R (R Z4831 u8 8) u26 26) u90 90),Z186,Z186⟩,⟨(R u80 Z1668 80),Z6118,(R u80 Z1668 80),(R u80 Z1668 80)⟩,(R u113 Z2602 113),Z3614⟩,⟨⟨(R u80 Z820 80),(R (R Z4986 u26 26) u90 90),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1964,(R Z7488 u64 64),Z1964,Z1964⟩,Z2807,Z3885⟩,⟨⟨Z1153,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1153,Z1153⟩,(R u109 (R u107 Z2141 107) 109),(R u43 Z3005 43),(R Z4392 u87 87)⟩,⟨⟨Z1456,(R (R Z5640 u26 26) u90 90),Z1456,Z1456⟩,(R u45 Z2330 45),Z3258,Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 (R u78 Z1561 78) 94),Z5671,(R u94 (R u78 Z1561 78) 94),(R u94 (R u78 Z1561 78) 94)⟩,(R u80 Z2479 80),Z3310⟩,⟨⟨(R u80 Z399 80),(R Z4861 u8 8),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1780,(R Z6492 u64 64),Z1780,Z1780⟩,Z2666,Z3719⟩,⟨⟨Z960,Z5023,Z960,Z960⟩,⟨Z2038,(R Z7758 u64 64),Z2038,Z2038⟩,(R Z2861 u64 64),(R Z4068 u87 87)⟩,⟨⟨Z1247,(R (R Z5590 u26 26) u90 90),Z1247,Z1247⟩,(R u107 Z2227 107),Z3091,(R (R Z4440 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4747 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1586,Z5760,Z1586,Z1586⟩,(R u113 Z2515 113),Z3418⟩,⟨⟨(R u107 Z558 107),(R Z4882 u8 8),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1853,(R Z6978 u70 70),Z1853,Z1853⟩,(R u113 Z2720 113),Z3793⟩,⟨⟨Z1016,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1016,Z1016⟩,⟨Z2063,(R Z7842 u64 64),Z2063,Z2063⟩,Z2890,(R (R Z4204 u26 26) u90 90)⟩,⟨⟨Z1306,(R (R Z5606 u26 26) u90 90),Z1306,Z1306⟩,(R u43 Z2248 43),(R u109 Z3141 109),(R (R Z4464 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4813 u8 8) u26 26) u87 87) u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5804,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u113 Z2551 113),Z3500⟩,⟨⟨(R u80 Z758 80),(R Z4968 u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u45 Z1910 45),Z7149,(R u45 Z1910 45),(R u45 Z1910 45)⟩,(R Z2782 u86 86),Z3864⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5327 u26 26) u87 87) u90 90),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,Z2092,Z2978,Z4272⟩,⟨⟨Z1420,(R (R Z5626 u26 26) u90 90),Z1420,Z1420⟩,(R u45 Z2299 45),Z3195,Z4556⟩⟩,⟨⟨⟨Z191,(R (R (R Z4835 u8 8) u26 26) u90 90),Z191,Z191⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6402,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2613 113),Z3618⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4990 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1981,(R Z7563 u64 64),Z1981,Z1981⟩,Z2819,(R Z3984 u8 8)⟩,⟨⟨Z1163,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1163,Z1163⟩,Z2178,(R u43 Z3016 43),(R Z4412 u87 87)⟩,⟨⟨(R Z1460 u90 90),(R (R Z5644 u26 26) u90 90),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u45 Z2335 45),Z3263,Z4612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4712,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1574,Z5710,Z1574,Z1574⟩,(R u49 Z2490 49),Z3315⟩,⟨⟨Z474,(R Z4866 u8 8),Z474,Z474⟩,⟨Z1807,(R Z6708 u64 64),Z1807,Z1807⟩,Z2673,Z3756⟩,⟨⟨(R Z988 u87 87),Z5034,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2046,Z7805,Z2046,Z2046⟩,(R Z2866 u64 64),Z4088⟩,⟨⟨(R Z1252 u87 87),(R (R Z5594 u26 26) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u107 Z2232 107),Z3101,(R (R Z4448 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4773 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1592,Z5771,Z1592,Z1592⟩,(R u113 Z2519 113),Z3437⟩,⟨⟨(R Z588 u16 16),(R Z4887 u8 8),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1862,(R (R Z7035 u64 64) u70 70),Z1862,Z1862⟩,Z2736,Z3801⟩,⟨⟨Z1021,(R (R Z5236 u26 26) u90 90),Z1021,Z1021⟩,⟨Z2078,(R Z7850 u64 64),Z2078,Z2078⟩,(R u113 Z2924 113),Z4216⟩,⟨⟨Z1383,(R (R Z5610 u26 26) u90 90),Z1383,Z1383⟩,(R u43 Z2252 43),(R u109 Z3150 109),Z4484⟩⟩,⟨⟨⟨Z161,(R (R Z4822 u8 8) u87 87),Z161,Z161⟩,⟨(R (R Z1650 u16 16) u64 64),Z5852,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u113 Z2555 113),Z3559⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4978 u87 87),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u109 Z1930 109),(R (R Z7289 u64 64) u74 74),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2787,Z3874⟩,⟨⟨(R u22 Z1099 22),(R (R Z5347 u26 26) u90 90),(R u22 Z1099 22),(R u22 Z1099 22)⟩,Z2096,Z2989,(R (R (R Z4369 u26 26) u87 87) u90 90)⟩,⟨⟨Z1432,(R (R Z5630 u26 26) u90 90),Z1432,Z1432⟩,(R u45 Z2309 45),(R Z3205 u110 110),Z4568⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4842 u8 8),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1731,Z6422,Z1731,Z1731⟩,Z2628,Z3633⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5001,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z7629 u64 64),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,Z2834,(R (R (R Z4000 u8 8) u26 26) u90 90)⟩,⟨⟨(R u22 Z1202 22),(R (R (R Z5520 u26 26) u87 87) u90 90),(R u22 Z1202 22),(R u22 Z1202 22)⟩,(R (R Z2204 u74 74) u110 110),(R u107 Z3035 107),(R (R Z4421 u26 26) u90 90)⟩,⟨⟨(R Z1487 u30 30),(R (R Z5648 u26 26) u90 90),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3294,Z4626⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4728,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1578,Z5724,Z1578,Z1578⟩,(R u113 Z2507 113),Z3324⟩,⟨⟨(R u43 Z522 43),(R Z4870 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1827 107),(R Z6893 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2682 49),Z3761⟩,⟨⟨Z996,Z5041,Z996,Z996⟩,⟨Z2050,(R Z7817 u64 64),Z2050,Z2050⟩,Z2872,Z4106⟩,⟨⟨(R Z1276 u26 26),(R (R Z5598 u26 26) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u107 Z2240 107),Z3105,(R (R Z4452 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4780 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1611,Z5776,Z1611,Z1611⟩,(R u49 Z2526 49),Z3464⟩,⟨⟨(R u45 Z633 45),(R Z4893 u8 8),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1884,Z7099,Z1884,Z1884⟩,(R u22 Z2750 22),Z3830⟩,⟨⟨Z1028,(R (R Z5240 u26 26) u90 90),Z1028,Z1028⟩,Z2082,Z2947,Z4236⟩,⟨⟨Z1408,(R (R Z5614 u26 26) u90 90),Z1408,Z1408⟩,(R u107 Z2272 107),(R Z3179 u64 64),Z4508⟩⟩,⟨⟨⟨Z172,(R (R (R Z4827 u8 8) u26 26) u90 90),Z172,Z172⟩,⟨(R u80 Z1657 80),Z5978,(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u49 Z2576 49),Z3585⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z4982 u26 26) u90 90),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1955,Z7430,Z1955,Z1955⟩,Z2796,Z3881⟩,⟨⟨(R u22 Z1107 22),Z5384,(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u45 (R u43 Z2103 43) 45),(R Z2997 u90 90),(R Z4380 u87 87)⟩,⟨⟨Z1446,(R (R Z5635 u26 26) u90 90),Z1446,Z1446⟩,(R u109 Z2322 109),(R Z3235 u64 64),Z4578⟩⟩,⟨⟨⟨Z335,(R Z4848 u8 8),Z335,Z335⟩,⟨Z1756,Z6438,Z1756,Z1756⟩,Z2646,Z3660⟩,⟨⟨(R Z932 u86 86),Z5010,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z2017,(R Z7672 u64 64),Z2017,Z2017⟩,(R Z2838 u87 87),(R Z4016 u8 8)⟩,⟨⟨Z1208,(R Z5541 u87 87),Z1208,Z1208⟩,(R u43 Z2214 43),Z3052,(R (R Z4426 u26 26) u90 90)⟩,⟨⟨(R u94 Z1494 94),(R (R Z5652 u26 26) u90 90),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3298,Z4648⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u94 (R u78 Z1548 78) 94),Z5665,(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,(R (R Z2458 u16 16) u64 64),Z3304⟩,⟨⟨(R Z351 u87 87),(R Z4857 u8 8),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1775,Z6470,Z1775,Z1775⟩,Z2659,Z3708⟩,⟨⟨Z957,Z5017,Z957,Z957⟩,⟨Z2025,(R Z7687 u64 64),Z2025,Z2025⟩,Z2847,(R Z4044 u8 8)⟩,⟨⟨Z1219,(R (R Z5587 u26 26) u90 90),Z1219,Z1219⟩,(R u43 Z2224 43),(R Z3077 u64 64),(R (R Z4434 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4741 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1583,Z5755,Z1583,Z1583⟩,(R u113 Z2512 113),Z3352⟩,⟨⟨(R u107 Z554 107),(R Z4877 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1844,(R Z6959 u70 70),Z1844,Z1844⟩,(R u113 Z2714 113),Z3767⟩,⟨⟨Z1006,Z5052,Z1006,Z1006⟩,⟨Z2057,Z7834,Z2057,Z2057⟩,Z2884,Z4192⟩,⟨⟨(R Z1301 u90 90),(R (R Z5603 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u43 Z2245 43),(R u109 Z3134 109),(R (R Z4461 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4789 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1622 u87 87),Z5788,(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2532 49),Z3495⟩,⟨⟨(R Z748 u16 16),(R (R Z4939 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1889,(R Z7136 u64 64),Z1889,Z1889⟩,Z2772,Z3860⟩,⟨⟨Z1040,(R (R Z5245 u26 26) u90 90),Z1040,Z1040⟩,Z2088,(R Z2971 u26 26),Z4252⟩,⟨⟨Z1413,(R (R Z5623 u26 26) u90 90),Z1413,Z1413⟩,(R u107 Z2278 107),(R (R Z3184 u30 30) u64 64),Z4536⟩⟩,⟨⟨⟨Z187,(R (R (R Z4832 u8 8) u26 26) u90 90),Z187,Z187⟩,⟨(R u80 Z1670 80),(R Z6182 u74 74),(R u80 Z1670 80),(R u80 Z1670 80)⟩,(R u113 Z2603 113),Z3615⟩,⟨⟨(R u80 Z828 80),(R (R Z4987 u26 26) u90 90),(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1965,Z7539,Z1965,Z1965⟩,Z2815,Z3886⟩,⟨⟨Z1154,(R (R (R Z5513 u26 26) u87 87) u90 90),Z1154,Z1154⟩,Z2155,(R u43 Z3007 43),(R Z4400 u87 87)⟩,⟨⟨Z1457,(R (R Z5641 u26 26) u90 90),Z1457,Z1457⟩,(R u45 Z2331 45),Z3260,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4700,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 (R (R Z1567 u86 86) u90 90) 94),Z5678,(R u94 (R (R Z1567 u86 86) u90 90) 94),(R u94 (R (R Z1567 u86 86) u90 90) 94)⟩,(R u80 Z2480 80),Z3312⟩,⟨⟨(R Z402 u70 70),(R Z4862 u8 8),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1781,Z6545,Z1781,Z1781⟩,Z2669,Z3722⟩,⟨⟨(R Z983 u87 87),Z5025,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2041,(R Z7765 u64 64),Z2041,Z2041⟩,(R Z2862 u64 64),(R (R Z4070 u26 26) u90 90)⟩,⟨⟨(R (R Z1248 u86 86) u87 87),(R (R Z5591 u26 26) u90 90),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,(R u107 Z2228 107),Z3096,(R (R Z4442 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4749 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1588,Z5766,Z1588,Z1588⟩,(R u113 Z2516 113),Z3432⟩,⟨⟨Z559,(R Z4883 u8 8),Z559,Z559⟩,⟨Z1856,(R (R Z6981 u64 64) u70 70),Z1856,Z1856⟩,(R u113 Z2725 113),Z3794⟩,⟨⟨Z1017,(R Z5223 u87 87),Z1017,Z1017⟩,⟨Z2066,(R Z7845 u64 64),Z2066,Z2066⟩,Z2891,Z4206⟩,⟨⟨Z1360,(R (R Z5607 u26 26) u90 90),Z1360,Z1360⟩,(R u43 Z2249 43),(R u109 Z3143 109),(R (R Z4466 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4814 u8 8) u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5813,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u113 Z2552 113),Z3540⟩,⟨⟨(R Z776 u77 77),(R Z4969 u87 87),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u109 Z1918 109),(R Z7151 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2783 u86 86),Z3866⟩,⟨⟨(R Z1093 u86 86),(R (R Z5342 u26 26) u90 90),(R Z1093 u86 86),(R Z1093 u86 86)⟩,Z2093,Z2983,Z4294⟩,⟨⟨Z1423,(R (R Z5627 u26 26) u90 90),Z1423,Z1423⟩,(R u45 Z2300 45),(R u94 Z3197 94),Z4560⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z4836 u8 8) u26 26) u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6406,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2614 113),Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4993,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1990 u110 110),Z7574,(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2821,(R (R Z3996 u8 8) u87 87)⟩,⟨⟨Z1168,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1168,Z1168⟩,Z2195,(R u43 Z3018 43),(R Z4414 u87 87)⟩,⟨⟨(R Z1462 u90 90),(R (R Z5645 u26 26) u90 90),(R Z1462 u90 90),(R Z1462 u90 90)⟩,(R u45 Z2337 45),Z3291,Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4716,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1575,Z5711,Z1575,Z1575⟩,(R u49 Z2496 49),Z3316⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4867 u8 8),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u107 Z1815 107),Z6856,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2674,Z3758⟩,⟨⟨Z989,Z5036,Z989,Z989⟩,⟨Z2047,Z7806,Z2047,Z2047⟩,Z2867,Z4092⟩,⟨⟨(R Z1253 u86 86),(R (R Z5595 u26 26) u90 90),(R Z1253 u86 86),(R Z1253 u86 86)⟩,(R u107 Z2233 107),Z3102,(R (R Z4449 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4774 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1602,Z5772,Z1602,Z1602⟩,(R u113 Z2521 113),Z3439⟩,⟨⟨(R Z590 u16 16),(R Z4888 u8 8),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1863,(R (R Z7036 u64 64) u70 70),Z1863,Z1863⟩,Z2742,Z3823⟩,⟨⟨Z1022,(R (R Z5237 u26 26) u90 90),Z1022,Z1022⟩,⟨Z2079,(R Z7851 u64 64),Z2079,Z2079⟩,(R u113 Z2928 113),Z4220⟩,⟨⟨Z1385,(R (R Z5611 u26 26) u90 90),Z1385,Z1385⟩,(R u107 Z2269 107),(R u109 Z3151 109),Z4492⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4824 u8 8) u87 87),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5859,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u113 Z2556 113),Z3572⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4979 u26 26) u90 90),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u109 Z1931 109),Z7411,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2790,Z3875⟩,⟨⟨(R u22 Z1101 22),(R (R Z5349 u26 26) u90 90),(R u22 Z1101 22),(R u22 Z1101 22)⟩,Z2098,Z2993,(R (R (R Z4370 u26 26) u87 87) u90 90)⟩,⟨⟨Z1433,(R (R Z5631 u26 26) u90 90),Z1433,Z1433⟩,(R u45 Z2310 45),Z3211,Z4572⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),(R Z4843 u8 8),(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,⟨Z1742,Z6426,Z1742,Z1742⟩,Z2633,Z3639⟩,⟨⟨(R Z907 u26 26),Z5003,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1995 u70 70) u110 110),Z7648,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,(R Z2835 u87 87),(R Z4004 u8 8)⟩,⟨⟨(R u22 Z1203 22),(R Z5524 u87 87),(R u22 Z1203 22),(R u22 Z1203 22)⟩,(R (R Z2206 u74 74) u110 110),(R u107 Z3037 107),(R (R Z4422 u26 26) u90 90)⟩,⟨⟨(R Z1488 u30 30),(R (R Z5649 u26 26) u90 90),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3295,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4730,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1579,Z5737,Z1579,Z1579⟩,(R u113 Z2508 113),Z3325⟩,⟨⟨(R u43 Z531 43),(R Z4872 u8 8),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1833,(R Z6933 u70 70),Z1833,Z1833⟩,Z2705,Z3762⟩,⟨⟨Z997,Z5042,Z997,Z997⟩,⟨Z2051,Z7818,Z2051,Z2051⟩,Z2874,Z4108⟩,⟨⟨(R Z1278 u26 26),(R (R Z5599 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2241 107),(R u45 Z3108 45),(R (R Z4454 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4781 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1614,Z5777,Z1614,Z1614⟩,(R u49 Z2527 49),Z3465⟩,⟨⟨(R u45 Z634 45),(R Z4899 u8 8),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1885,Z7101,Z1885,Z1885⟩,(R u22 Z2754 22),Z3831⟩,⟨⟨Z1030,(R (R Z5241 u26 26) u90 90),Z1030,Z1030⟩,Z2083,Z2949,Z4240⟩,⟨⟨Z1409,(R (R Z5615 u26 26) u90 90),Z1409,Z1409⟩,(R u107 Z2273 107),(R (R Z3180 u30 30) u64 64),Z4512⟩⟩,⟨⟨⟨Z178,(R (R (R Z4828 u8 8) u26 26) u90 90),Z178,Z178⟩,⟨(R u94 (R u80 Z1663 80) 94),(R Z6050 u70 70),(R u94 (R u80 Z1663 80) 94),(R u94 (R u80 Z1663 80) 94)⟩,(R u49 Z2578 49),Z3589⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4983 u26 26) u90 90),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1956,(R Z7433 u64 64),Z1956,Z1956⟩,Z2797,Z3882⟩,⟨⟨(R u22 Z1108 22),(R (R (R Z5509 u26 26) u87 87) u90 90),(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u109 (R u107 Z2129 107) 109),(R Z2998 u90 90),(R Z4382 u87 87)⟩,⟨⟨Z1447,(R (R Z5636 u26 26) u90 90),Z1447,Z1447⟩,(R u109 Z2323 109),(R Z3236 u64 64),Z4582⟩⟩,⟨⟨⟨Z341,(R Z4849 u8 8),Z341,Z341⟩,⟨Z1768,Z6442,Z1768,Z1768⟩,Z2648,Z3672⟩,⟨⟨(R Z933 u90 90),Z5011,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2018,(R Z7677 u64 64),Z2018,Z2018⟩,(R Z2839 u87 87),(R Z4020 u8 8)⟩,⟨⟨Z1210,(R Z5545 u87 87),Z1210,Z1210⟩,(R u43 Z2217 43),Z3067,(R (R Z4428 u26 26) u90 90)⟩,⟨⟨(R u94 Z1497 94),Z5653,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u109 (R u107 Z2421 107) 109),Z3299,Z4656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4688,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u94 Z1549 94),Z5666,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R (R Z2459 u16 16) u64 64),Z3307⟩,⟨⟨(R Z352 u87 87),(R Z4858 u8 8),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1776,Z6478,Z1776,Z1776⟩,Z2663,Z3713⟩,⟨⟨Z958,Z5019,Z958,Z958⟩,⟨Z2032,(R Z7729 u64 64),Z2032,Z2032⟩,Z2852,(R Z4048 u8 8)⟩,⟨⟨Z1244,(R (R Z5588 u26 26) u90 90),Z1244,Z1244⟩,(R u43 Z2225 43),(R Z3078 u64 64),(R (R Z4436 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4744 u8 8),Z35,Z35⟩,⟨Z1584,Z5757,Z1584,Z1584⟩,(R u113 Z2513 113),Z3357⟩,⟨⟨(R u107 Z556 107),(R Z4879 u8 8),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1847,(R Z6967 u70 70),Z1847,Z1847⟩,(R u113 Z2718 113),Z3771⟩,⟨⟨Z1008,Z5056,Z1008,Z1008⟩,⟨Z2060,(R Z7839 u64 64),Z2060,Z2060⟩,Z2888,(R Z4200 u87 87)⟩,⟨⟨(R Z1304 u90 90),(R (R Z5604 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u43 Z2246 43),(R u109 Z3137 109),(R (R Z4462 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4793 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1623 u87 87),Z5790,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2549 113),Z3496⟩,⟨⟨(R Z749 u16 16),Z4946,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1890,Z7146,Z1890,Z1890⟩,Z2774,Z3861⟩,⟨⟨(R u22 Z1044 22),(R (R Z5246 u26 26) u90 90),(R u22 Z1044 22),(R u22 Z1044 22)⟩,Z2089,Z2973,(R Z4260 u87 87)⟩,⟨⟨Z1418,(R (R Z5624 u26 26) u90 90),Z1418,Z1418⟩,Z2294,Z3189,Z4540⟩⟩,⟨⟨⟨Z188,(R (R (R Z4833 u8 8) u26 26) u90 90),Z188,Z188⟩,⟨Z1678,Z6298,Z1678,Z1678⟩,(R u113 Z2604 113),Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4988 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1970,(R Z7545 u64 64),Z1970,Z1970⟩,Z2816,(R Z3918 u87 87)⟩,⟨⟨Z1160,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1160,Z1160⟩,Z2175,(R u43 Z3009 43),(R Z4404 u87 87)⟩,⟨⟨Z1458,(R (R Z5642 u26 26) u90 90),Z1458,Z1458⟩,(R u45 Z2332 45),Z3261,Z4604⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4704,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1572,Z5691,Z1572,Z1572⟩,(R u80 Z2481 80),Z3313⟩,⟨⟨(R u1 Z414 1),(R Z4864 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1784,(R Z6626 u64 64),Z1784,Z1784⟩,Z2671,Z3733⟩,⟨⟨(R Z984 u87 87),Z5027,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2043,(R Z7768 u64 64),Z2043,Z2043⟩,(R Z2864 u64 64),(R (R Z4072 u26 26) u90 90)⟩,⟨⟨(R (R Z1249 u86 86) u87 87),(R (R Z5592 u26 26) u90 90),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,(R u107 Z2229 107),Z3099,(R (R Z4444 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4770 u8 8) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1589,Z5768,Z1589,Z1589⟩,(R u113 Z2517 113),Z3433⟩,⟨⟨Z565,(R Z4884 u8 8),Z565,Z565⟩,⟨Z1858,(R (R Z7026 u64 64) u70 70),Z1858,Z1858⟩,(R u113 Z2726 113),Z3799⟩,⟨⟨Z1019,(R Z5224 u87 87),Z1019,Z1019⟩,⟨Z2076,(R Z7847 u64 64),Z2076,Z2076⟩,Z2892,Z4208⟩,⟨⟨Z1362,(R (R Z5608 u26 26) u90 90),Z1362,Z1362⟩,(R u43 Z2250 43),(R u109 Z3145 109),(R (R Z4468 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4816 u8 8) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5816,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2553 113),Z3553⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4973 u87 87),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u109 Z1924 109),(R (R Z7237 u64 64) u74 74),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2784 u86 86),Z3868⟩,⟨⟨(R u22 Z1096 22),(R (R Z5344 u26 26) u90 90),(R u22 Z1096 22),(R u22 Z1096 22)⟩,Z2094,Z2984,Z4296⟩,⟨⟨Z1430,(R (R Z5628 u26 26) u90 90),Z1430,Z1430⟩,(R u45 Z2301 45),(R u94 Z3199 94),Z4562⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4837 u8 8) u26 26) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6410,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2616 113),Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4994,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z7577 u64 64),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,Z2827,(R (R (R Z3997 u8 8) u26 26) u90 90)⟩,⟨⟨Z1173,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1173,Z1173⟩,(R Z2202 u110 110),(R u107 Z3031 107),(R Z4416 u87 87)⟩,⟨⟨(R Z1465 u90 90),(R (R Z5646 u26 26) u90 90),(R Z1465 u90 90),(R Z1465 u90 90)⟩,(R u45 (R u43 Z2383 43) 45),Z3292,Z4620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4720,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1576,Z5713,Z1576,Z1576⟩,(R u49 Z2505 49),Z3317⟩,⟨⟨Z512,(R Z4868 u8 8),Z512,Z512⟩,⟨(R u107 Z1818 107),Z6863,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2675,Z3759⟩,⟨⟨Z991,Z5038,Z991,Z991⟩,⟨Z2048,Z7813,Z2048,Z2048⟩,Z2868,Z4100⟩,⟨⟨Z1254,(R (R Z5596 u26 26) u90 90),Z1254,Z1254⟩,(R u107 Z2234 107),Z3103,(R (R Z4450 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4775 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1605,Z5773,Z1605,Z1605⟩,(R u49 Z2524 49),Z3460⟩,⟨⟨(R Z615 u74 74),(R Z4890 u8 8),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨Z1876,Z7087,Z1876,Z1876⟩,Z2748,Z3826⟩,⟨⟨Z1026,(R (R Z5238 u26 26) u90 90),Z1026,Z1026⟩,Z2080,Z2942,Z4224⟩,⟨⟨Z1387,(R (R Z5612 u26 26) u90 90),Z1387,Z1387⟩,(R u107 Z2270 107),Z3153,Z4496⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4825 u8 8) u87 87),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u94 Z1652 94),Z5862,(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u113 Z2557 113),Z3575⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R (R Z4980 u26 26) u90 90),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1939,Z7419,Z1939,Z1939⟩,Z2791,Z3878⟩,⟨⟨(R u22 Z1102 22),(R (R Z5351 u26 26) u90 90),(R u22 Z1102 22),(R u22 Z1102 22)⟩,Z2099,(R Z2994 u90 90),(R (R (R Z4371 u26 26) u87 87) u90 90)⟩,⟨⟨(R Z1437 u26 26),(R (R Z5633 u26 26) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R u45 Z2311 45),(R Z3232 u64 64),Z4574⟩⟩,⟨⟨⟨Z300,(R Z4845 u8 8),Z300,Z300⟩,⟨Z1754,Z6430,Z1754,Z1754⟩,Z2642,Z3642⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z5005,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1996,(R Z7651 u64 64),Z1996,Z1996⟩,(R Z2836 u87 87),(R Z4008 u8 8)⟩,⟨⟨(R u22 Z1205 22),(R Z5526 u87 87),(R u22 Z1205 22),(R u22 Z1205 22)⟩,(R u43 Z2212 43),(R u107 Z3042 107),(R (R Z4423 u26 26) u90 90)⟩,⟨⟨(R Z1490 u30 30),(R (R Z5650 u26 26) u90 90),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 (R u107 Z2409 107) 109),Z3296,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4734 u8 8),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1580,Z5742,Z1580,Z1580⟩,(R u113 Z2509 113),Z3326⟩,⟨⟨(R u107 Z545 107),(R Z4874 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1837,(R Z6934 u70 70),Z1837,Z1837⟩,(R u113 Z2708 113),Z3763⟩,⟨⟨Z999,Z5043,Z999,Z999⟩,⟨Z2052,(R Z7822 u64 64),Z2052,Z2052⟩,Z2875,Z4114⟩,⟨⟨(R Z1279 u26 26),(R (R Z5600 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,Z2242,(R u45 Z3113 45),(R (R Z4456 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4782 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1617,Z5778,Z1617,Z1617⟩,(R u49 Z2529 49),Z3467⟩,⟨⟨Z724,(R Z4901 u8 8),Z724,Z724⟩,⟨Z1886,(R Z7117 u64 64),Z1886,Z1886⟩,Z2762,Z3848⟩,⟨⟨Z1031,(R (R Z5242 u26 26) u90 90),Z1031,Z1031⟩,Z2085,Z2957,Z4244⟩,⟨⟨Z1410,(R (R Z5616 u26 26) u90 90),Z1410,Z1410⟩,(R u107 Z2274 107),(R (R Z3181 u30 30) u64 64),Z4514⟩⟩,⟨⟨⟨Z184,(R (R (R Z4829 u8 8) u26 26) u90 90),Z184,Z184⟩,⟨(R u94 (R u80 Z1665 80) 94),(R (R Z6098 u64 64) u70 70),(R u94 (R u80 Z1665 80) 94),(R u94 (R u80 Z1665 80) 94)⟩,(R u49 Z2579 49),Z3591⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4984 u26 26) u90 90),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1959,(R Z7478 u64 64),Z1959,Z1959⟩,Z2801,Z3883⟩,⟨⟨(R u22 Z1111 22),(R (R (R Z5510 u26 26) u87 87) u90 90),(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u109 (R u107 Z2139 107) 109),Z2999,(R Z4384 u87 87)⟩,⟨⟨Z1448,(R (R Z5637 u26 26) u90 90),Z1448,Z1448⟩,(R u109 Z2325 109),Z3237,Z4588⟩⟩,⟨⟨⟨(R Z347 u87 87),(R Z4851 u8 8),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1769,(R Z6446 u64 64),Z1769,Z1769⟩,Z2650,Z3680⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z5012,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z2020,(R Z7681 u64 64),Z2020,Z2020⟩,Z2840,(R Z4032 u8 8)⟩,⟨⟨(R u22 Z1212 22),(R Z5558 u87 87),(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R u43 Z2221 43),(R Z3073 u64 64),(R (R Z4429 u26 26) u90 90)⟩,⟨⟨(R u94 Z1499 94),Z5654,(R u94 Z1499 94),(R u94 Z1499 94)⟩,Z2435,Z3301,Z4676⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4692,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 (R u78 Z1555 78) 94),Z5670,(R u94 (R u78 Z1555 78) 94),(R u94 (R u78 Z1555 78) 94)⟩,(R (R Z2460 u16 16) u64 64),Z3308⟩,⟨⟨(R u80 Z397 80),(R Z4859 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1779,(R Z6490 u64 64),Z1779,Z1779⟩,Z2665,Z3716⟩,⟨⟨Z959,Z5020,Z959,Z959⟩,⟨Z2035,Z7755,Z2035,Z2035⟩,Z2853,Z4056⟩,⟨⟨Z1246,(R (R Z5589 u26 26) u90 90),Z1246,Z1246⟩,(R u107 Z2226 107),Z3089,(R (R Z4438 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4745 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1585,Z5759,Z1585,Z1585⟩,(R u113 Z2514 113),Z3412⟩,⟨⟨(R u107 Z557 107),(R Z4881 u8 8),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1849,(R (R Z6970 u64 64) u70 70),Z1849,Z1849⟩,(R u113 Z2719 113),Z3773⟩,⟨⟨Z1009,(R (R Z5195 u26 26) u90 90),Z1009,Z1009⟩,⟨Z2061,(R Z7841 u64 64),Z2061,Z2061⟩,Z2889,(R (R Z4202 u26 26) u90 90)⟩,⟨⟨(R Z1305 u90 90),(R (R Z5605 u26 26) u90 90),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u43 Z2247 43),(R u109 Z3139 109),(R (R Z4463 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4798 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1625,Z5802,Z1625,Z1625⟩,(R u113 Z2550 113),Z3498⟩,⟨⟨Z750,(R (R (R Z4966 u26 26) u87 87) u90 90),Z750,Z750⟩,⟨(R u45 Z1892 45),Z7148,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2781,Z3863⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z5247,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,Z2091,Z2975,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z1419,(R (R Z5625 u26 26) u90 90),Z1419,Z1419⟩,(R u45 Z2298 45),(R u94 Z3193 94),Z4554⟩⟩,⟨⟨⟨Z190,(R (R (R Z4834 u8 8) u26 26) u90 90),Z190,Z190⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6350,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2605 113),Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4989 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1975,Z7554,Z1975,Z1975⟩,Z2818,(R Z3976 u8 8)⟩,⟨⟨Z1161,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1161,Z1161⟩,Z2176,(R u43 Z3011 43),(R Z4408 u87 87)⟩,⟨⟨Z1459,(R (R Z5643 u26 26) u90 90),Z1459,Z1459⟩,(R u45 Z2334 45),Z3262,Z4608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1573,Z5708,Z1573,Z1573⟩,(R Z2482 u110 110),Z3314⟩,⟨⟨Z463,(R Z4865 u8 8),Z463,Z463⟩,⟨(R u43 Z1789 43),(R Z6672 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2672,Z3737⟩,⟨⟨(R Z985 u87 87),Z5028,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2044,Z7797,Z2044,Z2044⟩,(R Z2865 u64 64),Z4084⟩,⟨⟨(R (R Z1251 u86 86) u87 87),(R (R Z5593 u26 26) u90 90),(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,(R u107 Z2230 107),Z3100,(R (R Z4446 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4771 u8 8) u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1591,Z5770,Z1591,Z1591⟩,(R u113 Z2518 113),Z3434⟩,⟨⟨Z579,(R Z4885 u8 8),Z579,Z579⟩,⟨Z1859,(R (R Z7033 u64 64) u70 70),Z1859,Z1859⟩,Z2734,Z3800⟩,⟨⟨Z1020,(R (R Z5235 u26 26) u90 90),Z1020,Z1020⟩,⟨Z2077,(R Z7848 u64 64),Z2077,Z2077⟩,(R u49 Z2902 49),Z4212⟩,⟨⟨Z1365,(R (R Z5609 u26 26) u90 90),Z1365,Z1365⟩,(R u43 Z2251 43),(R u109 Z3147 109),Z4476⟩⟩,⟨⟨⟨Z141,(R (R Z4820 u8 8) u87 87),Z141,Z141⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5840,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u113 Z2554 113),Z3555⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4977 u87 87),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨(R u109 Z1925 109),(R (R Z7271 u64 64) u74 74),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2786 u86 86),Z3873⟩,⟨⟨(R u22 Z1098 22),(R (R Z5346 u26 26) u90 90),(R u22 Z1098 22),(R u22 Z1098 22)⟩,Z2095,Z2986,Z4312⟩,⟨⟨Z1431,(R (R Z5629 u26 26) u90 90),Z1431,Z1431⟩,(R u45 Z2308 45),(R u94 Z3202 94),Z4566⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4839 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6418,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2617 113),Z3632⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4996,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1993 u70 70) u110 110),Z7620,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,Z2830,(R (R (R Z3998 u8 8) u26 26) u90 90)⟩,⟨⟨Z1201,(R (R (R Z5519 u26 26) u87 87) u90 90),Z1201,Z1201⟩,(R (R Z2203 u74 74) u110 110),(R u107 Z3033 107),(R Z4420 u87 87)⟩,⟨⟨Z1466,(R (R Z5647 u26 26) u90 90),Z1466,Z1466⟩,(R u45 (R u43 Z2393 43) 45),Z3293,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4724,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1577,Z5715,Z1577,Z1577⟩,(R u113 Z2506 113),Z3319⟩,⟨⟨(R u43 Z519 43),(R Z4869 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1819 107),(R Z6880 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2676,Z3760⟩,⟨⟨Z992,Z5040,Z992,Z992⟩,⟨Z2049,(R Z7814 u64 64),Z2049,Z2049⟩,Z2869,Z4104⟩,⟨⟨(R Z1275 u26 26),(R (R Z5597 u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u107 Z2238 107),Z3104,(R (R Z4451 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4777 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1610,Z5775,Z1610,Z1610⟩,(R u49 Z2525 49),Z3462⟩,⟨⟨(R u45 Z631 45),(R Z4892 u8 8),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1879,(R Z7094 u64 64),Z1879,Z1879⟩,(R u22 Z2749 22),Z3829⟩,⟨⟨Z1027,(R (R Z5239 u26 26) u90 90),Z1027,Z1027⟩,Z2081,Z2946,Z4232⟩,⟨⟨Z1407,(R (R Z5613 u26 26) u90 90),Z1407,Z1407⟩,(R u107 Z2271 107),Z3158,Z4506⟩⟩,⟨⟨⟨Z165,(R (R (R Z4826 u8 8) u26 26) u90 90),Z165,Z165⟩,⟨(R u94 (R u80 Z1654 80) 94),Z5871,(R u94 (R u80 Z1654 80) 94),(R u94 (R u80 Z1654 80) 94)⟩,(R u113 Z2558 113),Z3578⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4981 u26 26) u90 90),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1943,(R Z7422 u64 64),Z1943,Z1943⟩,Z2795,Z3880⟩,⟨⟨(R u22 Z1105 22),Z5353,(R u22 Z1105 22),(R u22 Z1105 22)⟩,Z2100,(R Z2995 u90 90),(R (R (R Z4372 u26 26) u87 87) u90 90)⟩,⟨⟨Z1444,(R (R Z5634 u26 26) u90 90),Z1444,Z1444⟩,(R u45 Z2312 45),(R Z3234 u64 64),Z4576⟩⟩,⟨⟨⟨Z320,(R Z4847 u8 8),Z320,Z320⟩,⟨Z1755,Z6434,Z1755,Z1755⟩,Z2645,Z3654⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z5008,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z2006,Z7663,Z2006,Z2006⟩,(R Z2837 u87 87),(R Z4012 u8 8)⟩,⟨⟨Z1206,(R Z5530 u87 87),Z1206,Z1206⟩,(R u43 Z2213 43),(R u107 Z3044 107),(R (R Z4424 u26 26) u90 90)⟩,⟨⟨(R u94 Z1493 94),(R (R Z5651 u26 26) u90 90),(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3297,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4737 u8 8) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1581,Z5752,Z1581,Z1581⟩,(R u113 Z2510 113),Z3339⟩,⟨⟨(R u107 Z548 107),(R Z4875 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1840,(R Z6942 u70 70),Z1840,Z1840⟩,(R u113 Z2712 113),Z3764⟩,⟨⟨Z1003,Z5045,Z1003,Z1003⟩,⟨Z2054,(R Z7829 u64 64),Z2054,Z2054⟩,Z2879,Z4116⟩,⟨⟨Z1292,(R (R Z5601 u26 26) u90 90),Z1292,Z1292⟩,(R u43 Z2243 43),(R u45 Z3115 45),(R (R Z4458 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4783 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1619 u87 87),Z5784,(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u49 Z2530 49),Z3488⟩,⟨⟨(R Z746 u16 16),(R Z4903 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1887,Z7120,Z1887,Z1887⟩,Z2763,Z3858⟩,⟨⟨Z1036,(R (R Z5243 u26 26) u90 90),Z1036,Z1036⟩,Z2086,Z2958,Z4246⟩,⟨⟨Z1411,(R (R Z5619 u26 26) u90 90),Z1411,Z1411⟩,(R u107 Z2276 107),(R (R Z3182 u30 30) u64 64),Z4520⟩⟩,⟨⟨⟨Z185,(R (R (R Z4830 u8 8) u26 26) u90 90),Z185,Z185⟩,⟨(R u94 (R u80 Z1667 80) 94),(R (R Z6100 u64 64) u70 70),(R u94 (R u80 Z1667 80) 94),(R u94 (R u80 Z1667 80) 94)⟩,(R u49 Z2591 49),Z3613⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4985 u26 26) u90 90),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1962,(R Z7485 u64 64),Z1962,Z1962⟩,Z2804,Z3884⟩,⟨⟨(R u22 Z1114 22),(R (R (R Z5511 u26 26) u87 87) u90 90),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u109 (R u107 Z2140 107) 109),(R u43 Z3002 43),(R Z4388 u87 87)⟩,⟨⟨Z1449,(R (R Z5638 u26 26) u90 90),Z1449,Z1449⟩,(R (R u109 (R Z2328 u77 77) 109) u110 110),Z3246,Z4592⟩⟩,⟨⟨⟨(R Z349 u87 87),(R Z4855 u8 8),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1772,(R Z6448 u64 64),Z1772,Z1772⟩,Z2651,Z3684⟩,⟨⟨Z936,Z5014,Z936,Z936⟩,⟨Z2021,(R Z7684 u64 64),Z2021,Z2021⟩,Z2841,(R Z4036 u8 8)⟩,⟨⟨(R u22 Z1214 22),(R Z5576 u87 87),(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R u43 Z2222 43),(R Z3074 u64 64),(R (R Z4430 u26 26) u90 90)⟩,⟨⟨(R u94 Z1501 94),Z5662,(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R Z2456 u64 64),Z3302,Z4680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19602 ok19602)
