import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s31091 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808577) (lf 8560054952304818077732) (lf 57349)) (node (lf 8486285992611741450374) (lf 1008918479804039244) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 104466222563498) (lf 7084369471799921393704) (lf 104466222563498) (lf 104466222563498)) (node (lf 8120967257) (lf 950357389318963242) (lf 8120967257) (lf 8120967257))) (node (node (lf 110511187370119) (lf 3178801) (lf 9445669805729839185958) (lf 110511187370119)) (node (lf 33538393350187) (lf 6715389541134645952528) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115557171377) (lf 7527136368864564609070) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876163) (lf 7674512142180183867400) (lf 1876163) (lf 1876163))) (node (node (lf 26939175854089) (lf 3342691) (lf 7010609525898806263864) (lf 26939175854089)) (node (lf 131403519221903) (lf 8264898033328603856920) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769540) (lf 8265096213702441074752) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108541313192) (lf 792723697592205324) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 972861642219094152) (lf 107212585271320) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7852204069) (lf 756691607138664478) (lf 7852204069) (lf 7852204069)) (node (lf 12396644407632368042000) (lf 9371954912317672259668) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523817079) (lf 6789194530728616263694) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1204363) (lf 3219847) (lf 8707691955289546227748) (lf 1204363)) (node (lf 57727649128485) (lf 123158389522528) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356211743) (lf 918826691014000680) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 1004410480854859824) (lf 1007643) (lf 1007643))) (node (node (lf 2885804043) (lf 3211583) (lf 8707709972986590625834) (lf 2885804043)) (node (lf 59927477723173) (lf 819734305340571664) (lf 59927477723173) (lf 59927477723173)) (node (lf 97926090784102505085681668) (lf 11677925422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258181) (lf 8707628889501600137224) (lf 7047258181) (lf 7047258181))) (node (node (lf 96766755192968) (lf 3408249) (lf 9445795916415010439224) (lf 96766755192968)) (node (lf 26941189365777) (lf 8264961083723387158552) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928820162573) (lf 918844283468480584) (lf 59928820162573) (lf 59928820162573)) (node (lf 59930564993069) (lf 1153014971685486604) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 122056462221454) (lf 783720904101576748) (lf 122056462221454) (lf 122056462221454)) (node (lf 101717107957911) (lf 100066161770526) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 116007603634184) (lf 1728595) (lf 1728595)) (node (lf 113643749955258445950943288) (lf 9445615749340171108366) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 9445669804630327558180) (lf 10000343173)) (node (lf 128105521160359) (lf 6198790635077291409424) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691372703) (lf 95669054717996) (lf 106115691372703) (lf 106115691372703)) (node (lf 8389369933) (lf 1098994319904112696) (lf 8389369933) (lf 8389369933))) (node (node (lf 43433863667727) (lf 3457353) (lf 6936804530807277813808) (lf 43433863667727)) (node (lf 1062952877965025444) (lf 918813496874467344) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 15503794375) (lf 112162400469046) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 7231970428395444469768) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268876933) (lf 3473791) (lf 9003056046445689634876) (lf 10268876933)) (node (lf 106114751766697) (lf 109961363914776) (lf 106114751766697) (lf 106114751766697)) (node (lf 1062970472298815684) (lf 13422788680) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 140203773485263) (lf 855787287454646284) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 303139) (lf 95668451377198) (lf 303139) (lf 303139)) (node (lf 4362543159) (lf 900806794946347038) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406084) (lf 116010422517772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 114852675792889672658419804) (lf 6789194534027151147028) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11208351879) (lf 3195173) (lf 6936804525309719674918) (lf 11208351879)) (node (lf 8560118009301034123400) (lf 7379409277394614468624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738356260913) (lf 112161729380396) (lf 35738356260913) (lf 35738356260913)) (node (lf 8657838161) (lf 1099008066416705644) (lf 8657838161) (lf 8657838161))) (node (node (lf 113810124955787) (lf 3539285) (lf 9445795912016963928112) (lf 113810124955787)) (node (lf 61027123585067) (lf 1143993478646005776) (lf 61027123585067) (lf 61027123585067)) (node (lf 99135164195684672269221896) (lf 100063880609846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 9445795890026731372552) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282159239) (lf 734173610880778264) (lf 9445777915210640457808) (lf 12282159239)) (node (lf 16308920467) (lf 1008889887468552216) (lf 16308920467) (lf 16308920467)) (node (lf 8781650092566125297862) (lf 13691224140) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577880243) (lf 1153049056546455564) (lf 16577880243) (lf 16577880243))) (node (node (lf 8412490009117514285188) (lf 12886237248) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115288719529) (lf 1008893186271871006) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728711) (lf 950367283447365652) (lf 1728711) (lf 1728711)) (node (lf 141304358985919) (lf 9445579723841686962196) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 548871) (lf 70926889394241) (lf 6936768495413189017636) (lf 548871)) (node (lf 26940786663461) (lf 1144026466477916236) (lf 26940786663461) (lf 26940786663461)) (node (lf 137451705614506) (lf 7600923341861002149928) (lf 137451705614506) (lf 137451705614506)) (node (lf 8120901657) (lf 950367284923760682) (lf 8120901657) (lf 8120901657))) (node (node (lf 110511187435657) (lf 3195187) (lf 6936768498711723900970) (lf 110511187435657)) (node (lf 24741897609229) (lf 9371720687753653223440) (lf 24741897609229) (lf 24741897609229)) (node (lf 869299194305118384) (lf 864786794288775214) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 6936714436824497684488) (lf 1892547) (lf 1892547))) (node (node (lf 26939175837705) (lf 3309929) (lf 8781496956978144444472) (lf 26939175837705)) (node (lf 105015105904783) (lf 6715389545532692463640) (lf 105015105904783) (lf 105015105904783)) (node (lf 8560262142083443769480) (lf 9371900858127027437632) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 1044925280483049484) (lf 7315742763) (lf 7315742763))) (node (node (lf 972878684850651272) (lf 1008895937332641822) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 7852236821) (lf 94568603549726) (lf 7852236821) (lf 7852236821)) (node (lf 123709085573321) (lf 116556555026516) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783987) (lf 8781442890692871716878) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1597587) (lf 3318163) (lf 7674692301558441803812) (lf 1597587)) (node (lf 31339370061833) (lf 1144037463741677664) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823350956063) (lf 954855488033030184) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 1099000916437008432) (lf 2056413) (lf 2056413))) (node (node (lf 111062084075659) (lf 3440961) (lf 8707746001783609655338) (lf 111062084075659)) (node (lf 103915728511147) (lf 105562780467216) (lf 103915728511147) (lf 103915728511147)) (node (lf 117111747322053) (lf 7822284278442500816950) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693605) (lf 7674638242969750470664) (lf 7315693605) (lf 7315693605))) (node (node (lf 114361021636744) (lf 3539321) (lf 9002866895261339729980) (lf 114361021636744)) (node (lf 35737416605713) (lf 9371765728147973521432) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114897932) (lf 113263120072776) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824868412175078228012) (lf 1044931877552914444) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 2080579601) (lf 13087637548) (lf 2080579601) (lf 2080579601)) (node (lf 135802505339063) (lf 7379562407478526738462) (lf 135802505339063) (lf 135802505339063)) (node (lf 1990867) (lf 950356287525617672) (lf 1990867) (lf 1990867)) (node (lf 113643749955257345633878072) (lf 9003083042754686468110) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 13221666949) (lf 3211535) (lf 8781713118765142343716) (lf 13221666949)) (node (lf 128104984289445) (lf 7084234350616960499728) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200686117023) (lf 7600878308063751618604) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 1098994320306765886) (lf 14832804045) (lf 14832804045))) (node (node (lf 81605370723245044590043146) (lf 3359055) (lf 9002839867066505691184) (lf 81605370723245044590043146)) (node (lf 26941189349391) (lf 8265096187314162008080) (lf 26941189349391) (lf 26941189349391)) (node (lf 15503777927) (lf 8265096208204882935862) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 9445579717244617195528) (lf 7449944167) (lf 7449944167))) (node (node (lf 954846693886673028) (lf 878285499884830736) (lf 9445795918614033694780) (lf 954846693886673028)) (node (lf 7084346957107568115856) (lf 8265060162915189489688) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 100948774286038799349235726) (lf 113263388508236) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773452463) (lf 1062952873400696844) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1351843) (lf 954870335600754742) (lf 1351843) (lf 1351843)) (node (lf 35737953558553) (lf 112160789856286) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002017000365523092) (lf 116012436029452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852565098911132447113276) (lf 6789203541226405904404) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 9002839861568947552294) (lf 7305658333200028598407)) (node (lf 10994466657705893576714) (lf 86871082516496) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 4362592305) (lf 9371873825534146887724) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214564942040) (lf 1153055659991761012) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 6420178585566483398790) (lf 3490135) (lf 7231952437086679138354) (lf 6420178585566483398790)) (node (lf 61026049777679) (lf 7084261376612771282968) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035271) (lf 7822320312737077985344) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196222757368004680) (lf 846754799297871884) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 31337759285257) (lf 878296495538143256) (lf 9445795942803289505896) (lf 31337759285257)) (node (lf 3825623061) (lf 10201563160) (lf 3825623061) (lf 3825623061)) (node (lf 8781650092016033906830) (lf 116562057658446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121131123) (lf 1153052355081388044) (lf 8121131123) (lf 8121131123))) (node (node (lf 30239724216359) (lf 105564056027200) (lf 30239724216359) (lf 30239724216359)) (node (lf 105565532897448) (lf 139648580960286) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023647) (lf 950350791846445092) (lf 2023647) (lf 2023647)) (node (lf 140204578824383) (lf 9445795896623801139220) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138821) (lf 17249059008) (lf 9445525689442251440164) (lf 1138821)) (node (lf 31339370061863) (lf 14228414548) (lf 31339370061863) (lf 31339370061863)) (node (lf 8389107757) (lf 864783495485456424) (lf 8389107757) (lf 8389107757)) (node (lf 15101272265) (lf 1071972721200316458) (lf 15101272265) (lf 15101272265))) (node (node (lf 7379382255801213173892) (lf 3522869) (lf 8707664936990316838954) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 783705508053106704) (lf 59926403964941) (lf 59926403964941)) (node (lf 1153027620231119024) (lf 112161863598126) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1925283) (lf 6494001586253917896712) (lf 1925283) (lf 1925283))) (node (node (lf 44533509398541) (lf 3309933) (lf 9445588750832151019576) (lf 44533509398541)) (node (lf 131403384938639) (lf 94568200896536) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893214411) (lf 12885884992) (lf 13893214411) (lf 13893214411)) (node (lf 15906726091) (lf 1044926379994693644) (lf 15906726091) (lf 15906726091))) (node (node (lf 14765490324) (lf 107212987891742) (lf 14765490324) (lf 14765490324)) (node (lf 11363716799950965997588) (lf 7527055295275178770462) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 114912724066449) (lf 139653010145376) (lf 114912724066449) (lf 114912724066449)) (node (lf 16577781943) (lf 9002839848374808018958) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 9002857874867945439268) (lf 1409359877)) (node (lf 97318121824421) (lf 1597564) (lf 97318121824421) (lf 97318121824421)) (node (lf 69823216607263) (lf 11275272232) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056395) (lf 1044951123972915250) (lf 2056395) (lf 2056395))) (node (node (lf 9887797105876965343236) (lf 3178821) (lf 9445777894319919530026) (lf 9887797105876965343236)) (node (lf 103915728511141) (lf 7527172381168909221904) (lf 103915728511141) (lf 103915728511141)) (node (lf 8412670172896167502018) (lf 9371810780636921724982) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 7674647250169005228040) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013723795) (lf 3391869) (lf 8707746011679214305340) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 8265006119719660945432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 130306155323589) (lf 116561655005256) (lf 130306155323589) (lf 130306155323589)) (node (lf 1067481769849749676) (lf 828760191729549324) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6509813777) (lf 878301994572759086) (lf 6509813777) (lf 6509813777)) (node (lf 135801968418983) (lf 105563719991326) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 950373879711924232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114816747) (lf 6936714443421567451156) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1006706695) (lf 3408153) (lf 9445831934216913190948) (lf 1006706695)) (node (lf 101716705222793) (lf 8264825971336519286800) (lf 101716705222793) (lf 101716705222793)) (node (lf 12819226783) (lf 7527136367765052981292) (lf 12819226783) (lf 12819226783)) (node (lf 778319) (lf 1098994320709419076) (lf 778319) (lf 778319))) (node (node (lf 113809185431691) (lf 3490127) (lf 9002857881465015205936) (lf 113809185431691)) (node (lf 61026184060967) (lf 123154966773776) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729259987013) (lf 9371900852629469298742) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 9002893888271801679880) (lf 7449927719) (lf 7449927719))) (node (node (lf 3691241495) (lf 864780748316999696) (lf 9003056047545201262654) (lf 3691241495)) (node (lf 864788446912512144) (lf 9371864807339775852568) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 131405666967755) (lf 954875279242330188) (lf 131405666967755) (lf 131405666967755)) (node (lf 1076488969238724782) (lf 1098982770468175884) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1351717) (lf 13087719478) (lf 1351717) (lf 1351717)) (node (lf 66524279136281) (lf 113260301500446) (lf 66524279136281) (lf 66524279136281)) (node (lf 974919) (lf 140752454680588) (lf 974919) (lf 974919)) (node (lf 69826975227967) (lf 9002812830075578630164) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 79790579942186610048679940) (lf 3309863) (lf 7674692302657953431590) (lf 79790579942186610048679940)) (node (lf 10994736874783047434250) (lf 6715371526736136437776) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 4362543153) (lf 9371900847131911159852) (lf 4362543153) (lf 4362543153)) (node (lf 876645) (lf 846751500762972168) (lf 876645) (lf 876645))) (node (node (lf 7600842271574581174406) (lf 3440993) (lf 8707709977384637136946) (lf 7600842271574581174406)) (node (lf 105015240155307) (lf 8264852997332330070040) (lf 105015240155307) (lf 105015240155307)) (node (lf 128107132035269) (lf 900825486912454720) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757367775272) (lf 792714901499052044) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 84122774184073) (lf 900827138058944536) (lf 84122774184073) (lf 84122774184073)) (node (lf 7852236851) (lf 1143997876692549656) (lf 7852236851) (lf 7852236851)) (node (lf 44535523155985) (lf 13825409102) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389566549) (lf 8707601871202370748430) (lf 8389566549) (lf 8389566549))) (node (node (lf 88859811084653856798556166) (lf 918844286085726280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105565532782744) (lf 7084324435803647606824) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023575) (lf 950373881590972452) (lf 2023575) (lf 2023575)) (node (lf 9445881521099197104318) (lf 6936723459416915230756) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138823) (lf 17248813248) (lf 9002812838871671652388) (lf 1138823)) (node (lf 57728185999399) (lf 1144030866671910996) (lf 57728185999399) (lf 57728185999399)) (node (lf 1548461) (lf 109962437656616) (lf 1548461) (lf 1548461)) (node (lf 761931) (lf 950357389721616432) (lf 761931) (lf 761931))) (node (node (lf 7379454317793767399556) (lf 3522871) (lf 9002839863767970807850) (lf 7379454317793767399556)) (node (lf 33538393350157) (lf 7527091316375616405520) (lf 33538393350157) (lf 33538393350157)) (node (lf 1630403) (lf 954858786836348974) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8560036922513145774088) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 97316511015049) (lf 3342703) (lf 9003056044246666379320) (lf 97316511015049)) (node (lf 8781505959783715618958) (lf 7084369463003828371480) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8634004080183119200394) (lf 1144019866925072448) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 846770192460890124) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302559) (lf 1008913530189774888) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407855638) (lf 783713204902936606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 941365585509941392) (lf 1015928) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 70926621122617) (lf 8707709957593427836942) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 4630618117) (lf 3293449) (lf 9445615761434799013924) (lf 4630618117)) (node (lf 101716705222823) (lf 13087244408) (lf 101716705222823) (lf 101716705222823)) (node (lf 12953575599) (lf 6715398563727063498796) (lf 12953575599) (lf 12953575599)) (node (lf 6510321741) (lf 950367285863284792) (lf 6510321741) (lf 6510321741))) (node (node (lf 9887797121270329483268) (lf 3342661) (lf 9445831937515448074282) (lf 9887797121270329483268)) (node (lf 846773498580123812) (lf 900799098633388048) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8412670172895966150788) (lf 8265042165009354391606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 8560117987306438590472) (lf 16443613413) (lf 16443613413))) (node (node (lf 5704425491) (lf 3359103) (lf 8707800054874742849596) (lf 5704425491)) (node (lf 97318524526737) (lf 9371810764144247308312) (lf 97318524526737) (lf 97318524526737)) (node (lf 990906280989769924) (lf 1008916275747618888) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 1044936275599491084) (lf 1957999) (lf 1957999))) (node (node (lf 6510092313) (lf 927848737299611694) (lf 6510092313) (lf 6510092313)) (node (lf 9076626847213796245654) (lf 7600959365160463040542) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 116009482878988) (lf 119311307415701) (lf 119311307415701)) (node (lf 70926889558125) (lf 6494019607249497178132) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134560903) (lf 3211553) (lf 6789194543922755797030) (lf 10134560903)) (node (lf 6789194545579406164104) (lf 9371630615761105649680) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140200551833759) (lf 7822320301741961707564) (lf 140200551833759) (lf 140200551833759)) (node (lf 1827023) (lf 1071972723750453328) (lf 1827023) (lf 1827023))) (node (node (lf 96217938927759) (lf 3391829) (lf 9002893910262034235440) (lf 96217938927759)) (node (lf 34637770743847) (lf 9664659472) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535120437257) (lf 9371954895824997842998) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 9002947931467330224136) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282175639) (lf 1008913528579162128) (lf 9003074065242245660740) (lf 12282175639)) (node (lf 7717969971) (lf 954846691940007960) (lf 7717969971) (lf 7717969971)) (node (lf 131405666967695) (lf 1008918474770874444) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 1062963868517138444) (lf 1990771) (lf 1990771))) (node (node (lf 125905692598437) (lf 954868685058244672) (lf 125905692598437) (lf 125905692598437)) (node (lf 3825541145) (lf 954849990743326750) (lf 3825541145) (lf 3825541145)) (node (lf 1827033) (lf 950350790772703252) (lf 1827033) (lf 1827033)) (node (lf 115457138711701987074490430) (lf 8707691946493453205524) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 79791760605869320014209030) (lf 3244331) (lf 9002866883166711824422) (lf 79791760605869320014209030)) (node (lf 11745452171) (lf 92368640737296) (lf 11745452171) (lf 11745452171)) (node (lf 141300197744829) (lf 139649520484396) (lf 141300197744829) (lf 141300197744829)) (node (lf 106994141370981130044981282) (lf 6493893499862860808200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1140973581) (lf 3162467) (lf 9003074055346641010738) (lf 1140973581)) (node (lf 97318524477583) (lf 9371657641756916432920) (lf 97318524477583) (lf 97318524477583)) (node (lf 128106595131529) (lf 918839885153534016) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542600) (lf 1098959680723648524) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 119307280490633) (lf 13087473688) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094107685) (lf 7822176178857304195102) (lf 4094107685) (lf 4094107685)) (node (lf 44535388905489) (lf 1144027563506466894) (lf 44535388905489) (lf 44535388905489)) (node (lf 134706416615636) (lf 6936723447322287325198) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 96218610196615) (lf 13423108168) (lf 96218610196615) (lf 96218610196615)) (node (lf 16845873331) (lf 7527055300772736909352) (lf 16845873331) (lf 16845873331)) (node (lf 5973385289) (lf 950362886608748582) (lf 5973385289) (lf 5973385289)) (node (lf 70927023841401) (lf 9445480653445977653284) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 90117) (lf 70927023611969) (lf 8707628904894762926116) (lf 90117)) (node (lf 8486322021408760414342) (lf 13691805772) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 137451705696434) (lf 819747499211669544) (lf 137451705696434) (lf 137451705696434)) (node (lf 6510288921) (lf 950360687853895722) (lf 6510288921) (lf 6510288921))) (node (node (lf 84122371432581) (lf 3211569) (lf 9445795906519405789222) (lf 84122371432581)) (node (lf 26941055131661) (lf 7379472327789397770256) (lf 26941055131661) (lf 26941055131661)) (node (lf 141300197728441) (lf 8265006131814288850990) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 6125057697579801018376) (lf 1876131) (lf 1876131))) (node (node (lf 44531361898505) (lf 3178857) (lf 7674692312553558081592) (lf 44531361898505)) (node (lf 105015105904807) (lf 92369177608216) (lf 105015105904807) (lf 105015105904807)) (node (lf 7969930299079227113608) (lf 116561118134336) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108407095464) (lf 828752495148040204) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 972878684850667668) (lf 1144021517937393688) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7852204053) (lf 9371702681051725103134) (lf 7852204053) (lf 7852204053)) (node (lf 114912858317001) (lf 14228062292) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 6936768483318561112078) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1335435) (lf 3252619) (lf 9002839860469435924516) (lf 1335435)) (node (lf 31338833158153) (lf 123156242071648) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823350956087) (lf 918826691282436136) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827037) (lf 1044951123838697520) (lf 1827037) (lf 1827037))) (node (node (lf 11476787339) (lf 3350935) (lf 9445579735936314867754) (lf 11476787339)) (node (lf 59926403915789) (lf 9371765723749927010320) (lf 59926403915789) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 11677958190) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 9445498652451324379144) (lf 7047258149) (lf 7047258149))) (node (node (lf 114358941237384) (lf 3424633) (lf 9445804923614265196600) (lf 114358941237384)) (node (lf 26941189333009) (lf 100065759117336) (lf 26941189333009) (lf 26941189333009)) (node (lf 59928551661581) (lf 9371864833728054919240) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 828759092217905164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 122058542669974) (lf 819749701120606252) (lf 122058542669974) (lf 122058542669974)) (node (lf 135802102669491) (lf 819742001653530654) (lf 135802102669491) (lf 135802102669491)) (node (lf 696403) (lf 950340894362599432) (lf 696403) (lf 696403)) (node (lf 113643749955258445950812216) (lf 9445669792535699652622) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11074084997) (lf 3293453) (lf 8707908128071660404772) (lf 11074084997)) (node (lf 128104447402121) (lf 6346364587667236257808) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200686117047) (lf 783720901484331052) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101305045) (lf 1062965523153518652) (lf 15101305045) (lf 15101305045))) (node (node (lf 81604190059559036492267526) (lf 3391821) (lf 7010591507102250238000) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 918813497142902800) (lf 1433647) (lf 1433647)) (node (lf 13490512007) (lf 9371864823832450269238) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 7674692286165279014920) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295441557) (lf 3506559) (lf 9445777904215524180028) (lf 14295441557)) (node (lf 97318390276241) (lf 900803496411463704) (lf 97318390276241) (lf 97318390276241)) (node (lf 1695823) (lf 139651399532616) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 882808885621522444) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 319523) (lf 107214061666350) (lf 319523) (lf 319523)) (node (lf 3825655849) (lf 900806795214782494) (lf 3825655849) (lf 3825655849)) (node (lf 8117540287063797563540) (lf 116010825220108) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 114852675792889672658419772) (lf 8707655917696434176020) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13355835527) (lf 3227941) (lf 7010591501604692099110) (lf 13355835527)) (node (lf 8560118009301034107016) (lf 7526983229984559317008) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 4362592317) (lf 918828890037256236) (lf 4362592317) (lf 4362592317)) (node (lf 106390194929471084095537232) (lf 1153051261139943532) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 96217938911367) (lf 3359063) (lf 9003083061446384140336) (lf 96217938911367)) (node (lf 61026049810447) (lf 1143993478646038544) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485861384) (lf 1144014369366966326) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15503777959) (lf 9445831918823750402056) (lf 15503777959) (lf 15503777959))) (node (node (lf 6715326495144419672198) (lf 878288798956634136) (lf 9445795929609149972560) (lf 6715326495144419672198)) (node (lf 1089971177395601554) (lf 1008889887736987672) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191291231262545068174) (lf 112158508515404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846315699) (lf 1071986461069115404) (lf 16846315699) (lf 16846315699))) (node (node (lf 1026913085091496068) (lf 13087801408) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115288719513) (lf 9371954882630858309662) (lf 106115288719513) (lf 106115288719513)) (node (lf 2023635) (lf 1044951121959649300) (lf 2023635) (lf 2023635)) (node (lf 141304358953199) (lf 9002893894868871446548) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 548875) (lf 70926620958785) (lf 8560081973902582349860) (lf 548875)) (node (lf 31338833174565) (lf 1144026468625399884) (lf 31338833174565) (lf 31338833174565)) (node (lf 1548349) (lf 7822284270745919422504) (lf 1548349) (lf 1548349)) (node (lf 15101272277) (lf 950373881993625642) (lf 15101272277) (lf 15101272277))) (node (node (lf 110512261177481) (lf 3277107) (lf 8707655929791062081578) (lf 110512261177481)) (node (lf 59926403964965) (lf 6715398548333900709904) (lf 59926403964965) (lf 59926403964965)) (node (lf 9445602264933595545776) (lf 8265042160611307880494) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892515) (lf 7674584199774221926408) (lf 1892515) (lf 1892515))) (node (node (lf 44531361882121) (lf 3342697) (lf 9002857885863061717048) (lf 44531361882121)) (node (lf 131404458746027) (lf 7527046284777389129752) (lf 131404458746027) (lf 131404458746027)) (node (lf 8560262142083443753096) (lf 123158187999296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 1062939679260966924) (lf 7449960491) (lf 7449960491))) (node (node (lf 14832607381) (lf 1008913529518686238) (lf 14832607381) (lf 14832607381)) (node (lf 7852040213) (lf 774706005379743774) (lf 7852040213) (lf 7852040213)) (node (lf 114912858284177) (lf 1144030862041350228) (lf 114912858284177) (lf 114912858284177)) (node (lf 16577880247) (lf 9002803819577788989454) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 8560136017098110894116) (lf 7158066364012550996100)) (node (lf 57728186064937) (lf 1335416) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638307647519) (lf 954855488301465640) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827019) (lf 1153037514895786032) (lf 1827019) (lf 1827019))) (node (node (lf 42332338626571) (lf 3506497) (lf 9445615764733333897258) (lf 42332338626571)) (node (lf 130304007577771) (lf 864770301345923088) (lf 130304007577771) (lf 130304007577771)) (node (lf 125907840344261) (lf 105565330604086) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 8560081958509419560968) (lf 7852564549) (lf 7852564549))) (node (node (lf 3422724115) (lf 3187075) (lf 9445588753031174275132) (lf 3422724115)) (node (lf 35737416572945) (lf 7379562404179991855128) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912724082885) (lf 927851482454802504) (lf 114912724082885) (lf 114912724082885)) (node (lf 130307900154029) (lf 1062946276330831884) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 4362330137) (lf 107213927415852) (lf 4362330137) (lf 4362330137)) (node (lf 101717107859607) (lf 7527136360068471586846) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728659) (lf 950357387037261832) (lf 1728659) (lf 1728659)) (node (lf 2056315) (lf 9445831922122285285390) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 9003074047650059616292) (lf 13221798021)) (node (lf 101716168319113) (lf 7526956208386795044880) (lf 101716168319113) (lf 101716168319113)) (node (lf 12819292335) (lf 8264961094718503436332) (lf 12819292335) (lf 12819292335)) (node (lf 1810645) (lf 950373883738456132) (lf 1810645) (lf 1810645))) (node (node (lf 81605370723245044590043142) (lf 3408207) (lf 9445561724836340236336) (lf 81605370723245044590043142)) (node (lf 61026184060971) (lf 116557896908816) (lf 61026184060971) (lf 61026184060971)) (node (lf 8486430125394151096454) (lf 116560447045686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 7674701293364533772296) (lf 7986815079) (lf 7986815079))) (node (node (lf 2080579607) (lf 734173610343907344) (lf 9445804925813288452156) (lf 2080579607)) (node (lf 864788446912544936) (lf 112160387203096) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 100949364644900102929465358) (lf 9371873843126332932172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 1098981670956531724) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 66524816023607) (lf 918821193455861790) (lf 66524816023607) (lf 66524816023607)) (node (lf 778329) (lf 129756532932620) (lf 778329) (lf 778329)) (node (lf 114852675792886373586534460) (lf 6936777493816350752788) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1122313) (lf 3211559) (lf 9445561719338782097446) (lf 1122313)) (node (lf 10994736874783114616866) (lf 711647914015047696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 35738222010417) (lf 8265096202707324796972) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564942032) (lf 639585914816921608) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7600770206283894702214) (lf 3318163) (lf 8707691962986127622194) (lf 7600770206283894702214)) (node (lf 61027123585039) (lf 7379409281792660979736) (lf 61027123585039) (lf 61027123585039)) (node (lf 114912455614601) (lf 8265042170506912530496) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004648) (lf 1062927584632881164) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3825410057) (lf 878301993096364056) (lf 9445831971600308535400) (lf 3825410057)) (node (lf 7852204083) (lf 139648178307096) (lf 7852204083) (lf 7852204083)) (node (lf 1712209) (lf 954876378753957966) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 1153055653616320524) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30239724199943) (lf 107215269625920) (lf 30239724199943) (lf 30239724199943)) (node (lf 105565532897432) (lf 86869741076510) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826967) (lf 950352990869733412) (lf 1826967) (lf 1826967)) (node (lf 140204310388927) (lf 9445831925420820168724) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 1204357) (lf 141304291655872) (lf 6789203550022498926628) (lf 1204357)) (node (lf 26940786663433) (lf 14228676692) (lf 26940786663433) (lf 26940786663433)) (node (lf 1423205656265465900) (lf 864783495753891880) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 15101272217) (lf 1098994318964588586) (lf 15101272217) (lf 15101272217))) (node (node (lf 7379454313395251101828) (lf 3359031) (lf 9445534699940041080874) (lf 7379454313395251101828)) (node (lf 33538393350181) (lf 783705508321542160) (lf 33538393350181) (lf 33538393350181)) (node (lf 1153027620096901296) (lf 8265096203806836424750) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990851) (lf 6789149491433807593480) (lf 1990851) (lf 1990851))) (node (node (lf 3288473609) (lf 3342701) (lf 8707746009480191049784) (lf 3288473609)) (node (lf 7010555477762724118670) (lf 774702706844860440) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 12885917760) (lf 15772262603) (lf 15772262603)) (node (lf 15906726059) (lf 1153012772662198284) (lf 15906726059) (lf 15906726059))) (node (node (lf 1802428) (lf 89620801880094) (lf 1802428) (lf 1802428)) (node (lf 1499191) (lf 8264925058224903012382) (lf 1499191) (lf 1499191)) (node (lf 123709085556881) (lf 123153624793184) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144050111280365750) (lf 9445561706144642564110) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 9445579732637779984420) (lf 2483101701)) (node (lf 101716168335525) (lf 17046986878) (lf 101716168335525) (lf 101716168335525)) (node (lf 11732417495893667069982) (lf 11275305000) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1126021967398977738) (lf 1062965522482430002) (lf 1126021967398977738) (lf 1126021967398977738))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 9003074050948594499626) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 8265042144118633463824) (lf 130304007577765) (lf 130304007577765)) (node (lf 7822338331541218279556) (lf 7527172402059630149686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 9445534681248343408648) (lf 16443580645) (lf 16443580645))) (node (node (lf 945853788350218387) (lf 3416479) (lf 9002893916859104002108) (lf 945853788350218387)) (node (lf 11215908654132547092496) (lf 105563317338136) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130306960662733) (lf 954873080219074632) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833036972) (lf 1098976173398310924) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 6510092319) (lf 878307492130979886) (lf 6510092319) (lf 6510092319)) (node (lf 105015642742935) (lf 864777997927317534) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762089264516544363790356) (lf 1004417075240370184) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089211) (lf 7674584206371291693076) (lf 2089211) (lf 2089211)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 6936741474914936373286) (lf 2617319431)) (node (lf 128105521225897) (lf 83572547584016) (lf 128105521225897) (lf 128105521225897)) (node (lf 17114325167) (lf 105564659515436) (lf 17114325167) (lf 17114325167)) (node (lf 1040479) (lf 1153037516237963332) (lf 1040479) (lf 1040479))) (node (node (lf 87420906365063) (lf 3539279) (lf 9445579739234849751088) (lf 87420906365063)) (node (lf 34637904994319) (lf 1008885489422041104) (lf 34637904994319) (lf 34637904994319)) (node (lf 40136939708425) (lf 123157516910646) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 8560226073697495678984) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268893331) (lf 878307490117713936) (lf 9445777905315035807806) (lf 10268893331)) (node (lf 864788446778294416) (lf 113259898847256) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 114912858300559) (lf 954875279510765644) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696787118) (lf 1153025966801928204) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 3020234789) (lf 1144021519950659638) (lf 3020234789) (lf 3020234789)) (node (lf 4362543145) (lf 8265096195010743402526) (lf 4362543145) (lf 4362543145)) (node (lf 974871) (lf 950352989393338382) (lf 974871) (lf 974871)) (node (lf 115457138711704186634747998) (lf 9445534687845413175316) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 79791760533807327459983364) (lf 3326247) (lf 8560136018197622521894) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 7084306408210998558736) (lf 11745468587) (lf 11745468587)) (node (lf 96718788228421268288241712) (lf 123156845821996) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876647) (lf 936823494652559368) (lf 876647) (lf 876647))) (node (node (lf 7600842271574514024582) (lf 3473761) (lf 9002857882564526833714) (lf 7600842271574514024582)) (node (lf 97318524510351) (lf 86871619387416) (lf 97318524510351) (lf 97318524510351)) (node (lf 114912455598217) (lf 9371846814931498893376) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757233557544) (lf 801722100888010764) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 101715094462613) (lf 918841536568459288) (lf 101715094462613) (lf 101715094462613)) (node (lf 3422855189) (lf 6420223629252828135454) (lf 3422855189) (lf 3422855189)) (node (lf 53331750412361) (lf 13825441870) (lf 53331750412361) (lf 53331750412361)) (node (lf 134706416615636) (lf 9002749776382260445198) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120682653817520134) (lf 918844288233209928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819341491) (lf 94569274638376) (lf 12819341491) (lf 12819341491)) (node (lf 9076798002143725928598) (lf 1153037514090479652) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9445881518900173848766) (lf 7674593222366639472676) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 9445534696641506197540) (lf 1204359)) (node (lf 57727112241161) (lf 15033720928) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953559213) (lf 7822338313941447966760) (lf 12953559213) (lf 12953559213)) (node (lf 1007709) (lf 950360688256548912) (lf 1007709) (lf 1007709))) (node (node (lf 1138699) (lf 3178813) (lf 9445561721537805353002) (lf 1138699)) (node (lf 59927477755949) (lf 8264961079325340647440) (lf 59927477755949) (lf 59927477755949)) (node (lf 1663171) (lf 123156980039726) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 9445480638052814864392) (lf 1876069) (lf 1876069))) (node (node (lf 114908697059465) (lf 3482023) (lf 9445777902016500924472) (lf 114908697059465)) (node (lf 8781505959233624260750) (lf 7379517368183718068248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1679437) (lf 1144019866925105216) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 1044928579017981964) (lf 16846250155) (lf 16846250155))) (node (node (lf 4228112407) (lf 13087604776) (lf 4228112407) (lf 4228112407)) (node (lf 93696104730989123407757334) (lf 7379517371482252951582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229322190992) (lf 17046683768) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 66528306077753) (lf 9002857862773317533710) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 8560226089090658467876) (lf 2483200005)) (node (lf 97318121824393) (lf 139651063988344) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953575583) (lf 7084333445201925619756) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 1044951124375568440) (lf 8389402717) (lf 8389402717))) (node (node (lf 1171471) (lf 3375433) (lf 6789203556619568693296) (lf 1171471)) (node (lf 1062946280693907620) (lf 9371846788543219826704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1630279) (lf 109963377180726) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 8707691939896383438856) (lf 15906676933) (lf 15906676933))) (node (node (lf 5704458261) (lf 3383707) (lf 9445669817824467091516) (lf 5704458261)) (node (lf 106114751783081) (lf 7527172385566955733016) (lf 106114751783081) (lf 106114751783081)) (node (lf 1062963875027697860) (lf 1008916276016054344) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 69826438094895) (lf 1062950674377408524) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6510092305) (lf 954870335063883822) (lf 6510092305) (lf 6510092305)) (node (lf 9076653869361651826838) (lf 7822320294045380313118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704738771093) (lf 116009617113100) (lf 134704738771093) (lf 134704738771093)) (node (lf 70926889558077) (lf 8707628896098669903892) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11208302727) (lf 3244321) (lf 8560081975002093977638) (lf 11208302727)) (node (lf 8560118009301034123428) (lf 6198817656675055681552) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 140200551768223) (lf 8265042159511796252716) (lf 140200551768223) (lf 140200551768223)) (node (lf 2089183) (lf 1153037517043269712) (lf 2089183) (lf 2089183))) (node (node (lf 113810124972175) (lf 3424597) (lf 9445615768031868780592) (lf 113810124972175)) (node (lf 25841409253391) (lf 9664692240) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259970569) (lf 12214796342) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 9445669789237164769288) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671546515) (lf 10939924496) (lf 9445795923012080205892) (lf 10671546515)) (node (lf 11289920813158002606098) (lf 954846692208443416) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 113813078204559) (lf 1008918475039309900) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1153035862406725644) (lf 7852679219) (lf 7852679219))) (node (node (lf 125905424130181) (lf 954870336271843392) (lf 125905424130181) (lf 125905424130181)) (node (lf 8120639529) (lf 9371900839435329765406) (lf 8120639529) (lf 8120639529)) (node (lf 1777863) (lf 950352989795991572) (lf 1777863) (lf 1777863)) (node (lf 115457101795695841518534718) (lf 9002839851673342902292) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 79791760605869320014209028) (lf 3309867) (lf 9445588740936546369574) (lf 79791760605869320014209028)) (node (lf 8633859947400709554314) (lf 756683910288834576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115691389105) (lf 1144008871808794668) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892581) (lf 6936615357632695353352) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854093) (lf 3195235) (lf 9445795913116475555890) (lf 26939175854093)) (node (lf 131403519221927) (lf 6715371531134182948888) (lf 131403519221927) (lf 131403519221927)) (node (lf 128107668971721) (lf 918839885421969472) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542568) (lf 1153002877057400844) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 119309428007061) (lf 89620399194136) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094107669) (lf 8264898036627138740254) (lf 4094107669) (lf 4094107669)) (node (lf 53331750395921) (lf 123159530176596) (lf 53331750395921) (lf 53331750395921)) (node (lf 134706416615636) (lf 6494019603950962294798) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 127005875298439) (lf 13423370312) (lf 127005875298439) (lf 127005875298439)) (node (lf 16845873323) (lf 95668786282536) (lf 16845873323) (lf 16845873323)) (node (lf 8120901717) (lf 950373881725190182) (lf 8120901717) (lf 8120901717)) (node (lf 70927023841377) (lf 6494019616045590200356) (lf 70927023841377) (lf 70927023841377)))))) (node (node (node (node (node (lf 155653) (lf 70926889590881) (lf 9445498667844487168036) (lf 155653)) (node (lf 8486322024707295297670) (lf 112163273244748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 137451705696426) (lf 9371765736944066543656) (lf 137451705696426) (lf 137451705696426)) (node (lf 8120901705) (lf 950362886877184042) (lf 8120901705) (lf 8120901705))) (node (node (lf 92918464454789) (lf 3260721) (lf 9445831935316424818726) (lf 92918464454789)) (node (lf 59926672416811) (lf 7527046280379342618640) (lf 59926672416811) (lf 59926672416811)) (node (lf 141300197728433) (lf 105564793733166) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925351) (lf 6493992579054663139336) (lf 1925351) (lf 1925351))) (node (node (lf 3288473615) (lf 3211625) (lf 8560136028093227171896) (lf 3288473615)) (node (lf 96218744414351) (lf 756688308335345688) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560226109437932765320) (lf 954868682172563520) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 846766893925957644) (lf 1925227) (lf 1925227))) (node (node (lf 7969822186296669536392) (lf 864780749256523806) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4093943829) (lf 6420241643651337650206) (lf 4093943829) (lf 4093943829)) (node (lf 123709085573325) (lf 14228095060) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800691) (lf 7010555459613533536270) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1597579) (lf 3285391) (lf 9445561718239270469668) (lf 1597579)) (node (lf 57728185999397) (lf 123158389555296) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356146207) (lf 113260972589096) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810643) (lf 1062965522348212272) (lf 1810643) (lf 1810643))) (node (node (lf 13624270987) (lf 3375425) (lf 8707718980185845383210) (lf 13624270987)) (node (lf 59927477723149) (lf 7527136352371890192400) (lf 59927477723149) (lf 59927477723149)) (node (lf 97926681115941660810297348) (lf 139649654702126) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 6789194527430081380360) (lf 7852630117) (lf 7852630117))) (node (node (lf 936845489248256136) (lf 3449251) (lf 9445831945212029468728) (lf 936845489248256136)) (node (lf 35737416622097) (lf 819738703118647320) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114947140) (lf 7822347338732888768584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590572) (lf 846773490995822604) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 122058542669966) (lf 954870334929666092) (lf 122058542669966) (lf 122058542669966)) (node (lf 105015777091751) (lf 819742001921966110) (lf 105015777091751) (lf 105015777091751)) (node (lf 1745107) (lf 950349690455752712) (lf 1745107) (lf 1745107)) (node (lf 113643491687329514818043960) (lf 9003056021156922195982) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 13221568645) (lf 3326221) (lf 9003056033251550101540) (lf 13221568645)) (node (lf 101716705222821) (lf 6420151563962208682000) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115691307167) (lf 9371729710346070769708) (lf 106115691307167) (lf 106115691307167)) (node (lf 15101305037) (lf 1153037515701092412) (lf 15101305037) (lf 15101305037))) (node (node (lf 81605370651179753903570950) (lf 3457357) (lf 8560118009296671146032) (lf 81605370651179753903570950)) (node (lf 26941189349415) (lf 9371864802941729341456) (lf 26941189349415) (lf 26941189349415)) (node (lf 15503843527) (lf 8265069186607118663734) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 8560136001704948105224) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235077) (lf 3539327) (lf 8781713131959281877052) (lf 117108257235077)) (node (lf 106114751766673) (lf 900803496679899160) (lf 106114751766673) (lf 106114751766673)) (node (lf 61028331806735) (lf 109959485259848) (lf 61028331806735) (lf 61028331806735)) (node (lf 131407411798191) (lf 936852081955274764) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 352291) (lf 864791194952532022) (lf 352291) (lf 352291)) (node (lf 3825655833) (lf 9371846796239801221150) (lf 3825655833) (lf 3825655833)) (node (lf 9003002018649834406036) (lf 116011093688332) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 114852675792889672658288700) (lf 9002803822876323872788) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 8560118003799113007142) (lf 11208417415)) (node (lf 1400875) (lf 7822131135164449013776) (lf 1400875) (lf 1400875)) (node (lf 35738356228145) (lf 9371864818334892130348) (lf 35738356228145) (lf 35738356228145)) (node (lf 9445746397716005191888) (lf 1153051261945249900) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 113810124955783) (lf 3424599) (lf 9445831940813982957616) (lf 113810124955783)) (node (lf 34637770711055) (lf 6198817661073102192664) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147973) (lf 7527172407557188288576) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 738668406630367244) (lf 1908841) (lf 1908841))) (node (node (lf 1253401) (lf 878294296514854936) (lf 9445831958406169002064) (lf 1253401)) (node (lf 4094107699) (lf 9371954879332323426328) (lf 4094107699) (lf 4094107699)) (node (lf 8781650092566125297806) (lf 1144026463994839116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007157) (lf 1099008059235991564) (lf 2007157) (lf 2007157))) (node (node (lf 1026915284114751620) (lf 105564055994432) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 101717107875993) (lf 10604183582) (lf 101717107875993) (lf 101717107875993)) (node (lf 1728663) (lf 1062965520469164052) (lf 1728663) (lf 1728663)) (node (lf 141304358953151) (lf 9002947938064399990804) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358772929) (lf 8707655926492527198244) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 13826023502) (lf 22542605918217) (lf 22542605918217)) (node (lf 8389140541) (lf 8265006128515753967656) (lf 8389140541) (lf 8389140541)) (node (lf 14564368585) (lf 1044951123436044330) (lf 14564368585) (lf 14564368585))) (node (node (lf 110512261243017) (lf 3375413) (lf 9002803834970951778346) (lf 110512261243017)) (node (lf 33538124898317) (lf 8264925050528321617936) (lf 33538124898317) (lf 33538124898317)) (node (lf 1153027620231151800) (lf 900815591307804718) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 8560027915313891016712) (lf 1990891) (lf 1990891))) (node (node (lf 3288473613) (lf 3178861) (lf 9445579743632896262200) (lf 3288473613)) (node (lf 131403384971407) (lf 7600833261072361553944) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663051) (lf 1008911877701107776) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1153011673150554124) (lf 16040960235) (lf 16040960235))) (node (node (lf 1540244) (lf 10940039198) (lf 1540244) (lf 1540244)) (node (lf 11363716799950966112276) (lf 9371720695450234617886) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709085573265) (lf 15033368672) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114783975) (lf 6936804512115580141582) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8707709969688055742500) (lf 1089541)) (node (lf 57727649128457) (lf 1597560) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216672815) (lf 123156577386536) (lf 69823216672815) (lf 69823216672815)) (node (lf 1728715) (lf 1153044111965552688) (lf 1728715) (lf 1728715))) (node (node (lf 42334217707533) (lf 3522881) (lf 9445669807928862441514) (lf 42334217707533)) (node (lf 103915460059301) (lf 864770301614358544) (lf 103915460059301) (lf 103915460059301)) (node (lf 117111478853765) (lf 864791192066850870) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 8707655911099364409352) (lf 7852564517) (lf 7852564517))) (node (node (lf 10134659219) (lf 3219847) (lf 7674728343549600366652) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 7527136356769936703512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130306155323595) (lf 927851482723237960) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307833233612) (lf 1098975073886666764) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 6509813785) (lf 1144008874291871788) (lf 6509813785) (lf 6509813785)) (node (lf 135802102669479) (lf 7822284265248361283614) (lf 135802102669479) (lf 135802102669479)) (node (lf 1744981) (lf 950360685572194312) (lf 1744981) (lf 1744981)) (node (lf 8523849851) (lf 6567779561946705330196) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 882795696851320965) (lf 3293455) (lf 9445795905419894161444) (lf 882795696851320965)) (node (lf 128105521160357) (lf 7600743184681767469072) (lf 128105521160357) (lf 128105521160357)) (node (lf 12819292319) (lf 100067101294636) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 1044951125180874820) (lf 1810637) (lf 1810637))) (node (node (lf 87420906365067) (lf 3440975) (lf 7010609521500759752752) (lf 87420906365067)) (node (lf 34637904994343) (lf 954842293893496848) (lf 34637904994343) (lf 34637904994343)) (node (lf 1646665) (lf 954863184614424630) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 9445588724443871952904) (lf 7047274567) (lf 7047274567))) (node (node (lf 1677910023) (lf 878288798419763216) (lf 9445831947411052724284) (lf 1677910023)) (node (lf 797232803100295312) (lf 918817894920978456) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 100949364644900102929432590) (lf 8265096220299510841420) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144045712696983758) (lf 1153024867290284044) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 31339772715033) (lf 918821193724297246) (lf 31339772715033) (lf 31339772715033)) (node (lf 729159) (lf 134154579509260) (lf 729159) (lf 729159)) (node (lf 2089087) (lf 7674647256766074994708) (lf 2089087) (lf 2089087)))) (node (node (node (lf 22541666230281) (lf 3227943) (lf 7010609516003201613862) (lf 22541666230281)) (node (lf 90068884478223274941366282) (lf 711647914283483152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362575929) (lf 116559775957036) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564909264) (lf 792708304429219848) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 7600842263877932630150) (lf 3375457) (lf 9002839868166017318962) (lf 7600842263877932630150)) (node (lf 91277957880799342247591950) (lf 7526983234382605828120) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147913) (lf 109964048269376) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282128667113555558440) (lf 1152999578522468364) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5972893705) (lf 864780748853870616) (lf 9445831973799331790956) (lf 5972893705)) (node (lf 4094058533) (lf 83571206193176) (lf 4094058533) (lf 4094058533)) (node (lf 44535523156041) (lf 123159127523406) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389599349) (lf 6493992582353198022670) (lf 8389599349) (lf 8389599349))) (node (node (lf 88858040197222780681601030) (lf 1144019869408149568) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 101717040758936) (lf 1144001175227400222) (lf 101717040758936) (lf 101717040758936)) (node (lf 2023623) (lf 950356289404665892) (lf 2023623) (lf 2023623)) (node (lf 9445881521099734106334) (lf 6494001601647080685604) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335429) (lf 141304291655872) (lf 6936777502612443775012) (lf 1335429)) (node (lf 57727649128487) (lf 116561319755860) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953559213) (lf 9371810772940340330536) (lf 12953559213) (lf 12953559213)) (node (lf 14564270233) (lf 1153037514493132842) (lf 14564270233) (lf 14564270233))) (node (node (lf 7379454317793297612932) (lf 3408183) (lf 6936804527508742930474) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 9371729694952907980816) (lf 26941055082509) (lf 26941055082509)) (node (lf 565315) (lf 116559910174766) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 6936723444023752441864) (lf 1990819) (lf 1990819))) (node (node (lf 5435957257) (lf 3285391) (lf 9002893914660080746552) (lf 5435957257)) (node (lf 8781505959783715651750) (lf 9371720692151699734552) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 139650862661696) (lf 13758980235) (lf 13758980235)) (node (lf 16846282987) (lf 792726996127137804) (lf 16846282987) (lf 16846282987))) (node (node (lf 14765490324) (lf 918841537642201128) (lf 14765490324) (lf 14765490324)) (node (lf 31339772796967) (lf 95668115193886) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085524113) (lf 1144037459111116896) (lf 123709085524113) (lf 123709085524113)) (node (lf 70926621139049) (lf 7010609502809062080526) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 8707718976887310499876) (lf 4630585349)) (node (lf 92919941079177) (lf 17047249022) (lf 92919941079177) (lf 92919941079177)) (node (lf 11732696719620923899950) (lf 139649252048936) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1810525) (lf 1153037515030003762) (lf 1810525) (lf 1810525))) (node (node (lf 9887797121270329483274) (lf 3227973) (lf 9445795908718429044778) (lf 9887797121270329483274)) (node (lf 130304812916909) (lf 109960827043856) (lf 130304812916909) (lf 130304812916909)) (node (lf 8412634141899923931268) (lf 7600959378354602573878) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 6936804508817045258248) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 3441021) (lf 9445615774628938547260) (lf 1220629)) (node (lf 97318524526761) (lf 864774699392434200) (lf 97318524526761) (lf 97318524526761)) (node (lf 130306960629957) (lf 9371900862525073948744) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 1153019369732063244) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 4362280977) (lf 900827139535339566) (lf 4362280977) (lf 4362280977)) (node (lf 7010591510958326464662) (lf 864777998195752990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762974726248130400632852) (lf 1153037512211431432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056435) (lf 9002749779680795328532) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617368583) (lf 3522841) (lf 8707628905994274553894) (lf 2617368583)) (node (lf 128104984289417) (lf 684626316250775568) (lf 128104984289417) (lf 128104984289417)) (node (lf 17114325151) (lf 864785694508711980) (lf 17114325151) (lf 17114325151)) (node (lf 778271) (lf 1044951125986181200) (lf 778271) (lf 778271))) (node (node (lf 96216999387271) (lf 3293521) (lf 9002866888664269963312) (lf 96216999387271)) (node (lf 61027123601455) (lf 1008885489690476560) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729259986953) (lf 1008906380142968886) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 8707800026287440527368) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671562903) (lf 900827137522073616) (lf 9445669822222513602628) (lf 10671562903)) (node (lf 1466419) (lf 8265096191712208519192) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 9371900864724097204300) (lf 131405666967751) (lf 131405666967751)) (node (lf 1144045712428351662) (lf 1098986069003108364) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362543129) (lf 116558836432926) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038938879508502) (lf 950356287928270862) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 115457138711704186634616894) (lf 6936804515414115024916) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 79791760605864921497911300) (lf 3162411) (lf 8707709970787567370278) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 7527028265980833103888) (lf 11611234443) (lf 11611234443)) (node (lf 106115691421881) (lf 11543707692) (lf 106115691421881) (lf 106115691421881)) (node (lf 942187) (lf 1062924286097981448) (lf 942187) (lf 942187))) (node (node (lf 1187857) (lf 3490145) (lf 9445579740334361378866) (lf 1187857)) (node (lf 131403519221931) (lf 711652312061558808) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107668906181) (lf 8265060184905422045248) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108608430249) (lf 828743699054886924) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 101715094462601) (lf 954870333587488792) (lf 101715094462601) (lf 101715094462601)) (node (lf 7852154917) (lf 6715371534432717832222) (lf 7852154917) (lf 7852154917)) (node (lf 53331750412305) (lf 139651802185806) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443654372) (lf 9445471634152094990350) (lf 16443654372) (lf 16443654372))) (node (node (lf 88859811120685952352403462) (lf 927851487487967304) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819341483) (lf 6715398561528040243240) (lf 12819341483) (lf 12819341483)) (node (lf 1777753) (lf 1153044111160246308) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 8560036937906308562980) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 6936804524210208047140) (lf 1335431)) (node (lf 31339370061861) (lf 15033983072) (lf 31339370061861) (lf 31339370061861)) (node (lf 1564735) (lf 8265060171711282511912) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 1004406082808283184) (lf 680011) (lf 680011))) (node (node (lf 1006739467) (lf 3195197) (lf 7010609518202224869418) (lf 1006739467)) (node (lf 59926672416781) (lf 100065222246416) (lf 59926672416781) (lf 59926672416781)) (node (lf 1613893) (lf 1008901982096457774) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 6789167505832317108232) (lf 7315726437) (lf 7315726437))) (node (node (lf 114910844559503) (lf 3252619) (lf 8781713129760258621496) (lf 114910844559503)) (node (lf 1450033) (lf 7527091320773662916632) (lf 1450033) (lf 1450033)) (node (lf 59928820162629) (lf 8265060189303468556360) (lf 59928820162629) (lf 59928820162629)) (node (lf 15772246187) (lf 1062942977795899404) (lf 15772246187) (lf 15772246187))) (node (node (lf 4228112399) (lf 107213658980392) (lf 4228112399) (lf 4228112399)) (node (lf 105015777091763) (lf 7527091324072197799966) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322158224) (lf 17046683772) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 70926621024313) (lf 9445579720543152078862) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 8707800041680603316260) (lf 4630683653)) (node (lf 128104984289447) (lf 139651063988348) (lf 128104984289447) (lf 128104984289447)) (node (lf 17114341567) (lf 7527055302971760164908) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 1062965522885083192) (lf 6241820749) (lf 6241820749))) (node (node (lf 25840603766799) (lf 3408201) (lf 9002812845468741419056) (lf 25840603766799)) (node (lf 1062952877965025450) (lf 8265060158517142978576) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 5302198343) (lf 9371846809433940754486) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 9002839845076273135624) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268876947) (lf 3408255) (lf 8707908141265799938108) (lf 10268876947)) (node (lf 97318524493969) (lf 7822320290746845429784) (lf 97318524493969) (lf 97318524493969)) (node (lf 1062970472298815690) (lf 9371954905720602493000) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13503584176538450182190) (lf 1098979471933243404) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1297071879068254224) (lf 11678277678) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 9076653868811560468630) (lf 8265042151815214858270) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134705007206549) (lf 116009885581324) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926889492541) (lf 9445498659048394145812) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13355786375) (lf 3277089) (lf 9002803832771928522790) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 6715326490739862650896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371810785588483047582) (lf 109962706092076) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1826975) (lf 1099005866588143720) (lf 1826975) (lf 1826975))) (node (node (lf 113811198713999) (lf 3473749) (lf 9003056039848619868208) (lf 113811198713999)) (node (lf 61026049810471) (lf 139647641436176) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729796874249) (lf 12214829110) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 9003056017858387312648) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671546503) (lf 13087408144) (lf 9445804930211334963268) (lf 10671546503)) (node (lf 12282388627) (lf 9371900836136794882072) (lf 12282388627) (lf 12282388627)) (node (lf 131405532717199) (lf 9371954907919625748556) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846332147) (lf 1062977062656868364) (lf 16846332147) (lf 16846332147))) (node (node (lf 774711505958748292) (lf 1008911880586788928) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8120639513) (lf 123155906297886) (lf 8120639513) (lf 8120639513)) (node (lf 2023641) (lf 950356288330924052) (lf 2023641) (lf 2023641)) (node (lf 141304358985975) (lf 9445561709443177447444) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 84122371432583) (lf 3326251) (lf 9445615762534310641702) (lf 84122371432583)) (node (lf 1417261) (lf 756683910557270032) (lf 1417261) (lf 1417261)) (node (lf 141300197744825) (lf 8264961095818015064110) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925349) (lf 7674485120582419595272) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898509) (lf 3228003) (lf 9445804920315730313266) (lf 44531361898509)) (node (lf 105015240155279) (lf 7084306412609045069848) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311039013001) (lf 9371864829330008408128) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 747687700647411724) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 119309428007049) (lf 107212585238552) (lf 119309428007049) (lf 119309428007049)) (node (lf 7852236857) (lf 92369580261406) (lf 7852236857) (lf 7852236857)) (node (lf 53331750363153) (lf 1008922872817385556) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443539668) (lf 6936741461720796839950) (lf 16443539668) (lf 16443539668))) (node (node (lf 6715398561535624495238) (lf 927853686511222860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12819259563) (lf 783718702461075496) (lf 12819259563) (lf 12819259563)) (node (lf 5973385241) (lf 1153037514224697382) (lf 5973385241) (lf 5973385241)) (node (lf 70927023841345) (lf 6789167521225479897124) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 90119) (lf 70926889590849) (lf 6789194542823244169252) (lf 90119)) (node (lf 1384489) (lf 112163273277516) (lf 1384489) (lf 1384489)) (node (lf 137451571396778) (lf 7379562412976084877352) (lf 137451571396778) (lf 137451571396778)) (node (lf 5973286937) (lf 950363986388828202) (lf 5973286937) (lf 5973286937))) (node (node (lf 92919001391241) (lf 3309873) (lf 6789194546121779052586) (lf 92919001391241)) (node (lf 33538124898341) (lf 94567664025616) (lf 33538124898341) (lf 33538124898341)) (node (lf 141300197695665) (lf 864786794020339758) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990887) (lf 6789140484234552836104) (lf 1990887) (lf 1990887))) (node (node (lf 1140957193) (lf 3228009) (lf 8707709980683172020280) (lf 1140957193)) (node (lf 131403384971431) (lf 6420241640352802766872) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262138234951729288) (lf 954868682440998976) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 936838887815544844) (lf 7449976939) (lf 7449976939))) (node (node (lf 972878684850667656) (lf 878307491057238046) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 7852236837) (lf 6715389548831227346974) (lf 7852236837) (lf 7852236837)) (node (lf 114912858316945) (lf 139652204838996) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800631) (lf 8707655914397899292686) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335443) (lf 3293443) (lf 7010609514903689986084) (lf 1335443)) (node (lf 57727112224777) (lf 1144037461594194016) (lf 57727112224777) (lf 57727112224777)) (node (lf 69823350956079) (lf 116559507521576) (lf 69823350956079) (lf 69823350956079)) (node (lf 1810635) (lf 1098994319367241776) (lf 1810635) (lf 1810635))) (node (node (lf 13624500363) (lf 3408193) (lf 9002866885365735079978) (lf 13624500363)) (node (lf 97318390292645) (lf 8265006115321614434320) (lf 97318390292645) (lf 97318390292645)) (node (lf 97926681115943859833552900) (lf 95665834098734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693637) (lf 6936768480020026228744) (lf 7315693637) (lf 7315693637))) (node (node (lf 114361021636750) (lf 3506553) (lf 8707718990081450033212) (lf 114361021636750)) (node (lf 35737416605737) (lf 819738703387082776) (lf 35737416605737) (lf 35737416605737)) (node (lf 100344827939109294114947084) (lf 8265069196502723313736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 855780690384781324) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 999903581552427150) (lf 11544059948) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015777091735) (lf 9371765731446508404766) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728707) (lf 950352988990685192) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445145505848) (lf 9003074035555431710734) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 11074183301) (lf 3162383) (lf 9445777891021384646692) (lf 11074183301)) (node (lf 97318121808009) (lf 6715299469142098378768) (lf 97318121808009) (lf 97318121808009)) (node (lf 140200686117039) (lf 7527091331768779194412) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843421) (lf 1153044112770859068) (lf 1843421) (lf 1843421))) (node (node (lf 81605370723237347941498886) (lf 3490125) (lf 8707691961886615994416) (lf 81605370723237347941498886)) (node (lf 34637904994347) (lf 113259361976336) (lf 34637904994347) (lf 34637904994347)) (node (lf 13893165191) (lf 113261912113206) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 8707709954294892953608) (lf 1892455) (lf 1892455))) (node (node (lf 14295408773) (lf 734170311808974864) (lf 9003074060844199149628) (lf 14295408773)) (node (lf 106114751733905) (lf 9371846792941266337816) (lf 106114751733905) (lf 106114751733905)) (node (lf 100949364644900102929465414) (lf 1144024264971583560) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203773452495) (lf 1044938474622779404) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 417827) (lf 918841538581725238) (lf 417827) (lf 417827)) (node (lf 8120639543) (lf 8265060166213724373022) (lf 8120639543) (lf 8120639543)) (node (lf 9002984002601856041108) (lf 116011630624780) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 114852675792889672121417788) (lf 9445525680646158417940) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 8707691956389057855526) (lf 13356032135)) (node (lf 58827026571307) (lf 8264852992934283558928) (lf 58827026571307) (lf 58827026571307)) (node (lf 4362592313) (lf 113261241024556) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764496) (lf 1153055659186454644) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 113811198828687) (lf 3473751) (lf 6936804531906789441586) (lf 113811198828687)) (node (lf 61027123585063) (lf 6346391613663047041048) (lf 61027123585063) (lf 61027123585063)) (node (lf 110514274869385) (lf 7600959383852160712768) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 792711602964119564) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1677893641) (lf 774708756306296856) (lf 9003074085033454960744) (lf 1677893641)) (node (lf 3825623077) (lf 10201530392) (lf 3825623077) (lf 3825623077)) (node (lf 8781650092566125265038) (lf 1144026463994871884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306159701) (lf 1153051255569743884) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1368103) (lf 107215269593152) (lf 1368103) (lf 1368103)) (node (lf 106115288604825) (lf 10604216350) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827015) (lf 1153044110086504468) (lf 1827015) (lf 1827015)) (node (lf 141304358887615) (lf 9003074038853966594068) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1106053) (lf 17249059040) (lf 9002803831672416895012) (lf 1106053)) (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 68723839311917) (lf 105564391079976) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564368537) (lf 1062965521945559082) (lf 14564368537) (lf 14564368537))) (node (node (lf 6198790635083801870468) (lf 3506485) (lf 9445525692740786323498) (lf 6198790635083801870468)) (node (lf 59927477723179) (lf 95667175669776) (lf 59927477723179) (lf 59927477723179)) (node (lf 1153027620231151792) (lf 8265060175009817395246) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925315) (lf 9445471630853560107016) (lf 1925315) (lf 1925315))) (node (node (lf 5435957261) (lf 3244397) (lf 9002866893062316474424) (lf 5435957261)) (node (lf 131404458746023) (lf 8264916047727113371672) (lf 131404458746023) (lf 131404458746023)) (node (lf 5302231115) (lf 1008911877969543232) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 846767993437601804) (lf 16846266603) (lf 16846266603))) (node (node (lf 1802388) (lf 13087522846) (lf 1802388) (lf 1802388)) (node (lf 11363716797751540088852) (lf 7084333437505344225310) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 123709085556937) (lf 15033401440) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783927) (lf 8707691943194918322190) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 872488965) (lf 3547567) (lf 8781496945983028166692) (lf 872488965)) (node (lf 57728185999369) (lf 1335420) (lf 57728185999369) (lf 57728185999369)) (node (lf 69823216672799) (lf 1008898683830009896) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056403) (lf 950367285460631602) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 8707908131370195288106) (lf 9887652990688889487364)) (node (lf 130303739125925) (lf 9371810759746200797200) (lf 130303739125925) (lf 130303739125925)) (node (lf 125908377247941) (lf 864791192335286326) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 9002803816279254106120) (lf 6778560549) (lf 6778560549))) (node (node (lf 12013707411) (lf 3375485) (lf 8560172059089269456956) (lf 12013707411)) (node (lf 11215908654132681343016) (lf 7822284261949826400280) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 130305886871749) (lf 8265096218100487585864) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307833233580) (lf 1153018270220419084) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 4362330129) (lf 1144021519279570988) (lf 4362330129) (lf 4362330129)) (node (lf 105015642841255) (lf 8265006123018195828766) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 950367282642059272) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114816755) (lf 6789140490831622602772) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1105927) (lf 3375385) (lf 9445804912619148918820) (lf 1105927)) (node (lf 128104447385737) (lf 7822104113566684741648) (lf 128104447385737) (lf 128104447385737)) (node (lf 17114325175) (lf 9371765739143089799212) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 1062965523690389572) (lf 794719) (lf 794719))) (node (node (lf 96216999387275) (lf 3457359) (lf 8707709976285125509168) (lf 96216999387275)) (node (lf 26941189316623) (lf 954842294161932304) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535120453701) (lf 954863184882860086) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535))) (node (node (lf 3691192343) (lf 878294295977984016) (lf 9002893917958615629886) (lf 3691192343)) (node (lf 864788446912544912) (lf 918817895189413912) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 100949364644899552838074382) (lf 116561923440716) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983726) (lf 1062953972912341004) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1466531) (lf 12215148598) (lf 1466531) (lf 1466531)) (node (lf 66524279136297) (lf 9371864810638310735902) (lf 66524279136297) (lf 66524279136297)) (node (lf 974937) (lf 140751649374220) (lf 974937) (lf 974937)) (node (lf 70927023726655) (lf 8707664924895688933396) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 40133852274697) (lf 3260711) (lf 7231970444888118886438) (lf 40133852274697)) (node (lf 10994736873683535806474) (lf 9371657637358869921808) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 4362575921) (lf 954857687056285740) (lf 4362575921) (lf 4362575921)) (node (lf 843877) (lf 828737101985054728) (lf 843877) (lf 843877))) (node (node (lf 7600842271574581174410) (lf 3408225) (lf 9445561725935851864114) (lf 7600842271574581174410)) (node (lf 97318524510375) (lf 7822131139562495524888) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311039013061) (lf 900825486644019264) (lf 119311039013061) (lf 119311039013061)) (node (lf 108807751456828358694338600) (lf 765693303332175884) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 84628054252196339615170568) (lf 878307490654584856) (lf 9445831974898843418734) (lf 84628054252196339615170568)) (node (lf 4094058517) (lf 1143997876692516888) (lf 4094058517) (lf 4094058517)) (node (lf 53331750412365) (lf 1008919574282502222) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121131093) (lf 6936714440123032567822) (lf 8121131093) (lf 8121131093))) (node (node (lf 88859811120685952419553314) (lf 1144021520621748288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 864792845495894168) (lf 1144001175227432990) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1630359) (lf 950367284521107492) (lf 1630359) (lf 1630359)) (node (lf 9445881521099733975230) (lf 6789149506826970382372) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 141304291655872) (lf 7674647265562168016932) (lf 1597573)) (node (lf 31338833174537) (lf 116561319788628) (lf 31338833174537) (lf 31338833174537)) (node (lf 1581245) (lf 7822320299542938452008) (lf 1581245) (lf 1581245)) (node (lf 778333) (lf 1153044111562899498) (lf 778333) (lf 778333))) (node (node (lf 7379454317793767399558) (lf 3424567) (lf 8707691958588081111082) (lf 7379454317793767399558)) (node (lf 59926672416805) (lf 7084369458605781860368) (lf 59926672416805) (lf 59926672416805)) (node (lf 1614019) (lf 954858786567913518) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 7674593206973476683784) (lf 1597603) (lf 1597603))) (node (node (lf 44533509398537) (lf 3309935) (lf 9445615772429915291704) (lf 44533509398537)) (node (lf 8781505959783715651726) (lf 95667712540696) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893197963) (lf 105561438748736) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 828755793682972684) (lf 16040943819) (lf 16040943819))) (node (node (lf 14765490324) (lf 1008898686447255592) (lf 14765490324) (lf 14765490324)) (node (lf 34638307680295) (lf 783713204634501150) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322191048) (lf 1144037459111149664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926621122665) (lf 8560136005003482988558) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 2483134469) (lf 3260681) (lf 9445588739837034741796) (lf 2483134469)) (node (lf 128104447402149) (lf 10939760760) (lf 128104447402149) (lf 128104447402149)) (node (lf 12953575607) (lf 92367299215400) (lf 12953575607) (lf 12953575607)) (node (lf 6510321749) (lf 1153044112099770418) (lf 6510321749) (lf 6510321749))) (node (node (lf 9887797121270128132100) (lf 3293509) (lf 9445804915917683802154) (lf 9887797121270128132100)) (node (lf 130304812884133) (lf 900799098364952592) (lf 130304812884133) (lf 130304812884133)) (node (lf 8412670170696942895236) (lf 7822320307239519846454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 7674674271766769500168) (lf 15638241445) (lf 15638241445))) (node (node (lf 46730922074131) (lf 3506557) (lf 8560226102284798001212) (lf 46730922074131)) (node (lf 106114751783085) (lf 864774699660869656) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898132676) (lf 123158724870216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307430383788) (lf 846777889042399244) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 6509764625) (lf 918841538044854318) (lf 6509764625) (lf 6509764625)) (node (lf 9076653869361651925158) (lf 7527172388865490616350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974708232082422267924) (lf 116008409006092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056427) (lf 9445471637450629873684) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 9445498668943998795814) (lf 9597689991)) (node (lf 128105521160329) (lf 684626316519211024) (lf 128105521160329) (lf 128105521160329)) (node (lf 140200551833775) (lf 7527172396562072010796) (lf 140200551833775) (lf 140200551833775)) (node (lf 1843423) (lf 1062965524495695952) (lf 1843423) (lf 1843423))) (node (node (lf 113809185431687) (lf 3375445) (lf 9445588746434104508464) (lf 113809185431687)) (node (lf 61026184060943) (lf 9371954874934276915216) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874309) (lf 1008906380411404342) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 8781587002582412951560) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268893319) (lf 918841536031588368) (lf 9003056050843736145988) (lf 10268893319)) (node (lf 3691405331) (lf 116558433779736) (lf 3691405331) (lf 3691405331)) (node (lf 114912858267791) (lf 123158993305676) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372022478413690945710) (lf 1153029265336860684) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 95119098552453) (lf 918841539252813888) (lf 95119098552453) (lf 95119098552453)) (node (lf 8120705081) (lf 954849990474891294) (lf 8120705081) (lf 8120705081)) (node (lf 1777875) (lf 950362884998135822) (lf 1777875) (lf 1777875)) (node (lf 115457138711704186097745982) (lf 7231952420594004721684) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 79791760605869319544422404) (lf 3195179) (lf 9445579733737291612198) (lf 79791760605869319544422404)) (node (lf 15772000427) (lf 8264898028930557345808) (lf 15772000427) (lf 15772000427)) (node (lf 106115691421873) (lf 11543740460) (lf 106115691421873) (lf 106115691421873)) (node (lf 876611) (lf 1152996279987568648) (lf 876611) (lf 876611))) (node (node (lf 9346855575561) (lf 3514795) (lf 9002947954557074407474) (lf 9346855575561)) (node (lf 105015240155303) (lf 711652312329994264) (lf 105015240155303) (lf 105015240155303)) (node (lf 119310502109321) (lf 112163071557696) (lf 119310502109321) (lf 119310502109321)) (node (lf 128108474212521) (lf 1062930883167813644) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101715094446217) (lf 1008913529116033048) (lf 101715094446217) (lf 101715094446217)) (node (lf 7852154901) (lf 7379454321087469649950) (lf 7852154901) (lf 7852154901)) (node (lf 53331750395977) (lf 113258020143182) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443654356) (lf 6494001589552452780046) (lf 16443654356) (lf 16443654356))) (node (node (lf 100617059377319) (lf 1008916280780783688) (lf 100617059377319) (lf 100617059377319)) (node (lf 12685041835) (lf 7084333443002902364200) (lf 12685041835) (lf 12685041835)) (node (lf 6510288981) (lf 950352991003951142) (lf 6510288981) (lf 6510288981)) (node (lf 2105473) (lf 8707610890496253411364) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597575) (lf 3195139) (lf 8560118002699601379364) (lf 1597575)) (node (lf 26940786647049) (lf 123156242038880) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356211759) (lf 112161460944936) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007691) (lf 950367285326413872) (lf 1007691) (lf 1007691))) (node (node (lf 2885787659) (lf 3162431) (lf 8560136020396645777450) (lf 2885787659)) (node (lf 33538124849165) (lf 819734305072136208) (lf 33538124849165) (lf 33538124849165)) (node (lf 46734412161093) (lf 1008901982364893230) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 7674611221371986198536) (lf 7852597349) (lf 7852597349))) (node (node (lf 114910844559497) (lf 3375481) (lf 9003074058645175894072) (lf 114910844559497)) (node (lf 35737416622125) (lf 7822239225953552613400) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535388872717) (lf 112163608428616) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1098971775351734284) (lf 1941613) (lf 1941613))) (node (node (lf 86441664369572064459407374) (lf 107213659013160) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107957927) (lf 8264961087021922041886) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229187940496) (lf 116009886015530) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 113643749955258445950943320) (lf 9002866869972572291086) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 9002947946860493013028) (lf 4630814725)) (node (lf 101716168335497) (lf 5829855753602429288464) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691372719) (lf 8264925065921484406828) (lf 106115691372719) (lf 106115691372719)) (node (lf 8389369941) (lf 1098979471933464632) (lf 8389369941) (lf 8389369941))) (node (node (lf 43432789811215) (lf 3424585) (lf 9445534703238575964208) (lf 43432789811215)) (node (lf 1062952877763674276) (lf 112159850332176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13893181639) (lf 8265060179407863906358) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 9445561702846107680776) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295408787) (lf 3441023) (lf 8781695117560772362300) (lf 14295408787)) (node (lf 106114751783057) (lf 8265042148516679974936) (lf 106114751783057) (lf 106114751783057)) (node (lf 1062970472097464516) (lf 13422755912) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503516619794991923246) (lf 1153022668266995724) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1297089471254298640) (lf 13087653934) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 1515577) (lf 109961766567966) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 116010288283660) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329366077) (lf 6567833605142233874452) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134610055) (lf 3178789) (lf 9445534697741017825318) (lf 10134610055)) (node (lf 8560118005452542083208) (lf 7084261372214724771856) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1581121) (lf 9371846803936382615596) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1099008065611399276) (lf 1843297) (lf 1843297))) (node (node (lf 96217938911371) (lf 3490133) (lf 9003074054247129382960) (lf 96217938911371)) (node (lf 34637770743823) (lf 79173159682064) (lf 34637770743823) (lf 34637770743823)) (node (lf 99135754527527676485877828) (lf 139650191573046) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 9445777875628221857800) (lf 16040911015) (lf 16040911015))) (node (node (lf 12282224791) (lf 107212048400400) (lf 9445831951809099235396) (lf 12282224791)) (node (lf 16308953267) (lf 123155503644696) (lf 16308953267) (lf 16308953267)) (node (lf 131405532684431) (lf 13691191372) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 1099005860212703244) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026915284316102818) (lf 1008913531800387648) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 66524816023577) (lf 1008893186003435550) (lf 66524816023577) (lf 66524816023577)) (node (lf 1777815) (lf 950360686377500692) (lf 1777815) (lf 1777815)) (node (lf 141304358985967) (lf 9002857866071852417044) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 92919001325703) (lf 3359023) (lf 8560226090190170095654) (lf 92919001325703)) (node (lf 26941055131685) (lf 9371702673355143708688) (lf 26941055131685) (lf 26941055131685)) (node (lf 141300197744817) (lf 100067235512366) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990885) (lf 9002650693891923230728) (lf 1990885) (lf 1990885))) (node (node (lf 1140973577) (lf 3309923) (lf 9445831941913494585394) (lf 1140973577)) (node (lf 131404458762415) (lf 7527028270378879615000) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035209) (lf 113262583201856) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 765702099425329164) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 828746454143238280) (lf 89620399226904) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825508373) (lf 756691606870229022) (lf 3825508373) (lf 3825508373)) (node (lf 12396644407632502259728) (lf 1008922873085821012) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 9445498655749859262478) (lf 2023543) (lf 2023543))) (node (node (lf 8486322024707362447522) (lf 954875284275494988) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16845791403) (lf 9371729708147047514152) (lf 16845791403) (lf 16845791403)) (node (lf 6510288969) (lf 950356289807319082) (lf 6510288969) (lf 6510288969)) (node (lf 70927023808609) (lf 6936741473815424745508) (lf 70927023808609) (lf 70927023808609)))))))
set_option maxRecDepth 524288 in
private def p31091 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aa48d682c7075e3b2a8f0c18b0c6516f68f08e9e83f7462c74082af055a3b0c0ec827d025e011c10391c51d5207241fe83ff04e609d413b8ecb08c207ec349875f00563b64027837d1d6e08cc1268e971da60b3436781f1065e1326434892b110107ee8e28ea91d863b2c2308ed5039245cc0b08ed906fa1efc75b823307c23a5c1668c8882c307248b98ecb025e011c6d88db30992058424d86330b7a1dea0b0c699005607ec0b0520b9ce63b5424b8ecf0a76148c4db41618d3200ac3c88161077513260e49173025e011c8e28ea91b6236cc11983e107420e8c1f28e9702920b342dd89b30be61a64264802aa317462c74f9209a4121b0476c838923ad482609a83f71d860e2476c9207a376192c0ca51cb9ce64714754829923ad462e8e28ea92316470e1418e72a317472c1c9918b23be3b641c18eb704ca471411991ad240e1af436191c31daa3b3c2918e72a40f07240f28013005a012c1b18e731d9e1a348e7851b0a461cd476a51df83921b043af81e500260d8a8c5c265040e471413e81d9240e3adc119824d1d2e46b476986cf23be3b54384869d04d621d440e8903121a1bac8c5876d2409477e15b8ec3071248128e5c265040e471475491cb240e477c75b520783b20e0c902ced924071d7c3ba51cba3c63adc1bd83831d86472c76c51e384ca478610391c51d52477e119824d1d2e46b476986cf03de21ac410887723bb39cc8e8c09f050609a28e5c207238a3aa40e486c10ebe079400b802d009639cc76783f3013e0a0c76582c704d221d443b881d1042220443591cb1d2e08cc75b8465065d472e0f786c70da2472c34c8ed70a461c3476a51c5839247848ee8eb723c63a041b491d106f60e0c8ef8eb11d3e3b0c76c8207046209243af81c50d823a5c76981e50d9e004c1b18e7307e60e4c765888b03de4714900c86b125a21da8fac23103920bbc90081e10cf619f48fa5201801e0044100868504f5477e8f091d91d9e07240ef91df03b9471604f82710e0a1c243978ed491170b648e28e9e904b209444551c585860b9c17291c4a3ff07240f251fd892e012c36184b4a3f7125c02586c3096d47e60e486b703bd47de4958874a3c747840e4804723c63b5435e81e4a3c739cc8f081c923c6474474f51f5840247c600c827aa3c70a4438f804723c2477475b81c903ca1adc36186c11da63b3c76c85230f3614ec63145418bbe0eea29dc5410c4e14ea8f0c1c905660ac41538ed51d8639cc74f91e323c23b3c24b86c303c609141248eb723e23a048fb91f9096e47cc8fa51f98b7e0df476c51f5892e47d425c51f7825e0d9475851f58056193428a853ca3e7006c26181490c2a14228f8ceb706f63b0a8f7c91123db23ac42151eb8c1a47a632585c4a3cf21048f2c91d11694786739803905663b5429182a71d3e027c13e91e1103a472a8f0ced51ce6027c38481c523c1478e04f8709038a09f4016804b1d9e148c05b883d103a478643a826ea3bb09140e491d91d9e47740ef91df808e3a04739802d0026004424a81c90cfa19fc34d86b70d7a1b047698ed51db2148c2d784a7116222d440e882310d223e442091df1d3e027c14880b6a3bf09ec16182f505e60bbc76b8e7d1d2e1c1c3648055038619e40fa875b07260d8c75851dd848a476e0e481dca3b3072402586c303c1475648791d3923a218a8e8d1d31d02475475b824503be1b0476c8377071247428ebc3f71d8547561bd836923a1474e02381dd03ca09143608eb71db20df41b591d19d860fdc75851cf813e472c8e6c81d10ea09a28e5c83d016d472641188fd0cf1471e8d682cf05a2471673e8ed701461c6413d51c38d361af476a870904d647063938875125624328dfce73063a39f409280fb15091cde321860b0ccd1cce399867d0e6d215e0e2805505b607c2078c93b10ad03be077801901e146f65f28ad9017e35c28ddc75f0ef146e67458ec3070a3a02566cacd0ee22b7a3dcc7970f7146de02986cf03e146d60e7802b025e063a3dcc7b91b3146ce0538632a36317642eb91af814a18ca454c923124a22a2381c703177d230648d88c0a35b3a5c75482c51d3d46ae32b86110b2a199a8d4c0d303411c0e5be86e717c91c06381867b0e01469e32b85a50c1617ca8d2c21504123a328d1c149031d464632c919089eb0c1c71044e589ea13942f94e218e321d4270fce211c3e17ca38dc71b04f51ede3db87b50d31142e36781f28a0b142c2ed8504a343125c2df86bf0971467e0e486c303c9467638b87150c65466e30a8184a33318540c3519791de1bce49988d88de31bcc33786f0a32b07240e5825e91a3196c2f987dd0c6520b641688d0a327196425f85110b06158a8c8c4bf0acd463e3d987f0a31b195c2c786450cc91d567488ea504323aaa3a9c7550d0a1d4a0c4c27b0e361c74319417f8312177c0bf518b8e121c9239fc6c90e161cfa8c4c15b034d461e1888204a30b1acc37c5183811a141a8c0c60907a21e8a8bec1810306021c1f44bb3976645f45ef81af15a545f60d981bb14d52ece5d98d0d03622aaa30bc617176634340d68b348c2f45f45ef81ab16c1172e2d185cb0c2e16d28bfd17f07aa0f14656517f966a0f04592517d837206cc57a517b8c72193c2bd86030cc545e6348867d22ef011c0f25175838a0b841355173825e0d8a8b8c1c103a9) (ReplayFast.packedGroup 6 0x71c75881c523963a7a004c00903b606f476c4005a38a3aa40e4800503ae09f42af81de83af00140e481d70d7a077c0f182b7008e3b0c740838906de3b64184d2031d61075e00280091db2076c0de8e9f03ae3b5435281fb1d9e39cc04f8523238209ba0fdc1c900961b0c0f141dd8d4a125401c8523094e1dc439441db9daa47643908ece83af002476c8ed5238a3aa40e487050e0e1c2476b8e9f037a47640ee8ecf002209ec739853b061a148c8df41bd9daa471475481c9055a3b0c739837d06e20e2475b8eb11d02011c0f1867f0d6e1b0c8b98ed31d9e14ec1cf839d04e6148c74b81bd1d95002676a91c51d52072436081df03c6004c00b802d0096011c7398ecf0a763a0429180090e0a1c1c3848ed71d3e0ab4761837b06de3adc758875f06c61a641fe8273073e1b4c7658e971da606f610a82cd17f104ae36986fa80133b543538523092a1b04393890f1222208c41488b51086129c2d680b7013e3a7c1568ec306de46ec7584005a38a3aa410381fb1d620e9c0028eb706ca0da41b5889d0a0a3b0c7408ed91d3e09f40eb82b7241a39cc76a887510ee1c2440e88211102243443583af065e1c9c1e0866f0d3a07bc76982371d2d00161d381fb1d62081c8e28ea90466093474b8ed30d9e001409581d903ae076c15682af1d863b541b783710d3a3a0476c8309037a002424a867703e23b3c43491a1103a146c4868726861319d41ac81ef10d22074440890d065e103439241bda38a3aa41268ed31d8608cc74b86cf040e06f40f78869103a0d6a0ded1c51d5209347698ed50d3a3b0c1198e970d9e081c1c983971d960d6c40e886911f219e438287071dae06f40f880551cf906f612691c501460c240de435b910248420edc005049a3b4c1198e970d9e0e9c0fd8eb1040e3a7c2de920d06b221dc410886b03e200240ed8ed50d3a1b6a0edc2331d2e093476986cf040e0e9c0958e9f241a21dc410886b03e20024003800110f2208c47e8875103a20f40fd8eb10b7a0d640eb81d9000a471475482b71d8639cc1b783711d023b640ed8ecf2342146c05b41db907a1a8433c870503b6043405941db8a361cb2095c005049a3b4c1198e970d9e0e9c0fd8eb1040e4714754886f005a012c0ed80471ce63b3c74084950d420dbc1bb8ec31db204ac74f91e323a2473c1ac88790a36148c4118ed511fa19e43828734825704ac76786a1092a1b3c41287130e6a0fd428d8ecb072e07bc434886b103a20844588889094e0d6c2d687590ef120964128ece90df0014437486d904621b2437c1c903ca1b0c76786bd104b3b54390ce730a76148c63046dba41e1c2443e867910562402002d1c51d5200148e18e9e800b09f41268ed304663a5c36783a703f63ac410391c51d5207240028ed70db6079434d86bd0d861b0476a8ecf1db20a6c38384950eb63b0c33c83f511f63b2c410839710d607ba36dc24d1da608cc74b86cf074e07ec7588207238a3aa40ed80471ce63a0414c837702563b0c76c83f51d960e5c3ba81ef0eb221bc412835a800b1b6c13e82331d2e0e9c0fd8eb1040e072438c827b061a0c2c73e8ecb00aa0e5c0f6886910d6207441088b11206207c44488fb000a0794016804b008e39cc7678e81013a1254095800c800b093476982331d2e1b3c0fd8eb1040e1a6c35e86c30d823b547678ed9092a1d6c375867906b61dbc3908005094d1b6e13e91c51d52072400881e50abf39cc35e829d1da90e9e0fd8eb1238a3aa40e482c3074e09f42828eb70466471c74b450583920da41b58e810abe3b621d3c1fb1d6247140e483a71d3e46b411982371d6e3b4c1b2836906d63b0c7408ed9008e1b040f282b71ce63b5404f869d0e1209bc43a881d121a1c9c1d7c51b0a46468476743a78586471475481c9075e3b2c44e8eb70466093474b82d1059e3b5c73e8719014609ec1fa81d91d860dbc1b88e811db20e9c15781bd9ce63b0c1038ea91b6236cc282846f0379141621e843b02521d3c07486870db6017c2828778837b3b547618ea9037a3b6c3de8d12837b1f9c1f5845d02ca06640868333037a221442ec91510b922760e4836506d20dac7618e811db20ab42afc0470d8207921d3c6c1075e3b2c8e28ea91b6236cc1fa8ec306ca0dbc75b8e81046609341d383a91d2e0b441678ed71cfa1df4282c5bb0b7e17cc28284658932018c2af86dd09950ebe16191c51d52072416a82cd05a63b5c74b8e7d0e3208cc0518eb704f60d941568ec283f7471475481c923163a0402381fb22f2079433f86bd0d8245cc76a8ed908ca485444e82c3075e09ec1fe80a31d960b4c73e5215850a0a6c8ebd1d71d3d2276103832f1102220c40e882110ea22749078e9f07ee3b0c3df8412a41f1c241354465a3163a040e4804703f6079433f917307261b0476c91c51d52483c76183f707e63a7c76591e308ca3ada907c37d08c23adc1ce8eca83f7462c7408207238a3aa40e4827d03f63a7c9078eb7046609342de8e97235a3b4c1c9920d0d9e45cc43a887710f21d643af881d1042208c76c888110d623f434f81f1001219e43848ed5056e3b0c908c46f065d483e8c58e810392483c8b9875f1db20df490852138e1e1c44319520f83f63a7c8e283af241a21d440e8881241e484620c8ec2a41f09f410391c51d5211ac197520da38a477475443af9d3e)) (q (ReplayFast.packedGroup 6 0xbcc13d490d88c2002c48682b51d861b6e0e780051d160e1c36d8362a37f03d405751ad8d621cb28c5c16110bd22164428e72905f001474586a3038220ba8bbc0051d1607041a9834f040e094c1618ed304d21a8c43c91d303a945d6313819297f3073c33f8362905f07544178bf8921b11840e783630cfe1a3439a4461800a3a2c48684611d860fdc74f82891ce52436002812f23720014745812f1d0200ec1b0801b0016073c0e0886f07ee0fcc2408e9f1d9624341c58ed9122a3b549078eb190f2247443181d5040e0fa25fcc20f1d2d245635c8774921b0b0c16c8e97047207f2483c3871db123f63598774910b027c057475984a61bfa285c0051d1607046d88db3097212dc28d84e51da6083c2858007016e39ca230c0051d160a7c739426b85b209ac1348673000e07d2184c47b05fa0d420f7c4c3005504c624a85af0949002e75480051d16002c1048e97040e0e7c0e782211da61b64101806500ce006c6d88db306c619fc3b085f307da185437f400b9d52073c0028e8b038207bc1cf8885058604c474f827f08c2241c101824110de3b4c486875911fa217c495887511f20c2400580a11dae0c4473e48fd800a3a2c0e088fc921b0014745827f0586073c0e09173121a3a0476b803b0622075473e885f01424732483c0051d161a1c36f86d91dae3b4c351890c88c301844838e7d0ebe118476c41319d5207bc44282c3000a3a2c18183f71d963b0c1498130875f1ac412083ae910b0e7c0e780051d16221448381fd040a090436f8ed31dae1a8c4868e9f07ee0ff47618ecb05260b54098490d839e001474581c104fe0b2c385826b10f2247443181d5007645cc7404907873e24060e7801b06c522161cf81cf0d0e1d7c1028ed900c239f42308e9f07ee20ba230c0051d161ab40e082c904fe02841348879123a218c47e400b8e161b2400541df8e1645d2098c13108c221840ef832e83df3aa474b81ef235a0b341fe8eca83df3aa40028e8b038207bc495885f110a21bc47ec82103a904c60028e8b0382102c14983871db21d7c0988ed50d5207548dc803f1d9e1afc2df87788263073c3af8131000a3a2c0e08db11b661ae444e81d523721abc35191731d9e3b4c1d18497009216fc27284b6913b00147458821806e39ca0f7ce971d5207bc4104889813a03ec05741ef913e21d443480051d1607041c981ef073a07b436386730da23b2c00380551dae39f4442826d1d3e1c6418683f71d86118421a87cd0e9d22160028e8b052a39ca410ce971d52073c0028e8b10420d8c3af8ed9110a001474581c110aa3a7c1fb83871d85215643a886904d609a4339800703e1208643a8ea9025e21540028e8b10422216149827f23ad20860028e8b038209ac4104855800a3a2c097887510d23a5c75481c10ce607c4003830910433a7c1fb91b88613070413f826883df001474581c107260e7c74b820903dd002604f80051d160704004826882630e8409883628013002474b8877104221ac48688b110be09940028e8b006e3b2c6d88db306123b5415d82bf0e121aa48b882070416083c75b8ed309020e5c76c8375071607747588e811d9e1e2e35a83e907e20e841d1817b09ca17cc36b86fe872f3a5c0028e8b10be00dc3549171041e3b4c1058eb7040e1acc1f483f102b20e5c75883bd06e61e443c58e81110a1de42df8ece872f1acc9014309800a3a2c0e088551db21ae444491710cde07bc1cb830891131ae40028e8b1b6236cc10382090416083c7548eb71da60ad476191b90df61c041b686870d161b5c36a8eb122e61de41d088818c1a17ca42ac0051d161ab41c391711d86082415a8ea88013217c0028e8b006e002476986d910aa3ac44379171040e220476788851daa222476c8381070e3adc761839f082a0fa2444c6b12405221624a80051d16217c01b9171040e243445887090a4607742518ed9099a1acc37e48818d6a1b640e580051d1636c46d988811db20e041c58eb71d020e7c101917300ca1d8427286fc91031ad4901486f800a3a2c34d86ad240921560048ed30db222c40028e8b06ce0dcc1ba8eb71d023b6412086b30dfe133442a8ecf0b7e1df242ac0051d1600dc24a86af094a16b43be4009921a217c0028e8b006e1a8c8b88207044208947548eb7105e0ad42408ed50e121c9c004851b1d9e2154758839f07d121560028e8b06e60dd47408ed9107f01248d0482f839600147458ec323720db41c38eb11db20e7c415c75f22e5002e136800b0cf120a648e8906904b24b441f48239276247a40fc87910da215a40ec4430e9d206e346874e8e4b206c0064721860a018413d868504091c1640f800c8db71d7c76c46778d7a1cba33ac45f07d516f624a86ab0b5e129a29ac1c922ed14be29a852f0c65157e417885483c7072435b81e28a0b1af4235c1c903c50ebe36c86fa874f018c2f9435b892e12e2004c709038a027c291800883cb018410041df925a220a0edc6c103af07240ef4009a38209b2002c009000906f6415891282c324ac4344009a38a3aa40e181c5038e3a5c74f8eb1001208cc75b81bd03b20ab4761837b06fa11ac7408ed90ebe09d413b827307fa0ffc0b041bd83863a5c00482331d6e071c75881c51d3e07249048e81008e07943608ed907ee0df47614009838a3a7c0e481bd00121af415781de837b) (ReplayFast.packedGroup 6 0x1cba163c6b90e5d077e343877483bb1a343ba400987260fa2002c0091d6e001474581df03ba3a7a0efc433086a3b2c0ef8ea9058e0fe40ef8ea9000a3a2c13f80091d6e08740e0837f07023a0476c889d0826075442f892b10ea4772209c0051d1636c46d9882083bf002475b80051d16077c1bc846083bf1b6c0048eb7000a3a2c0ef8379082e3b0a0efc4131d96077c0048eb708ce2fc41ed8c5488273b2c0ef80091d6e073c0028e8b038236c46d982070f163a7c2098e9711162154495885f06fe0e041bc8e811db23b0c44e83f903aa208635786a91d9e3b54024852f2341104e10380091d6e073c0028e8b047a20840fb837f0702104c7404821800a3a2c76986a30f163a7c0ef81c1113a0754431891d10820d3c07a88848f17002475b80051d1607761fb81dc8e531b7c38c91f1040916e635886d9047a1bea285c70b05c6028413644b985f21b6411e81e488c30fcc761443587e610ce0048eb7000a0774745441390563b621d3c0a105b609b20efc0091d6e001474581df1daa0ad40ee41df800a077c38f8419057d0e8632185c483bf002475b80051d160aa40eec3791d85002e0338200801336cc005846107420e741cf835d1d963a5c0ee83a707c6068c25c81df066e0d1400482d905ca3a7c73e827501d2003c1ff400980160e9c0ef8345066e12e436d8db308c20e741d081a3090e3b6c1f1845f03ba3b0c1cf8e971d960d741c980091d3e0aac13a8ed50f7a104c44d83ff1256003c44f80e90866067473e43ff829209ae325819280133b2c0028e8b038209ac49580091ce5077e36d8db308c20e741d0800b074e068c2438edb07c6117c0ee8ec3073e3a5c7658393039e222c1ff8e9f0a16077c43b892d114210cc21a819d0f9e39f41808ed68a172c1c5c281ad187e191c33543ff839e11841cf8e97073a3b2c44586db1b660e8400583a70346121c76d83a307fe1fbc2dc819d1cfa0bcc2728c450e32142a2dccb85171a0bd4285c7cf1dad139605191c08973077425c43a783ba0e9c25cc00523710e9e230839f1d2e0e7476583930016001474581c1074e12e413e82ab1d3e39cc16c826b1256002225cc3a703ba3b0c0028e8b1b6236cc25c8ecf09ca3a7c1438db31b62002c0ee83a709723b3c2728e9f08c20e7c74b839d1d960e4c0028e8b038209ac495885f113a20bc76982530f15139635d83ff0e2614bc39a44b9874e07747618461073e3a5c1ce8ecb06be0e4c0028e8b03821274357803f09723a7c14384e510be24ac135c86910ea09aa272cec3000a3a2c0e081d5105e0e1c1038ed31db21ac427241df800a3a2c14381c103be09a476b80a1060239f225cc1cf08c20e7c74b839d03ba0e4c00586db1d96222c76184b91876103462144b9800a3a2c01f86af03820bd41798ed71cfa1b4402a81f510d224ac42f81d5040e048c1a943a783ba3b0c230839f1d2e0e74765835d07460e841c9800b039e001474581c11daa1aa4150882110be218c495891d10d221d4487884104d639cc74f83a7111612e4767853b0a4630f462882f5081a3b5c38387288973222c0028e8b1ce600dc7618ed505420e4c24b80490972142c0a4827901460f94091834889733b0c00288431d150e9e0028e8b039e11841d0839d06ba0e7c74b81dd1daa208442f892b10d239cc01b81c107263b0c15088751d9609ac74f886511d622dc35483a31b6236cc13a886f05ca39f425c85ad072e3b3c24b80490b720e9c01544b9800a3a2c0e084610726077476182a11042217c4958875073e3a5c1ce8ecb10d209ac74f827304ea073c005835d1ce6218c48e8841120e146c2918ecf092e012425c84b300561ad48f94907800a3a2c01b81c1016e02e400380f5120e07cc1038350920f1b3c76988b584a60d42437c0051d160704230839303ba3b0c76a82a11042217c4958875073e3a5c1ce8ecb10d209ac74f827304ea073c1d0835d1ce600dc43288eb116e218c48e8841121e1aa41d1920b10de142c767853b0a46320405b840d000e1ca433981f48a17001474581c1009200ac027850b03ea1ad43678ed290df001474580371daa1aa476185ad072e3b3c421c5bf120d20860028e8b1042077476180051d160a84354846106be07046d88db303aa20bc1c382071da63b64359878b09cb1de437d87010b761b5c2814397892a148c25341dd88c20e7c74b839d1d960e8c1d0800b039e21bc1fb8e9f05b21b6c4868ed51ce6001474581c11d963a5c16c920f10fa228c489887b11d6210c43c891d116a218c43a892b0e1212046d88db3006e027c00481d5072e083c76c8ed3071607747408ecf22ee125c02484e50d6a03d425a851b0165243624080051d16070415a8e73006e470c134887b11d6210c8df91768db7471c7394461800a3a2c4868ed508c20a8414591d688c3243476a80051d1611848e78ed90d5a002c0e08e73006e1b6c76183f709023a7c384809f1d6209ba36dc4610db524368e6890ca39f073c3af8362a39b11848e2c1cf0ec60d8a486c4610016073c0028e8b1b6236cc486851b0a5e3b3c73986af007e470c8e391c4a39723ac45b51c7800a3a2c144829f23ad47160e780051d16070405b8841107a2474495886310ea075410386db06c63b0c34383f707e63a7c765826905860b640ff8e96a387026c04f809d1d3e39f415587132383))) (q (q (ReplayFast.packedGroup 6 0x23ea8d2c6b50969461e0fb83ba8f3f461c3cf519f8096467a8c3c5d109bd24ee28785469267012425a492d83ee0ed2495c5150055249643291ed0171248e02080450b85247631d922c9237003c8f94189839a062248cc7872431242e1c4924091ff0c9c90d41d58d5e0752390c1cd0e410e9e0e183a6872f1a9c1cb4729839a1ca247bc213234922be10d91b683db070c0f647d58396461a0f8c1c303e107d60e181f484db07141364269838a09a2137c1c504dd09c60e282708947125425144a5892a1292250c4950941129e24a84a68b6f168c2db45498ca215222dac5a30b6916c62d185b08cc7193c33146538ca61f520cfc655033d1f5e32987d68fa7194c3e947db8ca61f6a2a7c6510a9d1536328854c8a8f19442a3454b8ca2152a448c8af112123a647b88e8906b247441a48e7925a239a382c92d0e0922ce49688b290c324b443048c592362312472c92511c923e64928922918724cc461487f927621fa451c8a3123123ae451890a9173228c45c48d591d62352426c8eb109920e647588388cf324ac33c472592561c92423c92b108d19e647c867891f723fc33c48e791f619e22eac8e70ba9239647285d491d323a42ea525d8d9e07ce0e181f28fb3194c3ec51818f06460273ec6571cf948ae30a922a9057169441545bd807a16f2285c1c50a1513960e684e483cb072c0f24c3b8cba30ea27ac6df09e91c6e0e6871aa31f196c8c744b1892e12c225bc497096d04ce2d5813283c307240f042038396080a102c1cb040919ae32b866a8ccf195c33346658cae1992100c1cb040107fe0e581fe83fb072c0fe45c98b4a17222e1c5a50b85171e2d285c68a33126c28c44b3892e12ca25ac4970969158e32c85628cdb195c33644cb8932132a13dc1cd04f5159632c85648ac319642b045678cb2159a2b4c6590ad11fd632d87f48fdb196c3f647f18cb61fc21b1c1cf06c545ce0e79172834319740d047ef8cb61fba3f9c65b0fe548de3089236a417113490544b9839612e28fac2a723e94636308918ca31319748c4525b805622f40a981808cd3191c32b86110cd1496609a818e834f19740d35257883a4852260c4c10be5495609a92538c9a063a928c01b0291493e06c8451034b19740d2524d9db21e8a0d1c65b0345492e34386faa49318ec3d687812459068e0af84590345491e3258147031d49162f88182a487196425f85f2a4830e0c1c5901c97e319745f8523f893a140a91ec71f0a7548de32b9236918f24dc47b88c6a477237c49b52398d6e1bf246cc89f09bd214646c85d3126621440b740d3a3ba1e92066c0cd01a600aa91bc6450b1e199a916c601100a48b291ac3cf0f061e8a919c3b70f8948c632b88110cd148be32285850a6d48b649887c4915322a4239485590aa11ca45fc925117d48ae0aa8089030124e649d865312721f52622c65d097e162c6225229879e1e0c3d345b38b4616ca413c6570cd1003600688eb104d1b6e32d86daa44f08bc747522582fe488e0c0815907d14886281921f8bde060246fc8f711bd487632b86130cd1232649d88c8a4370cac5434b85839a2e1290cc42d073512ae255853a905f115432d882ea42f197441752158cba068a908d05b045e1d521cdc1e9073524c63d183b7876e24c2907c8b7114d48368ee87a2a41719740af81a6a41314443195205886a1e8a1dbc93312410ed61da85f1076d480e0a181590c1e060a8f8c629080547ae2d1876b0b69226e32e889a8db7113c36d51e98ab203ba8f1c089233147763798920a3af020c03e802aa3a31dbc3d151cd8cba068461d80cd023622f40c051c78f0222128e1c5a523d547062d1849f0b6146fe3d68906a373168c2fd863f0b6946a64118398912724ec44951a18c8e19740aa8613034619a423c8192a2ef1db43e2490d8c9624323a1c7431dad3b6e3d188239046224a76ccb07123d238e49d88e30ba93b5e3c4878d0d313b5632d8c81089217c43f74ecf8b4a47a2456c8af11593b2e205813503213b0e4a088cf9236233a75bc76d0f453ac632e845503453aa621b8e9f882e122274bc5a90c653a2e36c86fc9d03197474045e98bd217c4740c43b03450e862d283a09cfb19142c986669ce70e1c80d4db38732225e492889690ab215449c4c818cb611240d14c558f621ebc34c4c518cb61ecc22a87f4988b036c2b145c58b4a1712621c64d0b0e144429c4c3f8d621cba2e0c5a50b8123d647b88f488271c342094099898617ca04bc097001e026261ec6d30d621bf2445c7430e921a62220c65d0882222a61dc15d23512fc606681a0913322bc44c4853881a214a43ac87511b12e16389827a960f24ec49c49138ca61e1c21187d4921f19740d1840302b6057c1b1490d82860642483c6530f0e10bc3ea48db8f0e108c44248bd828204f401548b7926624c2450c8db0f8a249449a489f91b224cc45e489d924a236a44dc44d1117057c0d148858ca61eb43fe88530faa21de4988875926624f2437c8d912662142434c1550305218e47a88f7124d215649d88a490a71ff4421c7ad0f8920be0aa81a28e6f195c39b41d5807e0752415c60d0c96170a410c07510d224ac41846e38dc61b842f9478b8e321d3a36dc7b30f1e1fba230c69f0f2e1baa005c1cb07d20eb42f986e3001510d649388f710a510ce35886fa88271ac439843f984fa) (ReplayFast.packedGroup 6 0x17ec3028b3c9dab203476a88270bbe3202997d33115b93b563148ed4a5034a0499753318ff22b6a997c4490fdd4cb630885950cd9034e2fd80d30b694cae2c9866aa65312f44745327920e191c992c417032114a631e849f0a514c8e3c192ec911f16d4447838ca643474c42052518e461f1a671c7830f02338a0b1c16326424944844829f1e294c8613f829505263c62928c28705123c920b1c16320123c041468ffa82c7058c77f82991ffd2d5613f829705264282494c2870516433a0b1c28305023c12096c12d02c522660079250909f011c3d2c6c123fd172e0088021029113563008b5489a3168c26888d711c21bcc471855f124205bc26a87a48b6f226436b44d380920d6a268c5a30b9616dc269816f109e157c471892909a1134e26984db11c6247c3d24b558bf618245aa46d78c7a16d2274c4fb09d217ca36ac6d70daa17ca98fc6370b694c763608778a61f2d7c9878bdca6372dac0d68be8a6332e2c0d68b12a62f1ffc98453138b0614e297bc2870526423a739d2f7262639cc87a531386e20dd481952f7a0a24bdc8a649399272198a44cc89911c14c3e0d48ad0a61b1e043c18aa2a61318dc94452fba61e4c22941c12f02913eae87281051f5533462fd8bdb8ede18f49444b5d9cca1efc73445b3893e16ca526d23b1085241e52692fb07ce105c09a83e1077e064c31486350c8e241c8f8840522e604bc346814900222d741a0833b04f52d761df83e107ce04d497d8a4d082e064c31a8647120e4c642474907883a10ec4838b5d17b6364c5b08cd51b2a2f7c3b885fd19a12f6e2fb8bdb16da2dbc5928af50ee2334694191be97b717dc0d68bed17462fac3d6878711f621d43294b5d96b235f40d68bd6920f4c3466889070c022d72483cb551b0235fc6648bd30f5a1db44834b5d96ba2d6c0d68bd896bb2f6c0d68b5d25d249325edcbdb26231db4926c7ad249a194a668c7810f063342986c5fb26224c5c98687810f064c4c0d68ba6a62f17ec98b53118bf64c4298cc4170326191c526880ea6234c2c9885317a62e1e0c98853178bf6338c3b7878125114c563d1886390c6198a989c7810f062ca2988c76f25114c2e3c0878319b1293697d83e7082e04d41f083bf087a1ecc966840522e604bc3b0867f0d1a05243f787f5002201040238487101a064c31a864d0e5a0b0413d874b061a04840d28a4d26164c3e9878af503622d82987c1b703522f7a985d30b0c1206dc0d48b9f17a62f843c1930d8eda4a22985cb5f149f06c45794a4da6122b449858601149e292c52b8a4d0ade4862985c1ad14d14c2652a8a6b035a2b4a983c76122e54c163af9172a5f74bec3fb83e7082e0f84247834106764c140c9471b88061c6c20053058c5247c42029173025e1a340a49301802209ea97dc3e7087610f497e864725f64c04981c7f9100a3642980d30116de2fb40d68d94a6031fec6c652fba5f64bfc5b88bef035a365a97fc7ff1b1d09a605082c904d14bf620b8192a5f7364c97ccb6d035a2faa97bc36d21fd4bd61398404a5e719340c952f186820b02977c2770d314bb62fd92eb8ed618fc944488f91be223a667c76f0eda333a974c76f0eda2d6a973c76f0eda3612972c5df242936ce3c38db3127d4b8e314818e905702341f28159233112b62568147105524e649c88eca5c31dac3d152df80220242292c5f90a494b76051802a8e43028c39052db8ab2167296cc719060e09ea33bc7130ced4b5e2bd857d18ad4b5624d8632a5171db494544d189a21e92969c49d0a714b462f881a68def1e043d146f58dea1bdc34c52cf8e1a1a62966c7b308054b2e1888750a593479c25152c78c9a18ca962c44318aa1fba961c8b910cd1d1e30988c48e831d1c3a08698a5831aec25a52bf899617ca462c647104d14a62d888c50a5123a64748926a57b05448df878711ca24fa95dc0630995461635981df23094ae628a853ea56f0f1c3d152b58f661fd2959c4bf0ac14ac60ac8186a55f187c29352ad91f222fc3cf52ab811205fa954c5dd0be20602953c4bd1275499631b85f70aee127c93240d781ae00aa952c64d18861444071c4b70d7614f206fc0df01c600aa3eac0610fa948a63739228a53f15dc24f866311de1bcc94f52a3810e05fa950c15517e230ec45e529f8ee216c294ec78724814a6e361835aa53305540d052978c4a064294ac5f1030d23ce46788f2a5270fa40c35291893a4772947c15724b547360aa91cca51b1c3439845ed8bda15a2945c3dd0f454a2690685b4a50f1d8c8b94ec38a8e3b0c3e952858c8e064a941c93d0de616d2940c5f1242949fe024818e91f718fc09d88faa4fb18c429f527b80ae024293cc45524ef1ecc3f7409980be026293ac5130d3149ce30f87d2a4e31eb43c087d2920f241c76c9180a4df0104048489f913e16c2495c92b0c6548fe91f85b08abb46742ae851891cf12fc2b146eb8dd6239c482526d808a12ca935c647235549a63d687c0a32f465c2d852679d86151a292c49f0b661494462c8c511b947ce31b876f23e549962d986f311de198a46cc63d093e23642d952638c8e063a930c15b0055497e3c092418f5a194a916c6bf096947768ee85b08efb14442b047778efa19fc3bb521b8c8e199a90cc637100a1dac8f9c663232e16d28dbc64b031d04ce0ad813291f71dc42da400d801a)) (q (ReplayFast.packedGroup 6 0x28b451894270352191c3b98a1312f218fc2fd876b243a184c4068667146a14042c485850df227ec501849f22b2455c2d887230dce235c4d4899b160e106c993834127b2497a280c19b0c8e25740d48979243a203451a86130cce1fdc5188a2d284e284c3b585fb0b461a04349877328421a3c0128689003e19540cc80eb141a1d3405f8fa71f521cec4df8501140648dc37c89fb1f4a12f437392bd1336274419d81f7087e0c62280c95d002e1a0428d87230b3226a419b8f8b022639fc27f808d1f4a266c110846b1ee5066ea1084970d261a0432a932d0fee20342808537282e28345168a0313f628c451a856d0a1e12f43c086410c0a1eb4761873b137e509c3b98a130b461dac24f92bd0b62274446b843f11c6066c8a754298c16190c2e0541789361a3c24c86890b1a505c2b14537892e126c32285930a6d509e24b86930d02182c32194228a03125c24c86890d0218442ca85010a06022c37d532da6de4cac99686810d121be43498773092e28b450189fb1462284c24f876b22ae457c373879d13364c9c88a5425815a14a2a11c7750b815086340868f0e5e1cb4a0fc41b25e5507624b849b0a7d506e046940aa83318045098a0323e649942b5940313f5505e06e874f0ac150561b7910aa8273f247ed83671f6950463a78568a81f091c0f0540d8f060f4426853ffa7fe25640d48976a7ff06b40d889489d0728d439d89be91ef3a0c9ff88f71fea087c74c540b892e126430a8506a8134d2c8cc540783622872a02c34509254ff60e8937d05424e0a4fec78f27f927d64fe856f0aee27d24fec9fd0ae627ca4b2c60f12c9500e24b8499011218542814a3ba806202c4018a3aa807279c3ff89eea8033c8c79d82851e2d4ffe7418eab2016083482d53fd82b217ca4bec1ad12f94fee0d88952a7f30aac39853f781a2145c2b153f58bee198a2e1c6430b85244e3fe8912a373114c93b47cb826a050c8dc8bd48f871f0c30d87caa433180490c53f381461c649d353f183622922652cca519361ffc65049c19382270c34c4d0f9a1e2ed40d68b36a7df36346cc87fb1b3522be0e781cd080d070e0e188aea7db1a1413d53eb83722b9a9f4ce1705123742587c1ab03662c3a9f3c3a527cb1b640ff4e65854639929f1c6b7049e010c0f053d584864f529f0c07527bf20e443253dd8d0a1cc29edc52318ad4f6620e8488a7af1b6410153d58db24f4e02d8202a7a31c241364d738e7635ca9e7c6df03fd4f3603081fca7971c1c393473f8a8a1cfa730c041012538b602d82009c53016c0fe4b5d8db208023decb5d0f7a1eec7304e1d9c3a38b43dd8e28980b03dc028807097074f2c5c1842b18094f2e218842d16e94f262668596a78f4c8405753c5a3da02ba9dcc05327714f0e36f8200a783014c0f953bf9016201c6cb53bd8e1609b29ddc6c90dd94ee636881f096031bb44758872948329045bd8ae5036e296a520cb01035a06c45204b01960206a453b53b78dbe07929dac37b06fe40c29d9d02322320884864412d82e204b29d8c0a3060a09ea9d7c0390946479c05853ad806645c29d5c713055613928eac6a92752475439353538d921a8c9a993a8a5971c3436f855925954ea601b91708993015426453a7861a09ea264c6cf059e0cc426481f08cdf19bc3398726a74b22e441d42c5813e0b1413653a3888a4cd29d0c6131cf91f5e39d87d6a73f06b40d98b2ea73b184c0c1539b867e12229ccd3991a3e15cc6a453998ade15dc69453978e1a1cb29cac11b0b3d025602c81710129497e3fc925e8a5317e429449418bfe15cc33145cd8c76198a0a2c9411286233c47a85470b9a198a041c60f010605140c05393828646da9c8cf2520120a8c867538f808a1ad427c84b4a71b1c4c35e82af0e614c6e98d8d90a71707a4216906295f70f6c1e383dd15f54dd617a827a92cb050c2e1494f929e26640db89649d23147c26b8d1e9d073a441108215045a3a0a748d375044e083c7485375a6ea3a129c4d011053e3cba04ac04101294e1e0108362a70b158c3a8537da70a4df478c828b1e094df6148937ca70b3d24816828921414e0e9c1828d053e400a9c1cf1d050e3c2a9c0cf370f3a3d329bfc30703fd4df61518ffea6f7241c1f6537986ea3faa9bbd0111e1a0a7482647a790c61e9a9bac21b1fd94dce12391da9f933f249b9901907063eb29b9c38106fe3f427e4d0ed1f920e2c80953718d7a075a3eac6df0fa94dbe321860b104d4db631c8662a6d71a0c34a8774a6d31124066425d8396072412e5367808e012c2e153658cfa1d42042c08502514d8e32585c0a6c315ac094535f8c964c929aec75f12294d6e3ba86bf0b854d663148404a4cf1fe43d687a31db21f4a0cbc64b028e065a3edc73b097a143c93387da819b4d240665287880a4a1c20040cd819a06929abced70fe5033e06780d5005531562c881288e8731543f787430fe14abe3e080ad255d4d5620b848ea6a71bb49a8c8eb10cd4d3e3268190a69b10ec247534b8bbe17bc28353178f024c5a9a4c15b24294d1e3fb848ea68b10443919340a5874b0c2514907920e4d0e20b818ca6831e8c1db87caa67f1bb403a933d90722422940c7b325014cee2ac859aa67323242b7854b8a1e152a99bc6310fe149860ae9260a66b03640d2532b8c8a4caa7f1c49f1fc54cce2c6866aa663) (q (ReplayFast.packedGroup 6 0x122c1a28489031a0ffc1cf804700824f649d388f68917146c5c4873328f210440e99147205a1b043ba439995e6138c1e887830c1219043b6943b17aa192ca3d8b8928f24dca1c7c4e30c82230c5af86090eda0f741cc8cd3071e203c6c887812622499c498841d08621ce42058411193631cc19b8273091610041cf8314871f138c5af9483082e0e64669844307ba1db40a58609259a4d141f083551af630b40ea813b11c21bcc448855f12420e3c0b782270f414d1632585a50f1e110c32d851b0f664ad495784050c66467428c874b28f606221ccc3dd0eda052c30486410f06460448f841711262c1c8df8d910f6610f42018355073210ac64d946f268a31ca9b9c41126814c6e2b28569097e167a461c4e30c02230c0d6948326e6203c98d8417086e1e042479487067e4c442188b16a6e7146c20b818d0f1e110c32d87b3259a4ad4202835d0e324dcc2d2864b28f64abc31981890e9614629b9c719026a05245ab8041243215ac0918129068a4dca957c65b0f6646cc20252658e461f0a461c60109c606b4a418b230f060544a42876d0f46105c48f892711262c1c47a91bf26da4c6c2b585770ade1ecc21e8b4116a6100c25f943506aa2c5c2158398917f22dc46186410e464aba271cd8f17ce18e4300949316d2525c1f18159240636140d88adb23c635042bb9265093e198c09a88f102fe4a8c45f806b18661b9c2715497882e525c4868d84a92f33741e3878319a2525609a818ca92706b46c75491a3fa1722a47c56b247d52362bb8ab4a917183ca2654898ede16d2a43c3bf07b612241a38b02a90b0f741e38b22a9074c3c0d694818362294a1f0c3e1068e3aa2a3fc5770af22b42a3ec143245a248c0c0547b8832064a8bbc40d22ed483e239920f0f85051e09f8147005551e6a1f8be6a8ef4834a3ac3c7195551ce1db87c0a8e34034494908aa8df114c3d992f4a8db1db43b78d06a5eb106497a546ba12e1e6c85954698932169c2f95467966651965d881a915510976341868b0df209728eec5fb23b9518e21994618d624f72a2fcbd528bb06cc6bd545b97b206cc6bf545985f60bdc3fa522d92ca183c916944ca51f177c947404d849a13c402652458bba17c43c7917ca447175c2f28182a43f1774922406982ae01a2880c6150112488c95550cd8df64d2a861c517015111c62ed921e88df11bc236847121a511be865846f2219118e231846d08ce11c4866446388c6430c237910088c711a423190c0a81744947ee85af222d4af604492bd281548fe28485030d6a0d6a8dcc8192371474630a8181030602341f44ac9836606ec536489f913e06bc0dd8bd2913f29940d98ac88f5317ec8e844df8c2a25940a184f3030101ee44f84de80f317ec3b78bdb0f4604d449081810de617bc91f400180f2000403d47a18f42173c3d448858f0219043b6840d110951566a0945519b9515e3c183cb1d971dac765454b8a1e151c2a584bb033a39242f951dda3ba1ea2041c965289a020c91654558f064832a29c159010e0f940c3518788ae1e3c0ac83e5230d51460ab80810301513e0a1818ea41b181431e849f0ede4832a26c1431d9d512e5df81af156951262289214a88f1e042148884a88b162c47354438f1e1e241b14ecb8bf64d0476592eca88318442c48666a87f1c8c5c4543d8c82127ca15543b8c1204ec5ed543995ee06bc52b54378bb6199aa1ac0dd0e96159aa19c58d0cce177c0d045b38c7a16caa18d431035e06cc528543195e206ec51f51d585464752264c2150991499e3c09266a62f180498b455d8c4e15728f9c60123e523662fc88d8a7f31c4c9fc42c585060b12a17c15b03414ed61c193b4a5031154940492984fe24a2999c64726654fd631b93f492271eb448953a78da610ca9bfc6df26fd04b602c812ca6eb1c649ba537381464e9a998c04326e523ee304933083ab17f447d41c1838207521cbc039072d1ca618387288ec71d8434686870ea21d8c3fa542d82aa3a022e1c60b0b854e761f181592739194e3c0865291031694440542b8ed6483690685b0a84715cc25e8546a84318cc2aec0a50ab924c63c089311085139e02e84e70995507624b86930d02192ca115417a82e202440289e6a82f27ac4058a38a80b0d1420d82bca65b049c090808b0b2d267e4cf932d06fa0e1c81053d9868a0b02996d107228e0e048165327a20e0dac8a34995932a2674349868f00520094993833f04f6105c9968363080e4ece3148192a65b265420b843709194c9e4ca8a05882e124a4cec41b280926564ca841b068a122421e81930c8e203a4cac681002e1a2400f91ff132a021c1a382591d52105c102843909112656340801723fe45643478735092e2594349877b257a26544d58a39142a28144ce81d30ee21c8c82549958d02005c8ff91590d1e1cd4349877b245e2654242899f135228c24cfd11f20960de48a349958d021a3c39a932717e6267c4ca84110e46105c8a353278d02005c8ff83db27654af634486810df548be3b7876d142d456634786810e5e3dca8abca1d145a453e4028a3091431dc44504fa98bee18fc3b58805114322842da4fa7a266451c2918f4a9353280c39189a89ee71934a0e4ec3882e10f49664e7f8d261a043bd49658c96259229bc8b71085140624b849b245d066e0cd9421092e1a4c344868112ba) (ReplayFast.packedGroup 6 0x2082a83cc9b063e31caa82c76b0f89540e3c687f4aa0320643f754ff8e460c7c90754fd884a108463e54fb90321b6aa7cc78f237153de2ef941ca9eb529c68581ab16bd077e33d81dea9e706ac5b254f1a2160e1481154efa9623612a76c205098a1b7c2b447938d121a4c3c99468a9d71a0c34586f8a9d31a0434486f88a2f126c28b88bca8231a2424c868f09365042a73c6830d161beaa72c6830d16072c0e486f904b5538e3c194e18bf64a22a6fc159077553761558732a9b737d46f383731c6d098e27984f104c64a6e025929aa9b312cc024818ca9af19f434286faa9ab011c23554d389fe1c02a68c0472909533e14a8f48a99b105ca625205898e17ca8a8c609240a4542a65c1fd03fe019437154c9890a06328a8c609029605ba440c4c311013e968a8819d1f49531e0e481cd05710d7e406843d06be209aa62c493091210f440754c389261224221880ea34b13c48d254c18f6618caa5fc6c30a6947ae2fd91eaa96b1ac4a5a8432a97b1ecc20254bb8aa618caa5cd10f033a3e42a5bc7130e5952d6342872ca967011c0a454b18e4631b2a57c72318f1077633e81dca95b191ca55c41b032552a605f8548922b526c48a54a788be01e4a52c64725f9528e02b808ea9431db488f51978f06465aa4fc2b30e6552763c787f28bb31764319549b8cfe1a34396549988be01e2a4bc6052681524e3c792e3a5c61fd2a48c5fb0c0a34ba3ecc50f0ade1cec0a287d8a90f15bc9b654858d7a47fa06bd4730f45034606880d6a90709d4202547f8e4610443e154798d8211aa988c781262151de0e98390a387192c8e19490a89b428c8478293200950d63258632a7b30f74a1d535b8c963b3e9ad8ecea68b1b9c31e849f23b94ade21e848ea4d31e0c30092b6a4cf10f48c7522b883606328bdc41b27b115062ee854097b710f424648bf8ed622fa3e5c76b0e4649a2256c43d24ed01e603c84ad285a278468589e317b604d40a192a11a061f2c5544bdb8c0218e490b8bdb0cc623c447c844d19561e0c1e387a91af74e4c6814bdb8aee15ec676922b1551218e950922a895b01e44318b331a1612b4676889b1956180431c85770cc623c447c91810eda344a256c07910c6342c3008b3313c627845ed8cab0f060f440db8aa92876340c25680cd1a26107498884551a292f6e44d807890c711045ed886316be334c1e88783287635ea431c41722f64d14933917b082e1db413586010c72218a933d17b0882506466551978f02337a431cb571a6246042bb8862a2f7180431c917b0ede0e3a8bdc441232e1e0c8bd8b40a32f16b4300863924ce1dac66e4bdb97b62d7c8cb8d7b9af6506632592fca32f11048cb8cd2a2f70f44a1d4bdb97b645ec3b68417268b09ac6c2517b8ede2f6e2208bdb22f64bf2956c0db034145ee30086270c962d5c6659181124e23d49b6917b0ade2b2c6228d6897b711045ed8b6919ba465e1e8878328752f6e3008441268604d490c857b0ade521498493170f06337c54e8cc70892267606d81a4817b06dc54e4079817a01e4689487f905644022afcced0f0651da03cc55f017a342c30086391762146c40c887f00f232ac0ac899d19da15dc1c786631a0623c44b2864b0c1e050c916849d12464ab40c286e707ca303a4cec6db1a2a26746818143036220ac8808aa8933b1e0443f8601036220ac5549101181e04d41ed930880f302f42af887f1a1601e44ce487f8ed621fc3078d02933b180431c8ced0aee198c47888f9073101e62af80bd0c2a01e443fc7650ed6513468140798abe18543c180bd1a16180431c83c70f46249c47a936d0ad615ec5548089272601e4681455f817a342c5d881ad1665138e49d8cfe86bf177493b40bd89c619041af80bd17ba18042af82ed17420f8c0ac920317aa1dac1c78bbf0c2a478c0c18a69026a1f2e2bd91f28abf248437984170eda1f2c0c642ed8f0618043b692b6817b157c1f1815924061ddc3b6899d017a478c69b83e1185a1c041ed81e78dce446205ec99d0abe0f8c901876d0eee146c56880bd101e44941ed8c2d1056167c69b947f22c902f64ce855f0c82105c1f1878f02b2110c1dd81e7240635ec2fd8489031a0c7409a91eb0f66235c3fa945910fe1ce464d80bd05da0994202499d8abe0f8c901876d0eee0564320851b0c022f6c40791250362465c4ce91e30e664d148b651978c02465c415937387b629e25edc6010abe0f8c901876d0eee105c1f1878f02b2110c1dd92030c82146c244818d02821ecc3fa94590dbe2f6c8cb8347068a1ccc8ed899f268b1c8c9a2519783622b2c1c78ab497b705644159199010208022afc55f19a61e0c1e38417121a35ec461d49525d9157e20b86010c82146c8cb818d026a04f40a181412832157c3b6936d0ad615dc2b793730f06230c30a8089247e17bc25f91991ad20efc5ed5373a4ce331c9b993f7897e4fda461c7830c02230c69853738a36273c9338cc723ae185425f923ea68b31b41c78c5ca4cf332c1c78cbaa32f1804320818d026a050c2af936d0af62a74565878311870f1c5ed455f8eda23bc47886f311f247ac66583998f064ada1c7c577093e465c331435f89c60e3c5798bdd07322e843b683dd06be2fa43c09249287610445ea8b890917192ca3d435f882e2bcc0db8a690eda1e3c22192cd256a0f841ae835f16fa))))) (q (q (q (ReplayFast.packedGroup 6 0x182c2c985850e2e05648d3948b028625940ef84e703011c5e0d581af14a5190e206876d07ae190c38b4c6b9a3e1b9c60f47178eee1e3c0d581af0cb603c43d9844f0fea31ac1618425221e39248948cd10c2231f40ac85f324861b743a887170c8e18ca668ce490586117c5a5861302b20f9400585f3077a41e423283f71f3e0b6c8534c6b8eee06ac0d780f118d531f69358a4a98d7113c3c787b30fea196c6488abf1696461c9358647183e1c0468f86e71f4a3974a104643835606bc07886430c162afc5a591ab02b2020a3bec6450b0a50dc3be4c258c92513a46ec5850ccd187e2ca8736895f12bca1446198c3e18648bb48ab8c7620b630093148f47094c38041f783ee0cf41de8129008246d236bc65b0f1e056495a85550be5138e41688aa81e306cc36b40c189c603c446086d70182529c68146d787ae03c432384e3289e1b5c3d180c101e2361466592e71a62190420687830c0a4d0493294ee8daf138c07886d71183050c93146d7818203c432391ab0dad22fe1a8946f06a51e8e28d80f10c8e138c30981590f4651f406081af117e514c56548bf8f46138c07886130c8e1c0428d815928fa0304932851b0e661ddc61392e71a6253bc37391668f47138c07886130c8e199c0ac84df2356030436bc1af1595030606084e301e21d1ca5388108abf0f6c603454b893e31aa060c0c101e2138c3098647294e152ca3a83bf0b5a51b431e85fb02b222fa2a5d4a701e2138c060854b0c26191c33386d7155216542af8caa8daf529c2d680f109c60304a36854b0c26191c3338aa90b2a514c6769345181d03063b783d701e2138c30986470cce152c06086d70f46165431e85fb0c8e4994460878328ae50f43918c5c918332ec626849f28fe48ec63547a381e2138c30986470cce152c06086d70c7a17ec54e878328ae4a24391813518962a1a36bccdd15b60f2c2ca945481831dbc1eb80c109c603c4323854b0dae1e3c0ac85fb0c26191c333856b089e4ad439c87a3268a127ca1e8c6b0ba2235c46e88c9118224ec270806b030e0f9453c858d18491e8e2b58647156a10342c692651a52317439187a28183138c07886470a961b5c8d5944107ae103407884e30a962b1c2d687770f1e184c32386670ad6066422792b50e721e8c3918a8728de10640778a8f01823e6a3d1c63d1d961f0c2e8892f119224ea36bc6130cce184c56d859528a60f5c6a093451865152e2d694a7035e51b436b854b035e529ca3a46d78a9606bc63e85fb09c603c430986470cce15aca538cab0f061e8c36b892098fb06bca538d128a9706bc07884e30c7a17ec2d686130c8e529c0ac946d0a960efc45fc183026a16d444e89351a2651fca3d8c528a97529c27180f10c8e06bc68985ad28da1ddc3c781590c26199c2b586570f66113c3fa87390dae232c2a58c7d19fe0f942ac94b88daf17ec37988bf0dae314c662c135189531f66078cff268a162467640f181e206bc6174c6b8bf618f42d84c5ba55e18ca3c8c49f199113063c884c086570cac61646218ed61882625c419032930bea538d0a90ff1e3c22792b481e303c4568479f8d7612c2310c6050f3d03c6a2380f100f1067e3c1934081e3138ca53851b07ae21fc09a8143028250ec6258615011212fc61785fb0c7a16d466888d70efe174c3c180f1237253ec66b8cc529fa31f420688a1018218840cf4c4b89c621fc0a187772876050409a83d7294e146c2598c2f19a21dfc3c191b929f653fc66b8cb90832103424f913288d311a48644c2f89c621fc0a1945c90ff0f5c27194a7248a30bc30a808925564e4c880887f22fa50ec3bb8819237253d4a7e950718d6312c87285fb0c7a1e0c12987a325224d2a617d4a709c649141eb9393287652448dc94f518d653fc9518c2f1a76322ca8e8c5a985f18f424f85b123ba22743738935185e51fc5f954ff87ae53f46258783241a34ec64594ff18b5312e6258cd718fa53fe20794fe98d735fc6498c6b2a3b103421294fea9eb10640c644bf897e162c91f52a387ca4a8aa23c4e300f24e4ca1d8d8f0c821034a238d90a4a319042079250a8771db43b78d7e96a7192c307947c89c7529c27194f491b312f446c46658c22162433244e396a6138c5b4479f8b62237437988c112421e7a5a9d43b035e2d4a957c7b3255e101428cc71d0a312d4e5a984e324d6294a5a9d43b035e2d4aa8dc42924bd44b689685231e89546620687c296a71904a1d84e314a62d04302951916ae543c39b856b0b1a2d4c25e876d24ca2c44207872307ae51fc9a0892f0efe1e0c4648b231276113c39c92b4aa331814320849f0ed616c444e9265126a33cc588543b89c62cca932c64728f50e8630583a09a37174449d41ef893207ba271c1ab09c533ce207926489c74a140cc84e324d6519a271ccf309c60664a3344e38f661064629840b0c12344c32087230eda0f74a3f9341125e24dc3bf85d10f06232446f8cab03aa113c68187f50e6e1ce42b5858d09c533ce205841918a6543c1ee946d0c12346c3c087a312421bcc679943a9a3751b468d8cf3247651fa8e0c5cb24c534263c784570fe933ce32089311a12470467955178b1a1cdaa8ac0492581544e09d88a0aa2309fc819543b9a36543c3c0943b1a0d543e408936ea36746cc0c4550d8f060f2c3d1550b8d621be2a84c1c300a6) (ReplayFast.packedGroup 6 0x22cc48245838a22160c95946998d321edc74b4f518f1e110c3f94ed39da640ec106907e9d970cf406781208fb318e43ec4ea98a1e301a72ec14302fd39062ee92949af753ac8ca4d4d8d760d6a57ec3dd07b62bf263ec0c11839315e02391da985f161c9524c09824204a42c580f28f530ce43d44c07824204a405d856b0a912b3e10993b8926b073c0e684009123011ca3c425f83562cfa093c00b1a26224412f8127159d097e9d0825e92371ad437d489d8f1e113c95a83bd09ea1022270c4bd0ada1382448c00b19ee097c32f80c08cab114c8c7439b82a210ac1cd43918d761ae42e041f78eda0e62093c00b1a26246c603876b04be4cac4088e7d0c16177c2ee85d70b2648dc32286570c12052c0b2800b0caa33b43d992650eee47046299253027607542088899281a238444e8cab112224d43e183dd18a610444f1876b024e1b9c60781f7072246cc151828b1e3d301e12f891b1cfa182c7654ab38d761cba48dc00b035a246a4e2c6f303a9246e0608cf68abf06b4596425f8abe34a4005825f185e355a2afc25f0016342a273c6850e5d097e12f8d2904be31f4005939309ce185404489c500f2246c044876d077e0f8c2af87831981139e63e93930eee097c20b800b138a01e45598c0719821db43c183c709ce4bb48858135082248ac62b4c07882e1db41f08ea9068a1c046359141223210441ed8bf29567105c1f18cc1077e230e3c188c2938b31f49c98ab31a9d246e95591e3026a05042f7948f23e5157e30a863b0c024bb4a15882d026a12742b5922089cf168c3b6863b0c0219546a6425f8c0231f400581990eda390432693931cba04d40a0947b25e6314c8ac840b1af648640788fa90ad62384379889d0f561eb44488921126a0e643e1871f0a7a14ec28a851104be185404481230abe496c07989c509ce27b22afc08902ae246c8f186e5077e049a12fc601073215ac09e8141026a12dc34186c30d6a22f48eb812300c2157c12f83e51955157e2af8573095230222afc55f28ee301a765c00b1a0539769298e409c9323d446f86630b6215ac9694e41801601e467b44a987b612a26a6c783078e05441cc882d2856247c26788e29a53105c9794c7d801631f46178d291a63105c9798d569a53002c63e8d0a90eb497c43a80f098fb002c0d68c7d082e4bcc668c079169531f60d68ace968318fc4504b0f8e3e5004148829d210d2b3e0058b32958718fca894ab3801601e206bc7810f5a035a47fc80f0919035ea15882d0a3a035a474c5fb25c122a6302943c913f181491447a984e60ae2138c2e304e11c5e5678ab9093e2b0a071c0e30a71190e2c987368c3730cc1938c768c331a0401544e78f1e115ca8044d58e463132234c2fb0695112e2b692a6884b04d4078c63f23d5002e00580f103320f5c2258469084a06cc6cb8d5b27261e04214945b287617ec27344a98dce1e82212c46908960f5c0788199081a06bc0d984d50852546c21289450bf618144568473063a186444f8abd156612a44b246198bf64e4ca488d4d0112315226ac1b30016112c6c84469889611a40d981ab16c511a6005844b08d2135421281b329e511a6234840d0eda112c0058199036606aca188b652a36109449e8605116e2cfc3e184a90b2248f2234c44b01e206cc0d58b488897002c22f84690c8a186430d844b033206aca1c461b8896002c22f84690c8a186422f950f246e23ec21281af03562962234c44b001603c422f864708d21866309923088d306bc0d58a4a88970f5c005845f2a1e112c2349237274223ec0d58b7116b64ba43c0842909cf1ea448f8b070ca6186c92a928888d3112c22f800b01e206ac2738b4e8897117c005846910224caa0fbc44b03ed10961eb842488d3117c005846909cf20443a3446988be002ca8783d701e249ac47d81ab16a210962149310824f1dac31f87a112421bcc92a91ea801706cc093800b1b1d049e00581af15b603c40d5800b1ac24e845b4400b81e206cc1eb800b024e10946ab81b30332494c09a8cd30f064bb4a2f442581e206cc0d58127084a192422f881900164e4c206876d07ae06ac0d9845f07d62c84886842122223cfc22983f528f6541c84d84e7161d10969c98b48824f002c0788127084a184c30c92370c8a4e84333858507ae06bc32a8199153a512c56384691595186630981af0c8e199c55f83d724d6163432a8cc11a3e35246a784698f06054430284bd0b4623a43d444259182049e005840d0eda0f5c07884250eee06ac0d78a5303562d2c32287b308be0fac720865b033239f42c985dd24ca494c3198f3d0b9622642888469236603cc84c81271f22048c18e834b033a091c907820720461c248ea446988a64ad488794b9060211a2212c1ab01e22d2c39b81ab035e164c52941e791521e82005c00b08be53ea0efc6190a91002e0ef87770c86191491b840d0eda0f5c32d845f0332113c0f386132742056433385850e2e0b0c21280ef221e39247cf83e500160d4483c82cf21a91c5e0d78199089e1ecc22f8a8f2896461c97a870114f222fc37388ff21b9079e22787b30eee06ac32d81e7084a3924161864524ca2c448d98f51063e429c273c291241d079e227878f0eee06ac0d7845f0c8a48dc58b8a53168225e473e85932382177c929889903ee2c0c1f8870103cd077e321878f0e6e)) (q (ReplayFast.packedGroup 6 0x1ecc43f8319062e421c7bd81cb04f222f40fc805b252515463238551032532669738d990ee2360a36bc76d0ede32622a8c40b1baa1d1c7e886470c26196c3d984190c66063ca0686d71eda3e243f3855108121d8c8b946d78cb605643c7844f10fe1b5c2f9919d20753dee2298319256a487c954823f07d13db67c184190f66191c32d8dd50c66421c7e88613281a3dec7c3818f1dce050c0a087771f163db428b8e792013041c7bbcacb0ede2b3228bc13d028205dc046807f29ca00ac28b85150b313db66ea94cb23b63ddc7b682dd051231027c3d3a10e663e1c77381210522021c7148c4105ba3dda0f3c3d70eda079a494d00916aa24a48445009a01240b41428ffea8bb48ec078545ba21a40cc1059076a8af03046475141a8ae1e743cc9140a8af45343cd9142a8ab088c10b8ff09fab41c4105902892173f5448594f0a0270e1c80950e786e20d9280ad0e706d60e0480a50e7a03a0dd4873544b849247e2a1ec43722e550cea41802aa863110c3c79276a843196c221878f0be618bc3f753d784824f5a74bc0310d3e136c2d784a51d2e1bba90dc1772435462e01993c1231645c2a06c3fb236532161228c84a80b0ac4998521b8082094408c94a2a1e71aa415193a891bb191446e5031887612323ebc23d16b9051639d850f028a1f5a80cc5f1034a50843fa4fd18c26486a226c44d242d3f2e0af92148103055c04091988f8f22dc3e34c9f887209ea40fc81f074d322635a84b68f53147426c84a28cdb184c336473184fa1cc2303c7a90c0d321615881d684df1c241374c83a82e29964ef8a25100e2882530ca6114ca32744038c8294cb20246424a61994e327c4058c8888bb068422e462194c629845368a65093e201c31048ab900a22aa3d3c80b0f4d002e403800a9f5b0abc9f1438582ee06321b6cfad070a3f2c1c3836d1fa13eb67d6901920620ddc80a501986de0e2480c4fad9f5a3ec41b88fb49f970e147e583751fbd0e161c5838506e643ca9f8cad10ffe2014571538380320044047537da6fa4e0c152828f1dfd4efe01a940d00e94d7e0f8800704d91f1e3fe87c6a5474fd4477818d0de604d4914525b8b1a4a8a8bdc8bd031d43360a1935e86ff43341bf837321dd43367ee83671fa53466a188ae927e22cc2686cd0d1a323edc1b7901a9a330e141b68fd29a1b40cc7f0837321e9302676484db2269181e3038d8d1006366a3d4c7a91a2a1ffc68547a990024efa303cd191a19134ea208c2c82a7022430a834518aa4e4ca19944b07ce50b420a8153091e10e409084d31812003c031815722f652d46a6850689a70044a02415382a61054a25847d23e251ea0a9c41528960f9c1f1939301120d1462a861509a6181c0c0815306c619fc34390cd03f60d6c3d480112879134e0448345272650cca2583e7257a0f8c62a861522e619fc34386fb09a6141c261925aa8a310e4955544b81120d1409485952681496e1a281212456106c0a0940524b5511e0a0922aa88330c44028c32a87b0224a168c08a80b028c8ea517b811218540c0834522f6501409e8121274a028c0f7543797da1fec5f55433868a07240e6841b0571433604490cca72320149c8540da7be07023d3c6010f4d4fde402876d0f0622aa9d2c1fb08d61adc28353918eda22aa9bdc80519a54d0620a94c4a57f1a8426d8001274a128a8a9c505057a476a766cecd090244aa86bc155190118660e4861908d53b3686b907b042a084c10491531d9a40dc8e0c04303c5442e028802f01ee01d2876d2bf23810d961b2901921e60de4876436586ca40c41b3910a86cb0d941b69022a63f2e9c0d88aa2a62b061c2f285eb0c6538d60d88a9c9a3719748434869a2fa38d223ac1410319064690b819108ea21a23e9cb0711921cec68d87d2a6131b7c1a2834726ea4b8600c8200a5ab0ab48ed52d384424ea2962c09d0165401e803901f042a3fba7d7cfaf06ee408a95fd2bf258a0a4ca6752c5a57e3cac14f9390a57f0a8415182971e49470695f91c11e020a949c851c18536470295fd00d1e160a6481652b38dc64afa957c45f07ae45fa955c337082a12227f5cfeb224a0dfc82852a78b4a16a43bd52a58f060f3c1cd52a381b650cc31385630bde0682382c3e323c502ae24a886b10e222cc3828839094602ac03a5295805e1a74291929189b6128a944c2af2909491602f80630be605ec1f54fa59f4a342a7eacfd51fb60e1c7d7471d8e3a09ea907c3c7241d3b6676c8912a47b007401180e8a4634dec1f552298bee4c7a2d8c5f70b61488630094908b6717e42d946078c2a5142268c60709a11f6e2b687daa41f17ec98452098f1e4b12487c935121d2ace55985388bdb17b43f94caf87aa0f1465751eb88a64ad28eec5ab0291475615e85050571470614e8f048a6f14dc47751b98052005c0a451b5825e52ca8cac6b70a69464e1f983ba8f8f1eb43e3517d8b5616a41b144ab8b2212aa68ccd190ff6345a894d1930602160a092c58702493e6e3008f9a9a3715bc68d4b1987ba0f1c58c458b8b164fda888c5df07794406218925ea14f1d94a45946ca1334bd462945278e46149a843c5a725a941fe146908e9f4b3e94676503b8dba1d427d4d005209a0a447864fa58afa2aa2421c63b10853e7e3b783989f3718dca4445b18c6e16c275bc3d71d6d3e4632c92089d2f) (ReplayFast.packedGroup 6 0x49c0df885b10b220d44128071000e02bc058827d0629154e6af877728f60c56796873321be148c86c8263a4fe12ca0bac09901261ddc18b82070e8e1fdc7e881650cbe16642a1826302ea13a47bb8f2d1d5e0274017805100e220c44198847104a031405880c115b1098e12e83170e8e1fdc32f8263062a119625b876d0ede03046a9431584c61d1c18b80991fa216642ac85530aae333c12e8777101a1fdc32f8465062a132e52f80c115490c5630987770c8e1d1c1eb90c9062a130c0b988d089874aa497143158e8e191c32d87e10c65098e3bb826308ca2b62131cf770e8e2034566825d098d03ae917902c8133097404982070e8e1fdc7e881650cbe13349358589062a05d404c801f004a03aa04cc65f02ca1d1c3fb8093040e0974266926b1fa2162418a8175199e0c5c323809902ae196c07584cb0046063c3d887af02e61bd413194088133184c049926b1fa21624266825d062e081c3a387f70c8e059432f831502ea1ecc04c43158eee13a47bb8f2d1d5e0274017910b106620dc412885d016206fc06091bc8133333c32d80ef0996006404c84c303f21f943f183150a322342265d1af01d5097618b80930e8e203430986471fa2196c90b81550342063c0d1845b0fca1f840c3946904ba49ac2c48ccf248a18cc05280ec84bb05540d0825d239a333ca5d8598862f024c3a3880d0c26191c7e8865b0b1e4e8412e8317242e05540d0818f03461f943f08187028204f40a19469199e491449543179fa2163c18b84cb230a522a265cfd10b1e0c5ca74809304ba184c323865b09961ddc7968eaf08ca063c0a086e1030e4a3c28a87b326291b860178e27040e05940b98241049a1b5482e900f2a16014c86f807127be43ca265d3a10e8e203456684c71eed0c5e3a380931fa2163c9d08207101a0594931814102860c5c3bb8465159a131e0d784b7896e2fac3b88bd6896f1db43b78bd888cb3cb40838eae862f1ddc28d8f771e5a4374757802f257e436429884b721be1b0c80781ef85462494879409381261d1c406865b03de184c1f4818702aa17bc2f2922502861ddc09e81410e8e1fdc0b28465159a0c5c7bb84c7274a132c74283811d49132e0c385ef02aa131c9d2810709963c041118f22899706bc5be44c78e02398218bcacd07d249ac0908701062e40b461884cb098e1d52265c1cb019e532a263c3d3218a086c82c44659e5a43247578107098e07ec28290d908ca437a263cf2d1d5e041c32f8dd5201e49ac91b822318d5119601786a70a4611949d784a3000e22e441d807288cb133426d870121b907be3098747101a024c91281430eee04f40a08465039211ac0fd85050d36131c26693a503de026c2658f2d1d5e436486f81070dc127f68f380b689d303fc07c8e6c8997184c3a3880d012648940a18c98898f191c0c98747101a184c049922502821194235869b0cf614140fd81e302861ddc09e8fd125aa068c2748ccf13fa131c2cc84cb0a36018c0ba8dbf1e5a36a486e4dbf9cf22b326d4c777013a03e47bb8eaf21b2186626d93ae898f155c86184c70c3113a60498fd10c264e842c6812125761e3c0ac89fd1c3e36fc7118e250a462e3a232c747101a184c049922502861fdc2748701034611944fe8ded1b52333c71182270e06049c61844658c261d1c4068093244a050c3fb877709d2068c6ea8acd1cf20484232887e9cf31c047bb8e619cc23ca40838eaa9cc306bc3814dd58e023cb486e900f1d5e1c0c08382271862049c53c44e9a46e49ac3c781590c261d1c4068093244a050c3bb87f71fa2197c32d81a3199e13a46ea8f2d21ba403c7578227020e31aa6eac747101a184c0499225028649ac7bb8acd1fa205643c7865b199e13a40d181af1baa3ca47808e6d044e30c43b68b809bab184c4fe84c31fa2196c0d1858924d6191c07c817501d60294a604ccf8eee36fc71390091b51024e3239259012527f632d89fc98d730c452d80c114e92e3e6358d5e812723043bb8c99012513ae3b88c36862f2b340938ccf0e060f2c8624093862e37540ba8fd10e8e534c40687f70c26196c71390dd1f8a05040b8817703424324381819d21aa1f942f9805d0126049c2c68c312566086482e43178c263f44279896509d649ac6ea81750e8e2034323818f0eee05c40bb882f1cc2196c71390c911a217cc31887e50f1e1f8c86a831721c6067423382eb171d398632d8acd1eee39842f987e501f23c8c2338f269cc303e46df4dd59fa21d1ca69880d0c26191c02b811b1baa13ac279858912ca1ddc0c7817102ee20bc07580a511a2388c70d8e270f362b341e98c309bab015c730818e8dc3148c9d7455185223fea273cd852962353a18cc67b09cd0c5e3fa83190dc24f4a0bac8c10cb61d1c2a881751f121d243a587e3062e39e43bb8f8b1dce04848044acda8da345c3b88d04862f37547e88613062e17cc0b89262862f13ac02e84ca82eb05d47c588c10eed05d62a887390e8e2034309864702ea21fc3b2948b214e2b347c087391ef605cc18b4f7b8e723dea566c3cb08ce333c22b8f8482eb3e1c3b2948b02b205543a3880d159a2fac68b817519c12b360ac81550eca522c3a3880d0ee234146668bd702eb0f040d78f81159a05d4090502d942a1dc451c4f878aa2184c3238747101a0c5a7b6ce79020e3b9a18bc65b08a6))) (q (q (ReplayFast.packedGroup 6 0x39459194a519a6180c97980db04d633046638ccb0c7215bc3318cdd138a23ba0a2c6390ade0512072c5270a562a7432680e50286183c0c88ba11182155a072ccdd0b12332ca168ba10c9a117c31f8cdb0bf6163466980e519be465c3d69325026a03c497588d7077e22845838411220249046268c7f083a4aaa2c6d42d174214ac71a4589a85a2e842958a9d0c9a1fdc90e85578362334a2a9d08908fe428a295c52b0a4f149ca168ba08a4f149c660454da51e061a293c52719a61d1c3fb80c119b515263fb87468a57273c4e885470a562e822a3c64d2542063a295d3a119a6149e66d865f036632ac66e937b00f2144e6948cc08a1b15643a944ed8c9a51ea271d3590325137ea2184ac898f1ffc61644c38d424a4225dc7b308aa1012254c107015d11c6368870b05ba4d7a229c16123ee215c33983a6884b179c2ed85ef0bc21b5412a84ed0df90e361c68ff304363b4a1c6c1d1044e3b4a19ac1ff279e540a194d14b21460b7483b43178c7e1dac8e3431595c21fec56940e180c20c140fe40999a22201468940938ede0f74a70408381c2020c4178be48107184c07280e10e8e3f44323880d0126020c04c858f0b0a20bca3d88bf069e461c9c98777031e12dc18b83d706290c5e22987b30bc645f495a82f508110c563d98453064e04d432d9087105e15ac319850d0a2614ac29685150326102c18a831704a609143628ed7256a17cc39c82f5097610241aa838d111a23242a38bd0864f073c0e68408862f061c03f898d11790c560a0817302e235ec947409981c202644178bc883cf1bcc07840e181ca066404181af037d026646087470fee197c060851b010603940498fd10ad620343098647062a162418b86410eee03841a8870101321d2c3b687030c42079c1eb911902ee3b740838f5e83cf1db418e83d7081a079c88c841d29260fa2070c7f7064e0d3c62587770a361fdc32d8135028212cc19a8329242e055407081a10fc252ec508876b1ca2127c4fc432997420f2c194433582b21e3c1f2818704760ee41dd83f303250ca63c192ed17a90c9e3bb86410a36026419a9187174250fc1e58783064e04d497684b717761034a4b4327866a1ccc3a594a104a24aa419384710ad218c422987f4864f1d2c17e84c2862f0c543a387f70cbe03043098647145e03845f343158e8e1fdc32f80c1010603943238fd1062e15ac3fb882f06290c5e417851b01063f443a385990fee197c0608093101a2e8441588be862b1e0c1e581bf17a22f545f3850f0c7a1dac9768329026a312c232408381ca024c7e8856b0e8e20343fb8613023a047c9d0926b0b1a4a64041815927260c540938bc917420f2c3c18127177e2f544548be6862b184c3a3880d2726191c3fb8fd10ad6024c072811f274249ac2c6811d2532020c6af8159062a0f0466d4315831e05040b984b30eee34fc6c18c99093e4452041c31d010606040c38135077e0c5469f8d711b32357c5f28d830a1e12f420685b311ae238446488ad0a9206742394315824e2f9c5e48bbf17aa4b9c90693450f060c5ca298ba081cb024c7e88747101a1fdc32f80e5023a4e8494c831481cb197c3a3880d01ca48dc1934329a8fe02b4463852681cb1d1c406865f01ca0c9e2638d1081cb1d1c4068d110e8e1fdc4068fd10b0a024c2b58647214e03945548cff19da12f41938cab09c60ca2193c327230e22fa193d47b069d03962fd8605118233a2049c0e501263f443a3880d0fee197c91b831502aa068c8e884df026a2b346888cf71a2632aca3a8d030c82538a072c32701263f442b58747101a1fdc30980e50b0a20bc68890a7155233fc6768d13176212f430284e3195605642a688cb119a1bcc47c84a9181e0f949018183084a340a2a6caa9097a18142718cab017e153439c887e89c719443c181510732247c46488e30c3a52a2072c0930e8e203468887470126203432f84c681c3196c90b8155034203843f280e528d245ea263c7f719ee0304194c82f17610c9e0498747101a1fdc30986471fa2197c9d089e106520c52049c327098e1a0c0e481cd0d22024c9d0872d0576269a263c4e301270c9c4178465012606fc192946f098d145e518898f001628b2271c3270e8e184c3238fd1065251ec232cc7718ea002c5c443298cb6485c8e687e1210d0c9e0498fd10c260c7c1948327242e116c4de89bf239a2a3a193c093064e0ca418f827d0e8e20343fb86470cb6119426381bf09c6063c09e87b3210e033c0908087062e186a271c141031d131e6508b950016328a232c98d1456049c4ad43179862002c5be431599ee2ec412ec0c11a2106fe56c8a6902eb002c56d409988b6485a049c7470c26191c04c926302e2024c24c85a709362342049c0930132498c4608777010e191c7e8865b0a2e05d471394c082eb3f443a392630132024c043851702ee05c4460880d0c8e2b347bb81750346131a0bac65b02ea45f4a6041758cb605d43f086331c360dac70c4175a42a131a04cc647289e0c5c0498fd10e8e20343fb86130c8e197c12e809902ea1634a2981bf159a119425b83151ac610863b88d50862b0c546708d771a8a36241e084210a1e12f460388cb11a61bcc45685b3071211ca18ac40d0ee235ac6998ccd0a1e12f41e08421180e138c23941bf81ea1ddc10387f702ca3cb4757802f0aa6) (ReplayFast.packedGroup 6 0x27ac3b587d31366114499a921712a51f2e06b8a9d13de286451687cb1982077a3e5c637147a346c3d58987145a18045068ba1290d035e54e864d0f9628b45068781134a035c4f580e512d6270a06bc987141a28b430089a5290e23b458380d70bbe495c92f49a58d2628b434087730cbe2a74409864d130e281c4eb89ff0ed61f4c4db896b88a24cd490b8c0e8fa72834347868905861cec3ab916e81af2a7432680d70f9727bc5058987141a28b4300948711e223e463f950d1136274a06bc64d0c6a18a454e8987145a1804506878101ae275c4ed89eb0ade521c3d688ed11de24e43e988b7083a26cc3e5909881af28b43c086350c52261c3008a0d01ae285c4ff87ad0ade521c072893911de26ec20e88b725ea49444d240d7945a226c32e879302aa06e44c0896b12e60f2c06b4a9d8cbe17c675885f1103249e251dca9d18a1261e3fb89871476330e93c8a9d8be23ac24c3ca2d0ffe201451e87f7250124ee661898691e718fc2e8c40d1539173e2b786390b9e174433188f31275330e0dc896299831a3c3408f7309da1cba65dc7b30cb6126c2d392c6995723bca43499b93f61b9c4cd4c7f94321dac51e4c71836e262a635ca25140e051451e44c7898e30d2607c1b9181d31369b693f513fd310e2ba895c981f06ec4a44a8f951e25da603c60d26c52e8647788b722ed2d468268f67051242d2591c1b91301260e0dc898292df036494c495392de254a580c60d2839170e2e1884f285125be0db896e871f17dc1c74a1194223f241b583751f5d2ac69fe937c954b0d94552901320292a961b2837d20292a763b888da951f06d44ac4a858f662a0e32b8647210d28ae1ef878111d1035e3b5863b100a180406b4a119f92504c1b483732045282612791c093f3110c24649f58ad6500c4fa40bf95ba2fa405f8d7493c33c0c78b828b1e75274615881da939f3cf43ce8f5e93730be40f2403d8d3e136c01e49b58d8246ea4d0c24b28f1233e399870d0e5e19ec35d8c430ea122ee2fd8f9e8fc300e405b45b38bf21f842d947e59d4e1c6e0828e7a8bab4f8ca2d45738ff24c42270c651097a168c24f88e30baa22ec46784e089231fe42c44483936a15cc4dc44458bee24e2189c313249e31021e6c71b04f61a341b14313a85a2fcc1c982c303d210ec3f283c306260fb4831431397e610ec1c9831305861f941e1934903d210b41e6844518ee26bc0668011082e491c38d8c71239e1dc48344445a6920e4c0d280db0bd231443d993f308121d8c1b143cda85a0e4c1f6431388760c4c4d08bf3285a259c1e681cd0396073c2048491126a1ecc241938b13590c4e0e681cb01b2111419f831289232fcca168967079a008c0e581cf249e4a0421d85e913421c6c4d6938b0902072c5f9858d249e49e421d934d134226b4248840b085a3b324e2c20b2189269e63a80c118c1256e3b78783241d25061f192b0925701248d244d182761dbc268492586020d3a470c1552891235e22d93348fb70c0417f81a48f8f06d4543458d8f8e31e463a87f918ed1386270806b0b191f663c3842d0fb51f1e3e387d918a5234e47188d70a951f1e3e3835f8c8e0d7a468c5dd0fd9232e9b387a480f717e424f856d097a01ea463d2d7150a15dc541486f8c7e21ba21fc43f1c5922fe32c85f2914f027425444c3806a130a450d06504424162446c12902421564079486f8bf216d242ed4551d29216e18793ce90b301040a44857809212ca41bc17b02e617ca3f2d3cd03491f8e09d8f9a8fc321bc0b747d998ee201c63a47c798ea31cc4028c768f63191c33547af85b6015442b80c3109a21c23aac2fb27851cd636486ed1206058416e81c28dc33904a6f45c18c1e1702098c21b0d9e136c3538b01038500f601e81308dab014c367821b03e508f611e8e8a8da322e441d80768ce701dc41d88eb0dd918f6128817707e11886021940e8c3b0114960461b8d1a1ae43bd864b24251816377933d00ed180e0ee87348bdb147c55841df9ace077c6ae9263026a0f5c30141df8c0a17b46aa800b179e05540d080bb0c7e201c5058a0903762b1443180db1a46352c4a084bd0ae623b447788c9116e077a302cb5107be06e46ae864724b2180e2f68d5500162f3c31f876b100e53843c1889b198517b622f85ed2a1e35722f6c1b927262d422f3d26f031d16661f1878f0775163625e8ea88b131dac3c0924c8aaf250439d88ed11922c1c93994228a573ac422a87b32031149699b85ec89ab19142c2853883230a7476340e59006109c3ec40bd99ba039454e80bd195606440dd8cd28323039454e80bd195606d42938b2281cb02f4655852b164603940d58ba081cb06446698647017a1354660925901c9135673e932b0bbe3ac440840e5817a32ac2958b2313a2273c0c88cd307aa4994626924f18fe0c7c92d8cc7081e49ac65d80e50c821354287856d0a4a332c92380cd083a11542398cdf0f8e229a295c0bd0a4e064466945278e8e020c408419181ca02f465589cf13a218ec0d981b903762e845918a9d10c6151c9c98cbb1982332c2ff929e81cb02f4655880719b502f60728b23017a2e840c881ad19a5144e1df848c83233374323819106be337a0c8ccdb0cbe02f45d081910182144a0c8c7f919b502f6a528cd3017a33744028cda817b039459194a519a602f420b843b034a)) (q (ReplayFast.packedGroup 6 0x37dc708823908d130161c388190f730e1c70a8c050c0e2e841bc8e030c5e178c3f787ed16460bfc70a838718860d2c1298e0d0f72233c7074c438c5e178c3f687ef05fe0d3a602c6250bae209a1c3cba116460de47018481070e38125d0ce130b4a1dda591c5a516461ddc7094b239bfe2c8c14a8dbc964731dc2d287710eda31ba587c5a90b4e1ac49674b018e1a1d4257ec625031d2b1e028810100e90de61bc838106ce38147098e0107e6381c5058e0f1b7a0a8c20c841708ce314a359c6b3254d117617f847f0fce1172552c625032512ce31685a50c4a038c2594a9d8d361ab49538e128bb3175c2ec4a83904a02c2532c1ab00e128f61408f48945328a451e8f15051e3c9251ec2a505224222514cf2b21160a348674a25961e5004141909694332c3c8634a0f941e0a5414e82832005283e5078f0b04fe3c72507c285052e3bfa4eac9d519f928362918e4a94171ae49534a078cf619f43a74a018a42393a2bec57d1a3d27fe2d2943493ef42148b5821b1dc527d600f802501d127ce6cd89ef8ffa36624f5c3d507ae2d9a4edc9db1eae4554290915a8ab719642f0855b0c65276e4ed91630a3e3d9a4edc51d0a463d6a4eac1df1ac9274e05180e8939b2b7c3fe8ae09217242c4e693b51f620e047ef436593a640541b249d3a1ce2a924e6c90b276a0de41be8fb4939301dc038857d0af315e46ab49c78e160b749dc920104d92716017810b00e91d5611d8754864b2b441928c9a8a971dac2a549c389b612924c0c035257d256631f8980807f00fc4ac49c1805e30124ddc43b26a926de22481a48b3305642cc49b3882e40c23d4c6a70f5126c619f9308934b0a54969438f8c720e3a4a4c285129119de157867693431c3461f499b856a1cca4ccc7f924e1265612093e6930f504403d455d8c5a15724c1c0431341146605385188e3b029c38e45018a0201ea182c30503ca1a149d8489d8bee392212bc7b31139013612b804c930317eca1549778c124a2a4bac8071d6d25ce403917690871fec421443f87ae2bf2121c6d9048610fc9ea496b82d201da4afc64d0c960d6a4acc6af258607023aac05b0ea9255e8b4904d044e3b824a7c04902910c4618893b692930b2405093d091a7228499090f2914300dc29080fd01651f4e812901f0f2e408a3e5c1d31d0e407c10d8fee8f570dcc1bb9050842308443d59211045608a474c47ab84223a4c82c822d20c9084610887ab0426085475c47ab84223a9410d90c48423084410c82171d55087610e87ab200e084410c900a843b1f2c450821d044a416a3e5cfef1fda08ac7fa47ab8412083c4e247a18cba18cc2f292148eaf15bc56346ff81460692210c76d084117a677a8ef906d63bca2e8d04d1fd20dcc87d45c98d524eb22abc847107912f633f924a890710ec4ce407b80f6120a0cdc5fb0b46194425e88d280f701ec20b80170052035e1ff818c80f7066c5168a0d219a34a406b8995120e4af49178557144a283c500899913ee1904373807a8aaf4334516819b01ae265448392bd244248bc1df8d2913ea453c62688f111f2266c3d040d79a5243340cd841701ae28b4506940712be256456587ab0aad16260608a008907278c24180d7145a16240058a248b13035c5168a830f66162409381af0016257a241ca2d282e035c09381b327f5066e0cd80d78906035c4c78a2d0ba225dc51285c908823a044e685df0f060f44a0e8a0f0bd204d497687f70ff24a0451445e9931e172420b843b0d264c94314890e8b93174406b898f144a28b424189770c1228344ef8a6507be17a44e687830dfe1724507813b25d5172651284970c96172468d87650f66543476c8a288dff25dc4e6814f0f06277c1ef8a65144a182432884970d261a0409a877525da283c60383eb0eda27dc75b8e3f265117a644d898e8ba3120ca1380170052191c8d14589900e200451e4483931e19740aa84830b12184c2e845898906263ca16815501ae197451689df1452200444d9217139a1e4c20e83cb0bea183c50785891449120e417898e81af263c06b942d1d02177ca0e843b034a17a444d8483004a007c07680170122197c5168a0d0d121a043ab833b05f20cdc37f87cb1336167462181e11da51f2e32f894e8eaf48c474f45e9887617a44c3865f145a4e8c3e58e7f245e1f4c9d18a0d0d1e1a2493c87571d0645ba3e9c68f0d12203c3a892b48f9753dc7404483945a120c580922e8f5715d42b7895689072c045168a0d082e120c4c08975198225cc2b78557a92a4862241c441130e28b450684831392285c3c183d10c7620b42b787d2890728b420b8441130e283431b8601292a16d4379892111de4604a438cc1138d035e4c78987145a283454e80d7090627bc3c089eb0c7650742ef860d13aa155ca2489b28ba3226c3c9448381ae125c4b2848308a24cd4607448381ae507430685df153a192c24b89651306346c3d58987145a18045068781164618ec2e8848324ae24e22e8c55701ca27cca3d915881af2a744c3865f141a1a3c34986890d02035c68d88130f561f2c4d285d112d627042138cc118d5174651687810d261a043b98a0d0ba225244b589ba929303943e9ccc113fd174631d8987145a1dac3e981bb0372226c4a485d113612526228933511c225224d2ca2d0f961a4c34087730cbe2a74409898713b6) (q (ReplayFast.packedGroup 6 0x169431093e323b21b047068e091c2616bc3cd8c29043237dc91185a6820700ec6f59331007637ac0818625022f0ac40ca4103808616942d58177029104060228d4c817f1a8c10780718d9e1bb201dc3791c0600ec42c8afc807702fc7058da70076374c0818051006601c4266810127c21ee2080c117017e04046ff83791c06094c1744071820237fc1bc8e030f46045a01dc0bf1c16045c0808dff1b4e00cc25c8df7041a014c3dc8865107200ec07a807100ea059c26684d91bb6382402484b28077369c08b81011bfe12e46fb820d007600cc3dc885f02c211a41bc88b51c0500ee05f8e0b020237fc1bc8e03022e094c6d3803b068a045453c40bf822e04046ff83791c06094c6d38033007609f40a68dd3017e03d419c8dbd013a07446fb820d278e1ee20e8c62f27ca26541cf8408817f374c0808dff1b4e0de470185e503a202fc23d891a817f369c1068df7020237fc1bc8e03022e094c0f8862f0bc60d4405f9459102e38520e8cdd3020237fc1bc8e03022e094c6d380ff14f1053608b81011bfe0de470182531b4e00cc317862d0c4a047425c83091bee381c10687b910be05842348bfb05ce1e848f48e10822f383408b845d1b4d045e6d38033044e1ee443388eb10ca20e48f686a3020237fc0f8803b04fa0de470181171c16053470881d100ea01440298dd31bee08e436f89b883a313346de81d10a3602cc04e8dd3023a4b6a0e8cda709b6382426685a510ae2bf20a6c3791c06369c01981011bfe1a8c11387b910ca20e443388eb022e382c0f8803b03a21b249dd8531057e120440c8460822f137403a805100a6374c6fb823913721b1c37641019b4e00cc01d827d06f2380c10f87b910be219c430816111d6220c0808e0b022e053470882d1066237dc16182d51c0e265470686a309ba4eea0a6cda70202382c08b8033043e1ee4430888310ce23ac43288d5107200ec13e8d9f0b4207b470684dd029a0ccc0dc800083db369c0808e0b022e00cc10f87b910ca20e42d286d303da2c3c0e580151bee014c03a84cd09b2322470441ed863a143a080cda70066087c3dc88611106219441c885f02c20c7419784cd0d7e38341208dd300a2040403881ed096237da0f6c165007609f41bc8e03059e07b419683930ce909066d3832f04821334019821f0f7221948f681f1007609f42ac859d0b2e03d428d80b91b7909066d3831d065e1afc7068e1105ae04041208dd2865f369c019821f0f72219441c831d00760de470181d1158e374c6de82bb021201d40298df70d960ebc70642419c1a15ac6d38033043e1ee4430888310be05840f8803b04fa0de4701862f0b4a38441688df704821b6403093d70402309c1d282c31a1230b461a8c310c6e381c19787d10f4d07c66d383871bfe07c42a78e0d0d7e1602365c03b04fa07446de82bb25964d4c70846bf8076074429882ba8b030e1c6d380331bfe087c3dc8865107247b401d827d1b7a04242bfc075000e02ba2a7cdff0a9e15fc7088dff02260b5a2bfc21f00661ee44328839158e374c1bc8e030afe37dc029811300e915fe12083108a9f13346ff81131bfe0b5c70886d32a16143e01d81d1057512c61bc8e0304821c0216bc033043e1ee4430888310be058401d827d06f2380c1688df704821b6419882c305ae07946e942d185a22b3a0f8c033043e1ee443388eb10ca235441c91ed10be058432f803b04fa367c31685a10b4a18947058117029a383428784cd09b2382435a84b10a3614f46de950b01661b1c36c86d3000e37dc70882d103e1143e1bc8e03022e00cc10f87b910c2220c4328839007609f456380751ba6014c6fb82410db207941618330829b045c10f80330d46137456386ed0de215fc03a80010b021b2436686cb0c12143c0a688e5119a153a1c3cda706f2380c3e78387040e094c11c8e0d1bee014c36780330f72219c475886510721a8c2d285ab0dda136c7048dbd020e01c40b28167129e376a298c5a5099a136c70485310f3d118670a85a90b4a1bb423084db1c26382435f87788f9f18942eb8487104d0e1e6d385e5070e0d443e78227041a38346fb84b905ee374c48dc1a11c0e03fc0ce8a688f9f00cc2f287b910be21940b0883908d2374c0d0805101fe296c5328a728f7300ec13e8a9d22e111a6161830105f238449dc8df688bb041c6de41a78da62c3a05fc62f0c5a17842f185e5044e08347068df70972516417d82f71ba638442b48e07034e1f3c05f43879b7a03d46d38387023a16542c98dd3013a117411387011c191176019803b04fa16949e2886522e2070434d84b11c110e1e31285d70ccd0ba66d385e10bae089c1068e0d1bee1c0436c845c807717842eb8b23070e301401d820705d2369c113820d1c1a37dc38086d906a6165422ec91b0a050ba601d8207180a0e1c59183530c4a175c08f866680770de470182e9006600ec6d388591bb50ba61c38ba116460de470185a505d20d4c1288da7201236f2174cc4d01ea0de47018b23070e1ee46028c431c1a11a45d086ad0bca314c5f9917104a208e419e88651b4e37dc620883900a6462c03a8393083e13747038e0b023a11746e982e91c2131366028dbd0bae0a8c7078e7d0e65310e31282530e0246ac1a945a78b4e16ac0e5805b005618b40478119015121662d285ab02ee2162234c6cf0d92) (ReplayFast.packedGroup 6 0x18b431285030a7216842ce8e4b1b6207bc2308347068a153c72a84db05ba076468f42dda75600b429881e51bf6086c16e8bf31cb20a2494686bd1be114c633d93dc85bb086c16e85308a9f047408c8503068e1c020f7c119023a17cc2ce8db11c9651a42d0862d0c4a14e428186670b4e153c26d8e55023204746d884b91bf6392c01c862d0c4a14e428180f50b7a39643378e570e02081c12481ef1be119be25c8dfb275600b43028df1056651842874605813e083414489c68b7b03d4369850f1be208340f78e570d624a341a186fc8b4f04742f985a10c5a189429c81d90c4a266c0c9459d8be6168408e862d0c4a14e408c85030cce169c2ce86051b5e137472685bd03b215dc2b68d6d1436069c2b045bd823a18b431285390b79181608e862d0c4a14e428f85bd99ee355c0d9939901b62f222d3c345068e17cc2d0811d0c5a189429c81190a06199c2d386050b7a394a302c58d0cc2355c0ec93ab005a0a249b88dee8b4f046428f85a70c0a36d43308d568c0b18942dec4850325169e26c8d1e8b43047431686250a72046428186671b9236846e384d90b3a0d143998dcb0a3a347a2cecd372732036c676858183662efa2a7cce51a3a27c40dc81b316762edc95081808a6300bca84450f8d6e092437e44b18d6e092437d44a98af63242234c07b0ea21d0c3a642b78d7a0adc29a4461867e04a222ed32721e10ebe812836920350c261848e94870f01bc75c437d87ba04ec3b78fda86f318042fb8d8886e30564382436f8572058c2c64309861241ca199d1d703010cbe3078ece865b2acc3994309844e3fc2174c855253907660ec8a0d1cad0b9e6fe8df3041a36d216bcbff085e2dca16acd151a261fe468842d1900227ba12dcde51cbe16bc72742418e0e148c39341f38dbe0c1c71641ed84b608745f941d98a3e28020e8c70b00621b2443e88a30e79059e8f684a8822f00c401dd3c510f500c616593bc805b00ec6f5802d141200ec6f5802d008600c46ff862d0b5216942d586251c1a045c7048dbd03a2384c0b388590496376c28285af1c1e14fc2918c1b042a0ddc6fb8e01073e0d8a0b3c167007637ac0e88e131c1a380c3cd80311bfe08ac6de81171c1218b431286bd1c1e14fc14e8523184207646314167807637ac552802d03a2384c701804308d608d40b3836b1c0107462d485a52639045e2d2803b1bd647ec01684f325362a9431686250a7a0adc8cf402d954a00c46ff803b1bd618b42d485a50c4a369c0f68165005a38340e8822d056e36f47078109022e382494d91fb0a7a164498e8ad915961dbc70941178a462602016c03b1bd62a9408b8e031b4e00c40168dfe83db00ec6f58aa5022e380c6d380311bfe07b4016c6b70d6609340a68e1323f207eca6a802d1b7a09f415b8e091bb6042470785230b7a07c645c8845017107b601d8deb154a369c0188dff1c1a08b46de810903a209f415b8e0f0d3a07b470484db252a148c8e58911121219bc37641ed807637ac31685a50b56189494d91fb009614f40a485911bb6294c09d8aca83a3383401d8deb1b4e17842eb919f1c12141c26d81ed1416534470981d11bb507b67048dbd006237fc31686251c1e14fc14e93da83a3369c01d8deb022e380c8cf8e0909b600c46ff822d0b4a16bc01e8c1718b222c4483823302c233a46fb831f0385045e6de81d11b4e00ec6f583bf022e376c0b485d70bca06140188dff0b4a178408481ed253647ec284859114a507b60188dff1b4e04240e88e0d007637ac1df81171bb605a41148e091302148c70783831416384a0e8cda7007637ac1df81171bb605a42eb85e5030a00c46ff822903a208dc6de8aa5007637ac316862523f207ec15b8e090a7e383c2918afe83a30efc552816706d238020b3c5a90b56178c2f2919306c5053612681e2822f16942d585e50bae011c081c187029100c60818da7007637ac08b82311bee014c1248e0d0062081c6de802f0566383c158862f0b5216942d58407020e0d8c1c9925d10d621c44598839252a01d470484cd23f5045e01d8deb00620ac431785a90b56045c0a68363073a10120a6c03b1bd600c41588e051c0200ec6f5836f06e2376c4488e12822f00ec6f580310566383c1588e051b7a040c6d38e03022e384c3df814d020e29f41a2846d1825053601d8deb1c06040c6d38217045e37dc70686d90d6e1bea08bc03b1bd600c4158862511220652018c03b1bd6045c0ed81031b4e00ec6f58117109e376c0188207046209141248df71c06383402986cf029a382426d896b106205840f98393072a477c700414d8076467c6f54117820600ec6f58e13022e05341038231048a09246fb8e031c1a1a7c3cd94bf1c1a1b3c6d380531c1200d426d86ef120624240b0883903e60f1403b414d8076315c6f54117807637ac31281171c06053470686b7190a06520a6cddb007637ac08b8e03048a476470485af020617942eb81810bc2175c08186e50a0e369c70484db0b4a059c59e41178206369c6ed8031007637ac2d285e50bae0efc0b48185022e081c11882491bee383402986cf0d3e1e6c74b8e0923f6133430241178206369c0b4803b1bd616948ec8e090b5e2d5a081c03b1bd64cc401d8deb048e045c4488e130206380c158837d1c09045e01d8deb0c4a045c6ed81031c0600ec6f58043048e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f49c686bd21464e5c04f811722952c6e58d8c729647345c0938bb495d3049c5744b1d9e6e4074151910696371c8c6ab4b0f8f5a17f2582c6cb23b6011c0bf48cb90ee4a72301cf3d0c063cea307c60f233e232c2e04b03885a4a7257fcb690e462d2a2a5d23b0a952b963b892e916d92b3e689872319ed2b0e676849f19ed1a6639185288b8b183c34c85c4895f12bc93a4a4d8f6e293244bc93f112e2462559c47d08fe430254ec2a321c1261e03d80db130d2a0e3738d3694f3201c6c74a779636127c58e4a658d7a4e5a526d2ef0809215e22f8856947b1a749e549c38d42270a230c09d08c1228615188a0934b047499d44918bf61242204c7b30811153e019854e83b3148c0ec47a9806a1ea2315c6a313491576315855c94570c0408e91e8815700bc055489d8c6e227239ac21b0e6928a620c940c914302744504a258ff228aa3d7c0a10f5d180e35c86028e7f0b8c39f438d80d60e322fec5fd1585024e09d80928ebf295c0058a3e8d331d7c19745c38a2a1a62199d19f0b8504ce099815517e20cca1e4cb6d0792338250cc49909362352507d109212a0b8c7c645cf9ae6328a072c73b0b9e0392506cab10b1928062b1807a93e3484c39749ef87aa2bd24f0d1372052083c83849c7949a16d24cdc051277d265e3b88d9293031b4c9b2812a92d70a04869494fa4f21154968440988aa1022494c3c11641222e3a5807b11151d063a080ee92370fac39e46159d62177c73e44bf8c2a022425f491583d241e2481c439273523966c38d690e7632521c4d31b0b350dee1bd83890ded23562b4807a91a7234461948cd919a234c81582a51e11234e15082a31e8d23463918b8e919b3d74821829f227922d60608be88a33146431943918c1624541c8830c914719147c84891839e07241b648839d9240cc113914290fb3d348a48291214521c61488eba90c33af410d906890b33f0486483772175215e21f83d507a62c121d0c3a1212e27841449020906710fc8bf465980f6196484344b3896643bc80d838121fd12ce259902506ea44923d3d3cd1c5204823a1c7430f4d20c602986cf267d0a0614090a305323c82140c28305023d32413d44d104e54448694827a5ee0a04808481b8932126c2b0807a902f24a440b881b05020a6c801481ba01a0a3c7fd481792522d5415094708fa31f4440b8f2305363cea40bc2a50532431a3e8d0c11e6e0a7488342938fa24e2414982991e191f467a69033052a434a3e7ca290f9e1f441418a3c8fa31f3c85082991e391f3e14d829d050a3c623dcd37315b10ebe50783ae8f4f3eec7dc829d1ddd1e8e8468f1f053a42ca3a6c2851ec91d0e3a1828305223f0a3a1cef1050a3bda39eca251431154613f82951e411426808908f05123cba1d7c509075e0a8c2a843af9e020a2c78a437f86fe0ebc7db47059e1a404414190048dfb0a7470d46e59fd61b941c083831f6d1b967ee838b20491b3611b91f88d97010c8ed46c785063bea14bc31d26ee0a5c14a8f668d0b10f437d812b0f1a4ad21c3c6d91c5a0e1a2ccc4430b3119be46894ca870f05648cc870081db015c07780ed242e4e0a04bc345068229e41a083450d0a11fc363866f012e0e1c0d88c2c870f0d043638b7c812f1b2c3a38ae50cd230c4381870116ee025c1ee83868d9706a43a38b02898f131c61846c788761a12359c68710351a163638685090a1fdc1a2834109da1b2c53a8a7d0d66290453b90cd0d7e1b9456546cb983e1b343fb86b31482433436581b10d7e2de4372c77125451b2e3fb86cb16f51ace3fb865f0d6630c2366c7f718462e040d886cb818230c2363c685090a0d141a092170326191c53c8c2d036e2c0a360c401238a101235fca790af6307a359c0c116f91a16337841b091919be1a08345090e11ec34283e30cdd1a1623d8685242e11ec2438345068219ba342c34116fa121c1a083ed0d0a1d1c269468586820fb461884870e8e1a140d880c109da3072342c341068a29e233ac16507d90b5e5c182d717e919be5818a79035206dc5be8c2d25ca2312335c67b0d0a4d5a2dec8110cd5033692380cc8b4f1bcc65545a18276256a2cec5850c8a19aa29ec7b308111426507900d21160a2479543df8c7e1eb43fe83df0f021dac91988e889670d9c1b5905085cf346417384b3036e06a45d744b39a3206d417344618546234a1d0c9e105220a8c7fe430da85224cc1d042e79a320b9c0dc81ab14cd0b9e55381ad14bd0b7622a92cc856b0c3402b8559023606020ecc6a70072128a0c0c0a301d900062f9862d0b4a1894a34811d0232076400081811b724a6c2ce853c8303060415a804915f90ad631285a1031d060608c8da1023a372431286670c5a16ac0c08187009212cc16e85090a7a12e412993ab1b7600b410682b50b4e2fcc6e782870cc237144cb8481019e0d2a15ac625056900060ec85f30c4a047408c862d0b4a51a4230851b0a7a4eac016859d15fa012425984cd0a1216840b2818700020ad615a8192800312e408c80f50b56169c0008da51b6a0a242c64001813e00bc0008a8310650006017800100e60b9c029858d051237a22d3c253090e0d2ca7380ce8b4316948ee459d856647ec8ec82490a11153e351822722e111860ec85f30c4a047408c927f05bb169491f84b283df014c106807483b3046408e80f50be6) (ReplayFast.packedGroup 6 0x784067c047031901ce08380b8807f3b247a6803900a2133481986af007e452411e807322761284062c23d018a450c2a7816710c9031611e80330cbe1ac49fc90a3018a02bc42091d3275a08342dc9076818b03d407b859b1f3a156425c832480e7042c28f93ae807f40cc76480390a460764151803f1172220c106884520ee229c25c8f9c80a33d3403990d300a2031489a91fd24da01149c79033052648b48a180370c5621948f68889027e3e7489d811b24f5031e13e9484818b031c7a6803900a201cc86980330cbe033c9c690a30502031489d859f01ea045a062c09f0072044409f8243107a450c8fb80c50062452a067cf4d0072434c019865f20660a4c067886523da22247ce813f272a44ea09fc111076e02e2067c1c10c56081c104914320ee1ac474540c7818e44ec7a691490a461a9c03990d3053a00e402880330cbe167c07a811b01723e740c68841107a211404e813523ca47dc0de93af072e252412085ff0c6e4fd4851914b11de1bcc2da80cf018a450c2649077046a07ca062c6d30189033e7a690d322920a74160877118ed031e7a691490a461a9c03990d3053a00e40288111012a02e48a5884123ca076426b91430da6318416080c5849e48e2028c051226a065c764807321a6014489a91fd2066087c149849704a63d3401781091c8a391c8a482c10b9221948f68889015e3e7404d809f21460634a6c81cd0092192c09f80cf031101467a6807321a63b2425380c5229244ec01781090066197c2cb854304524e348518281013e02bc41e91f7108e00c48a585591f3a014416480c6845312747a68ec9005e434c08490330526087c357917110ca47b441c80af000e027c03a90a318121c4c8d69142818b44ec01781090066197c14e86a70a4602e4420883d108a479441a8847037a130c12091432296165c2a185591f3a014404e80c5018e0b0c16782d320ee44ac4ca910d045206b44e044a784a601cc9b0426f800e2712129c0731d9200cc32f82530ebe434c7a6810904de44d48fe879f0d760a4c32589331896231a212d48d157d09be26c85ec84a73d3476480330aae4522121c4d704a5025605c91ef279501ce0398f4d0066197c058913b27320edc04a857d22922afc11e8119031a527c0209033258244d435793af09ae450c12a86b1187a10942b340b1823e167a04ac0731e9a063404a91431d2244d4135926c812b00cc290857d157e04647ce809d04aa4e3c89a80390d4e02540d080b11082479460f8bc9094e06cc0ce8ac322560d1423d82430ba9094e28f86a1275d04de34e85230c3101ce7648f4d0066197c1298073228604dc89d859f023a03d40c68f9d00a209bca8a913484df527c76484db1d9240cc13793bf094309f439941379e9a094c03991431d92137428f8b4b026e44d211ec09f013a307485140739d9200bc019865f0d624fe411e90a320ee027c02980732276167c2cb811d01ea150c7ce82db018e212441288a704fa0a24298850f206501ce35893f921463b24019810b00e615dc28f8ab5226a47f4819826f051230641a18c5c80e73b2408586b1047a41dc02993f92146027c0e2802f0162210441e91e5106a01cc89a81978f3e04de0cb92c080e73b2424a84d909421c94251807500e604dc355826f1fc24534159884e84a73b247a680330cbe45242ab80f504a644ec2cb811d0a8606347ce85f90c3a148c89a826b29b118768a1809d1d92014401780330162210441e91e5106a211c26180c5226a06b48fe8883138117e60198ec90aae04747ce865f0b2e150c2fc8523125644d22fcc09d1d92014407a802f006602c4420883d106a211c06281ad1382081c3804253a2921484129914309bb137468f4253a29214841298d1f09b2318489a82a323fa40ca129d1490a4200cc2ab80f5005e09f412980b9054e210481991d323ca1aa49d487a9041a44d483b86b50479155e32f859f2276042c2908abe876f148428f91490c3a44d2195c5210a4644ec2799134864b452c302907684df3b248198883041a1ac411e907684a7428c8a4827d013e0afc13791fd10f644d48f685230fc108e63d98c5a83d70f5c4f74033a50a00ca03bc3b712e500ce5b9889b16aa09f45b98199006603d461d8cc328f6493c7a6873b0c4e192c2a180db188a53647ce94ed226a027483b8c170f2200e40f5855680672d545ff803308a2039c13991890d8100ce4948b5504fa0cac4dd832521a617e40b28033221a0f041eb8cd48067081c128824504a608e47649033228641dc02980330a9e219441c8077139213343af45f98bf22e824ddc9291a150cae1a8832b21a524a65aa8441136626ec1a0942d07d917e61ea892889c317e42704b4b8a42147c5a54c2398ae0632610c21b228530769d58f9c8f2332fc3c88cb898370abc5c2432b95a20cac6854b7396e62f7260bcc8f1916127c6494c059f3a03e47a6435384fa0d4a2abc0af0aae03125ffc59b2276355c56885711ad91cee6b68d910ea6452c39d8c9a97f752646c64bf583522aaa5f9cd5d018236525f8cc7d18612ebe223848e957b030455e425d84ba33da525ca550182292a5d0c3eb22192e0e1448f4c96ef1d5483b4b739aae03046c64b558e662c6c8a4475f8b3e44ea0dfc75f037e06d4579475f835606bc3af8a54969745243cf913496372c6c6c741178e66)) (q (ReplayFast.packedGroup 6 0x9ea110c6db0e5107be5578aad0ff22aaa05cc9ff0eed026604c81ef1b1a20246cc40b59abe355c4028d60800702d400180b883df202c53c41d18bc618bc3f641c18ffe2fba047c899011d065e135890680eb00bc03a418988ae52720b3c2d505a227cc4038d9c828f2aa456c880715b504fea6a818c822f39c476385231d8104469f8831515bd042e0858ca281330264685410b993620146504109a7de4c0c97f8d9c8203044c38d40fd95a22b6c4028ad881f70c0c24740ed847e124a062c49911a902fe38682ab05ea46cc3d98a070e5d02c63848291103d02be15382f50699025608f83010ab228ac2868351089203b2045c2a31e9900c6979803080e709f48ed4051861e11a2025c4ff016100fe212803b8af615f2019c757157d00c60189135007600cc1358100807700c489a80330076012c01f90d325120a047a68051006600c489a86bb0076012c94490a3013e3b2401f90d30212257c01784cd011644ec2789143015e2104039869f229a20fc0ca408b80663b2401d8031226a012c01f90d3018a3d3408480510d76257c01784cd011602fc44389092286025442086f1032a20d441f89c522821414029910d046641da062c2070a0902fe7648f4d007e434c0848031226a00ec025802f00660144266808b110e02544208835138a014c282823720ed0256057809b013e0cc485182c3183500fe0189135007600cc159919e80773d34764802f006244d401986bb00a21334819803b21a60a4c084821f007e40cc8b886ad229a20fc9038d0c811700bc8f6883904de02ba01dd0331e9a3b2401786bb099a022c01d810b2276031427886a32285022e819828927f2428a01dcf4d047a40cc01780af108220f48e9883523ee153c8a1803b1f3a12e40f7907680774fe48518f4d2216142c103812b229500ce018913500a213347a69149006613dc2798045271e0cac89d803b012a434c0888abf011607ea04ac24703f500ee8a1914922763d3481982a3012a41dc01d82c118c100ee7228e4700763e7408c823b05f226e49e694a302b21b8a04ac20f017e4d44879403b854600dc34e80fd08c202541078b77229500ce8a48031226a125c02884cd1e9a3b24017803b0392012c361929b12be00cc8698109053a03ec7ce8117227613c48a1822d0d3a20c483b8061032a051c05182bd233d045e7648f4d00a200c489a9149007600cc869829d01f63e7408486c30096257c94d81c9005e125c26685210172210441a846b233e081c15e89c50146013c0a381948067014401891351e9a00ec01980b784fa467a019c031226a3d34028803b0d86012c4af8ec9099a00cc32f8e451c8e02dc89d84f122861a7407d8f9d134a452c08b90a30e6a41dc11881fa822f0a9c17980a3031103ee01891350d86012c7a6802f00a213344538841106a442c103846a816f00c489a8f4d00a200ec361804b1d9200bc266810b0a4202e4420883508d6081c11889c500a641da01dcec9005e133481982a30076434c084821f0b9200fe43291ed107215fa01dd03305463b2401784cd0066197c01d913b09e2450c441854f10ca47b44538f9d134a4d4c8a5403ba0660a8c3548ec9005e042c29080950172452c42091d322e2081c44186b5025500c60288f4d007e00ec02181c121a603ec8a480c700a200fc266803b03823d3486980fb229202dc27f91430d4215ac01c84950066197c9c690a3038a027c0f28639022e3e7408d933b22960b2c38586c90062074443c882923ca47249dd86e9094a1e1411587671059045e01c8889107a47dc13440b7a1a63d3489d81170a3e044401c80b7017219c4350883d228647dc7d68167214503ee266832b0d4e076414e813f239602dc0f280fb122244ec04f8f9d032e428a0e0c03b007e07048a481f18d7a0acc31041c1807600fc02884cd1e9a0cac0e0913b09fe450c0f881f384fa4cc20f8c1d92396244435380330cbe079451e809d229626947ce41c183e209f4148862127c6428c33e914309ca3e7404e81c083e307648e589110d4e07949e5809f013a452c8518f9d054e4fca01dc03f1e9a00e402884cd0066197c81986af0076434c14980b7227613fc8a1862b0442219443391ed11d622249dd8f9d2296046c99d40b78072044428f92c9017100ee7a68051007e02dc8a4903300760a24a6e90a2838303f4121403b9e9a014401f80b7229208f481986af00721334019865f03ca147c89d84ff09fa450ca6e90a303e2452c0e08f9d180a00ec28541c19c8a391c02b81c1040e0894107910d20ee26e417c81fd07561b8a0e0c70b1c8a391c0e0885f02c247dc238826d20ee0b0c170823b13724f3489583b30dc507c64d287551f3a41dc107845310be07020f2c03913fa128a05bd0330072133419581d90546472c45c8911108a02e405b809f013a428c7ce8197021e44ea0cbc4ff056a450c51e914a822f4e344b54073845a20a441a93bb00ea2b1c8a580531f3a4b2c83b403f9e9a014401f90d3099a3b240398109027e452401c811682cf027c162826d20ee0b0c16486d9046e07947ce413f80720a7429181f103b101ce7a690d3021200e48198293043e07049df8865000e4f1201fc03f293e00fc7648f4d0072014426691490d4e148c0ec91cb11722424422807304fa0a4485191f520ee04fc8a18071843601c209fc6b70492) (ReplayFast.packedGroup 6 0x6d40d78af481df29540d58a6a81db06ac53783df14d902d65258a3e812b107418b405b8c7e1dac2fd893080a31c4c15582ef02021cba018c0310097012c04a8099021208a4933404b812a012c02880fb01fe016c076823b0eaa07c47148b5d01de0d2415584d314c2181c05a82d104da08941d28a0e81df03fc04a80fb01da08ec077810881db03fc07d809501da38a408586db0c0d042e04a80ff01f603b471686df1c5201447a88ca5098e0444191824081f7026404a80fb05f628640e5833b01fe016c0c4810881ff014409580fc81f70b3c04c40ed81320254076805101fe03f2033c03315a10146028810b012a012c03381090132074432d8345067e3d4418881ff0c5219ec4f840b5a05e3dbc1718ffe80cf0264028810b012a019c0848f510f4d019e04a80fb0216012c09f836e80a30254025810b00a2026436f870d05f61d3c580834500ce161c3994051812a042c05a804b0e1a0dbc35e8185045a04940288606824b1b7c3a88e2d024908b605a8a6506dd02d636f83070169061604a810b00961c3424786df10b60c3c40e410b84d2042a08bc0351385042e04a810b0309014636f81cb0e960142085c23f0241025604a8098817f4e6469b8d570ada35b204ac2d5048608b41d9804b017e0d3415582b309a64e9c08580fd022e0ad41728094817f012c12183410e660ecc116870d0e5e19ec58085110212163435e810b05aa03f405f81818c9a0cb205fc65b0ab214cc0c080bf0bc612b216ac22d00960ecc1218345119d0b2635e872c845b042402582cf066e0ecc4d08301067e0cec223874b0e920b24269822d01f90b3e5d7810885931c340e486bd08d106060c08309051203e47be41819e1e371477480bf0301025616c8095021e2782116c22d01f2045a137c04308d5094e24c849b1401093e0089288847b1934992423580324b7a0c2c493013104fe35e813e804f17940c24015802a009c0a4408f8082023a116c32b1ef108a636d87d4816b02d43c542218dbe4b8496c41018cf619f4114820081ff1f9408080ff1f05060616d8f18825b010ca3c407580a601d2095c23d1dd203fc7384117864a3c3a057c71d0ea61e2c9f9831480cb075c8ed867d2601012e018823500960194118824f01320d04084822124cd019611a803100ca02bc04c8345184502be032804b006208d4057824e816b1b6c9bf40af85de02644d8811702110196032804b006208d404c8109015e193409682fb025502be03280310212026402580b5015e04b608b9431279d045e32d81d127660c42057c23505f60bdc17c83370a4a0602032c235009600c412782ef069a0d44057865b01de0e5c27a86df00ce08042aa800f09da01942cf40ef8eaa3d4471440af821200c2025c2cf009608d40578345068e308a057c2cf009600c411a80af06820924122858d01fa03bc97980b481df02b47a48f4727021c8c6cc40afa5e600c40258109076e08b42698235059e02d4129810b031a08d405781fb046a03bc08b859f0b36269427e82df136e0b643f584430259094e3a583370303166c8ec80ee8257111c19b87f123b249f2074d1f10325012e07484ed046a00c404c80e925e20d1408484d301fa02d4025818d0256486c0bb89b705a904ae018809901d24bc41db84d3016a0ad40958701097a23f435a8c0719323e9a025c25304de012c9c78181066103a60188099046a093c1db82f50b1a4fcc0748109021610f416482ca876f00c41d9c099075b499c08443ab949e294a16ac2d506db2da45af880516cd0b560b281b7261d0316349849b11160312134c3470131019636f820100ca007c9e782350eaa072c01882690dbe0804032801b279e1acc50384c70df60b541f1839f075a22043bc814906d90c467a8866e84d31e3c9049421110213bc27d826880cf1b7c18893cf0402110c3c780670fde18c438a9384872f04242698f5104da4f9423d82d486633f54881412d825a490a18ac6dd0ac50b9623d8253012d0b3e04c803084df09bc42e906084df09bc1069455203909be744820b1d69094e129826f220a082c8154181830244c40c082ce85b30b6418a42c985ca0b22195cf97041e3dba192cf05041e3d1a16fc02d1bae0b6c6fc42d985be3de416c8f7c85bf0b9416f9052862b3e5483682db21390c267ff8ff105b63dba137c26f04a50b5616a8303a0563a24117901c85ab0b5411182251d890b8621f885707b22cd216ad105044e3ad2168d13f213e0b8c7cb426f8432083c80e423d81f2041c73d411784de045c11e907481df060489c80ef1e910b3e28f8f48822f09bc08b821b227a148c7a342b5856a0c22165cf991dd20a8c7b742c9a04e449c1518f40840707f40ff801927d903a607490748313062417b866b04050ad615a820f04363a22162d2a907d50ad68158ec5041a41ca137d12f1d82086c837426d83a2196ca4e87f30bba532a134c7770d89094e8398ff1044a4182077c51f226103a678782a31fe1017e38e80a301d2017c03185611d0203ba127c2bf141907be89c902905463d120c0d12d0a4214747a140e9830203a42b085ef1d0104de0f780f7939a201c4008ae2813b027407b813683cb148c0f24243a56e0422120cf2501f23e0a11ec5231e1d08de36d83ea846b00c411a92b7013108d60189285021108b635b812a845749840d042298032))) (q (q (ReplayFast.packedGroup 6 0x2b434c406b803a191c3d8856b01de4dbc56687770832314c04a866904c603d420581a900de0434056872300d6226c58c83eb0c0504364ea87f9060101be07a8cfb1a0e33c45da806f093e08d47684101959a14a468240ef81ea00740da936f020203bc5b78b5911362db44798b24820305b400e936f012a1064334877711f6040402c87330eda01dc8b694af03bd04061eb8b710f0208a204ac01d0c8a487400e932b082e0254554809514a6043404a810101de002c534410d812a051c00e88c50c1604340d180950eee3ddc089410d812a04320b7cab9156e0c5c55d410d803a23143058acb08162b7456c83df15b502560868b33012a043400e8cc3035e2bca0b6c16d16de201c5b8416d90021ff45b64095821a06bc205801d15e623142ef860b242a2da45b58b57012a2d9a0a7cbe7100e2f92089c3eb255e4492086c10d036a5192086c01d231a1ec446285850c1604340d180bd029e06d46888ced19fe340c13487830ca21342086c01d118a177c90a841d0bea06d46888d1504d215cc689410b803a4dba035cbab14be2ea45d682b51769007600e810b082e07b40418b32803b042c20b87f70cbe007412e81d1003b0074321816f0216105c089806b0fee05b200ec10b082e1fdc32f801d059e066408642cf803a0746085841703da191c1208bb082db05946888d0305ca095a02cc63f03a100760b2810b0c8e105c089806b0fee195c408816d059e182c491941d246e024400e80590efe1f743c7878d0f120b549ad8bf5026a45444ff8765095d0b3e0b781650216105c089806b0fee0b445558acb059e095a168c1a902db044c0b2816d0216105c5d842578c1218fc168416f8216105c689416d8c8e48dc11a410b82da0b7c20b81130a4e204408582d882db191c16f816f0c86044c9358737023e0e44a8b83090356191c20c816d171105be0b28309035607ac18782df24d6044c03587f702de095c09a8be5177e2f545e492ed0ba616ca12bc11305be49ac0b7926d061206ac25b8777177e2f545e4813b1fc505be18481ab02ca105c16f926b022601ac73e92530bbe04d40209283185e12dc0b281eb10221fdc5f2816f04ae02f2085c455021505be0a7860902dd0c3e0d5830917cd05be0b7843507310c2616f81130216105c22a881085bf0b7c0f68083037d0b6616c8b6885bf07b40418647022608d491b824085a304ec0ea8851012509b61368b6682db195c2d2833302da0eba02ec7231791016602c805d234d08d611a801f0bcd08d62f38235001e007402b822a8237244c18f885481e34954078410b834a046c085412587ba0b7a089c41702260efc0928d1128ea0b44172430199fa2c3c6a742cf859e292217cccaf166d0bde59c82ef878a32c2172c26916650b7e1e38b2685ab2c648bf42d18c264ac2167c3dd155509a61ee8d1084b351743e14113824a1fdc323841703da020c0898d131a222ccc0938bb1034602f43c182591a06190c120415b95d22cd2089c1ed0106105c0ad811284b318fc049411383da020c20b812528cd04360d48258820b04142748f6c820b044c082810d1cd5090e5578243155908b6116810d022639ba121c7ad048509662658aaa84872b2c2fe8a4883db105c408419f94761154204815da7e606920adc1a307d6191c20c87b3048228ec75884550cb20c9c3d0923704d205740ad81a50a2a1f54492802b031e011c12c870103d905b61fd8518824b117c29382cf02da04940cf82d10c2a090a168c16d05a2106458842d188321f1a121c41918f1067e0cf812582da049422f87f713d6090c0df926b0b26190c16c846502521ddc64c834304da0fc438081270e064462121c7f702da197c20c89a7171105b622f82df02da067c30a8810833f191c22f8241102105b616f845f0c8e05b473e85930c86494c16a85dd024616f409488990b96090a0b6c2e5017a0f0422f812504fa1fdc205873305a2190439183eb05b23aec0d5816d17ca1db40cf42e585be117c32382e50b26190c92982d50252048c2de88990b9603cc180887e85cb0b7c935845f024a1fdc168881105b221fc39c81ab177e2f943b68cf3125e24dc46488df089607545e8951717a90b7e22f827d059e191c16f80bd078206fc177826905c90bbe12082e595ba06d45b542df913606fa16ccaf300162d9a16ac6470a22161446e877d0b7a1f7c2ec42d19792002c6af42cf88be1f3440842b58ee25092092c12508be149a136c1ab17c904966cc845f102204943fb823e84831ecc22a8a3b0f4215740d2423f96d2191c32b865f1ac208fc0d180bd0f064f646c285a50a5508fe5f380c11ac1049611f845f07ae106463b826904820492134c7b30c8a185422a81a3021606943d08a3b07d614b49f989250e7904963d98645024a39f42c9812324a6175c2ee91b102522264451824381e60c048f542418c1639f4092423f88be204209fc42f078e15ca07fc12716462ea45d68bab0f5a03fa07dc0fb027d01de3d6878100ee25d211dc317110a353a116cea5020e3c8a114cb4516b648345a740ff8a9603fa0e8c6411a9d04960928100831317ec3b5863f138d0616218857281f71e0407d925e827f2ce459b8b2f0f5a497c43b80fe825739bc4388e9c824b06d4a1c410b8c8e48542ef8666820329b40d58a5681ff18fca8240fb927e23e44bb40ef81de) (ReplayFast.packedGroup 6 0xf8c1df82d503620614172c345101e123a0c2ca5914aa061452242d5882a025421b83e30f663b0c36d887f29060d742439481047748ac1ff800f0082223204ac09502ca03fe15183ec812b02f404a83bf04760b54915947b026a192c07f8bef17b212dc98b8bea81ff0424a3d864b245604d415180ff186e256c61540ff85460fb4a3d864b06f218d43128623068a1054a63922b05460efc23a815302e605dc0bd91d5025204843c982750ad622f4331806311da23c42f9889311f21dfc1cd80ff194d0b5604a823b05aa070404a82d504760c1a16ac23b077e0b545368af717de43343c38beb09da2f6425b8bcd0c6e0b5e2bd882c85ab0a8c16a83bf07da43341bc82d703620b7e56f8f7719c63b6c952423b85461054761823b068a4bcc91591730cfe535406e423b9d8610f411d87f724ee1e248b9922a847710f43d982a3066a08ec5368b9915ee2e040f490cd096e0b7c3bb8487210908ee151823b05ab06c453e423b887a1ecc19a83ed219a0b5c21581e904760b5216bc1b115250b563bb82df1eee10ac48a4095812a02f2155c097090e11ec1518415219a48ac3bb928702ee05ec09e82ab054e00c43de81930c4a47c4a658363097a255c3df89f6812b025415183ed012e13b41a2848708f60a8c20a83bf219a1ddc0fb8109060248ac943817702f604f415580310f7a064c31291f129960d541b182cf097a12dc4fb41f7882a3b0c26f813d0319025615181f707da51ec32586250c4648ac20a94c725e60a8c1df847502a605cc0bb817b027a4754094812104ea15ac16a8793117a034403185f30efe02f404a9391186102569fb80950ff60b5c25b8bd717960e3c5e042d78ff61eb431d842f056a24e42fb8c96812b351c5f68d8b1aca02546bc42d59d86510c2cb946901a107de0fb87cd05460efc1f690cd09da0b5416b82ed05ca300a176c7fb253a24fc47c82ed16fe06c453d42d5877e0b541728ba303622a7a172c7fb0c7618043c0876d0dee20b448f8b0724be0b942bd81b117390b96545843114b90b563fd83bf05aa0c24172830f8eee0efc15a842d064612dc86a847d21c90c2654882b514d50b563c387fb0c76180416882d50dae1bdc416891f0af62c1c8df8b9085ab10b42b942d18f0e1fec31d8acb1eee12444ac82d1105a10bc216851d172107de15183bf07da433427682d50c7630c430088050d7e198c47888f903ee2dd40d88a7085ab13b416a931f06020704183c1b102210c06170830103622fb2180c76d0f0622ac2bd81b1179d0b865378ae1152a2b2c952882311750b562768415087a1ecc19a848f0fee02f416a82e105be0b960d88b9685c31e0c16f86d7095222aa16fc77703d20c8c0d884b720b90b5656588c315b10b463c087ad0ff21daca3988e8859f05442178db3237d0ad60a88897237d061630081848547122c483426d8f0607dc21591a884d324d4a19419183223a9a06ec2b9058209dc39640c580f6037434080c4838350dc40281c083db07b48864263a67223b212ec57519fd096673b8f3f045e3d8212bc2750d81090e1e686c0847f11540ae423b890e41ea11bcf3f0f363daa0aeca3b02ba12ea11ac3dd04ad08a610382e084434abc16a405b8ff2016a0c4c7f9031107b623c8ab283a3007440c41bf860e08820cdc01d25e5008e01185c282df086c418416d870e4f92073ca0b0c35037e073807b01bd059e1a283470625012e02590d2829f173c6ce414b8fee012a0a3c29726ee2a7479741378a12154438241139e420a8c802410d83622542085c1cf039a1022080c459242d03fe5fe889f191903ee0dc8af681db3cfc865829d224102560a884e080d7116c3a580e70a49007620b806b1a2203ec035801d0e8e09b2035c0fb003a042c08087b10ad64ccc9358747012a01ac5668bb1024e33dc5998ced01da340c67f814b11b21e540cd406b81f6007408587770e8e01ac07f8807001612dc1eb8237224903fe07d801d0e8e2da407f801d0e8e01ac04a823e820303ec00e874728ce00743a381be81ff06ac0a740fb8c8e01ac04a824080df3cbc03790e081df165433640ed9a0604ec59940b59ca6398c2918dce80df148c86d406b80de0074205809500d6040420d936f0b1a366c3a38d5f1b321eb432087231b0632645b387c924760752037c01d08160254035936f1b3601bc05a8d8280df1d1c03740b5961e3662035c41702ce00749b780fb012a197c03588b513a901ae07d801d0e8e01ac04a865f081602d493580ff11f603bc02c8076816b02d456580ed048503ee323801d118a177c0d0810d031e04d406c93330c220254305826308161ddc07d89d502ce36743a9876d22be45bc7b588e50a46096207dc167003a23142ef9215083a182c3a3840b022603ec6894113803a23142ef810d242a10743058095081608ec00e87b1118a177c0d0811d242a1d1c04a83d70832226c1fa8c770e66246a086c01d118a177c90a841d0c220254323860b04c61d1c035840b15961ddc09b82431eee457c0b78717093e0c5c4ea410193e63442077c167024e2f9a035c417003a1d1c035406f969a191c462860b0c22098c3bb8b591686127c572915e80d7025400e80ef26de01ac67c84190f6219a468b8c530ad633bc39180ad020101ae00e936f01de025420c87b10cd2314c566856b00d62cb459b8b2f1656)) (q (ReplayFast.packedGroup 6 0x8d69a480df0349088e1048c72842b23cc63b42138b32203a104c647003a064a0fec01d047d07de73b8f0d044e3d820f4d3e91be907067328dd0835306a477282a51ee106a6150829f1dd5061677f8f17044a3c6a0bcc2a521c105ce148908e824b0bd41798a18822b41a48648209042608548118ebd14124462069c76f09d501b66688b66800b106c002403f8c921702002c005068a01b493294c4807700ec01f8ad081a3070456c403b8076034a060d23d13ea1d0204ac6090129001620d928501a20304002844117c9034e2bc8d3681a303440608d8c81a303040d88ad88183030408480c1083601b400287f713f10306a0f80050882117c0e080791aae06c45e44097a61e05cc1d5409587ba15ca047c1c926d62842002d4ad000901668358e9b04463fe2002c0050c9652aa002c059083601b40028095066e203c084848d1366023a04ac005083601b44078492811f1074276808f04e6030497d408f811e4be40928095036212dc12b8ba50b422f6204ac0d3035a29b2047c0d10129001620d806d17b60a8c23f8341066e016420d818d113207f404791b90b96025c3bb806d09da3b0c3d98935297a45cc097802b054e12f43b0876300921fd40bc81a51d6215649a58005007e0bb464c811482f31ddc97d8afb022a50ec0a9c153096d045643091188223111c40740c181820612087d43b132e35f202cc41b00da01641a094c48183497c49f88f9021e03045cf88bb17a5043e65f88bb1a9d034611a81b1096e03443d6810f17462f2c5eb87870af61112087c7ad0c02497c3c0893f127223e42bd86f7078e2e72068cbed174e2f3c3c183c705ad02565658f77046a1ddc04a8a5d14d629bc1e382d0812b17dc04a87ad05c224f44a186f3116e23d42d887c10cc61474560813f153102562fb8aa315c22a540a8895b078e5054136405980da5144a1690cd09da106c151809701a20424407848d083a016404a81b103520c1a04ac777096e44941ed83c317450166084811100b20252068c09700da5144a1684ed288e106c32d8ec30f6610f40e7917d062a101491582a7027a45cca21867f0d0e1a4c25e92b501a209a404081790b3e001401f82ed03d2043c08a8e6e800b0e34002409594fa2b7c56a8a6d15422a4c1e7860105bd016602c8f77159602542fb87ad05c224f449f89430de622dc47c88f50b621f049fa851d14ea2b0491a8a9883530c4417681f703520c92176c3db07863352170d29d24be2a7a04ac09514fd034606887b70056100c1b08a4c84d310142018935149a38841b0826902ae48120f4ca6703d22b4a167c20b1d1d0ad6823911b04463b7a155d32f15b10a8e036934083d32a6c54683cf03d210ac83142778bb617bc0c3427397e62f8a12bcaf515da2be451f87810ffe15ec31c882c846b18e431b8d4e83cf01e45e4411182222b4a0e0c079157d04460888abd14cd06165f080c11ab505ce0d6830082a706c47bb40ff8ac61594262878a81bb1e043fc92ec80db52b403640d394ae061452a40d18042095a04ac2e1154501b607f82a3082a070404a82a3082a01b41a292f3245651ec068843707c647c49ac848f025e0e7c13b87f707fe0b940208047058246b447b40d185460254036841525e60374188947b0c9618d43128623245604d41a294c7077e0fb40b2847502a604f40b9817702f64754090879304ea00ac06880630be61dfc98391f1083a07dc19281e7046a364c6bf8d3b28761b9c069423583521eb43fc8cd51ab234e43ec8d6e81bb48ac20a92f3068a0a8c761917307da19fc23a846b01b901b6036847b08fa10dc21e94ab0c9a02541518415061e06320fbcbdf17c62f842488bd283532fcc15a832280db0a8c0fb83e314820254a55864d03ee0f8c139864b046a1b6c0d48bdf17c62f843fc806c835307dc11a86db012a52ac32683e3035209ce5b08b63061209ca11ac1f707c652ac326864b012a1fdc139832700db2f7c5338be117a601b411a427396c22bc40608b4883ef52ac3268095054610540fb82e5012e4d1a0fbc2a3012a52ac20a91f106aa0efc0fb8273091e042416783ed05562f82139c64b077e1fdc24382cf1726299c5f1827317c10b3e326864b064a2fcc21882ed059e0c8e66a8491199107dea55864d012a0a8c19181f707d90c8e3fb8b72861f0c4433a830e8623131c172430f86222bc45c98bdf14ce2f8c5f08b9f219a1fe41874311826a0efc19281e7064a04d41df83ed219a05ec3bb80310622335c6ad8d931afe054448c943b0bf616da188c32506221eec08887f90646335470e8e2703d2532c82e4311856a0c4466a41e79b2e2d9466c8d95219a1e0c1cd8d8103ce22520d4c4ed021206a2193c0950fee13b40d4c16525f606a455e4325993a3294a2b431583fe07f4343890086234c2c06092ed1a9d0c263fb87f90db62d92183cbe105db356c0608d9285cb2fc45bd4273861e2e7a04ac415054602540e0c273066e10e49ac81c1189508ee9a781c1a3aa011c15c409581fe02520c2ca4714b22914565842d092103fe220942d01fd02560c28415012a10dc176823b03820b941f192fb09da06dc22f807914c508ee1768185012a0f8c21b84150f663b0c36d887f29060d74243823b060306dc53442ed835a061216ac079183d061604a83e316d202540c283e315e5061620a8095086e) (q (ReplayFast.packedGroup 6 0x3ae21484231312226c4e540dd81ba286a071c7ab26f23eda06ec01d018903361eb8a1e818b07340e494c702c60212048c3c30f9501ee20b81cd039e100403d80908183058c049407b81820014049869503921a0c0e7847f08f601ec1b284110ef6288c86689b312fe06b44c940c18d2a072434181cf012211ec1b2877b08fe4dba048c00501261a440e681c90d061cbc40b407b800a024c0e681c9039e052c81990f52146209c1b3827f08f607b2035d46f010900a600b81cd25b900969b880de803f10640424017803e009400b849712ca509c0148a8f13bd00a600b849712ca007c6078017092e259400f802512a5007e6608025003e005c03d849712ca5074a1385df255a088a012d419002d007e3fb915726de005e01280171462201c516401781d601ec014806b26661d1c00b801f0c8e199404886810d121be401286930ee6125c8b58ee322be136c12b895480d700a4012845f150a2042012ca3101d600940358a03005201ec34786810c8a14042c2872f000a16f2035c02901ba01ac01280290d261a043b9868f13ae1cb4002880d135245b2035c0250fee280c10a8028804b146c014801d0d261a043b980170d1e1cb401289e3000a024c4d491471eca049414c81e10676437a012c51b13c61a04347872d005200743498773004a001404989a904f6451c859828d1ec900a601489e31462038c4df80c5143a03040148c830d261a043b9807b092e1a3c3968819145a284c0758a030c02002c8af916d0a3a198c4c788f100d6033447c8a35144a25e2071ca3105861a3c34480e30e9e00a440c8681018a1cb45168c830d261dcc03d8497001603ac501898f22be45b428e91650ab2253a071ca1900f6038c06d851681c728740dd895c818b1a3c3408f730e5e1c7c50e80291906005c24d864d037e038c2b580eb018a285451c89e7113a24dca8c40c58052320c50e80c10c02198c47786f31462284c4fd8cc510dd030631b863b142d00a60028a31005245644d440298052001434786810e5e455c00b8697004a08f440780c504f6059c1a3848503a900a6002868f0d021cbc51891570052203c8ac89a9047900a665d80050d1e1a043978a3122ae1a4c34b89a9047a00a4129881b111603049f987e702ce12140ae4029800a009434786810e5e1a4c03d80290312059c13d874b1d8621fc1b141898b3e455c002868f0d021cbc00b8a31135208f424b868908fe121409281e1096218849a5941b242a062211ec6930d021dcc075916c844708f41114257836a25c211ec23d024e24ea11ec97d132105460a8896a844728842c4898a842b167403d41d583c204920dfc07b092e126c3269312833f10ec9ac4189a7fe2534638896282cf001404980170d0247fc1d74151850241fc7974125810a1a3c012808f21da049413d40df8f9e0af404240dd80f6125c24d84d4819b005c014869701be4a6205dc19d0f5d023e15f8ab1010b088c0498c530376021404780dd151220bc1514093811e021406e822301262a240db942d1629024e049808f810a088c5c481b1150d021604293931622023c11181ad1711023e042864b011e4bf4629408f810a037411181b9162a25a44b38455019902161118c770c7631b42fb8771010a314c0dc81b3081a023c0a88ae703462c240b3813524a62c2c111858d08aa28ec0d287390176036c5868263290d059e1e08223036606e457385f7111e0d540cf415198ee02146298c6d044606cc3b88b89044606e40d9882f011f0374111858d135e26b458a8b8d0a8e218c632838f18bd021663b8c6d0ee2021404780dd044631b42fb858d082e34a4632838f18be063411e813518d2169c914408f810a023c2cc8443082e52f443f83e1037d023e0428c7718da023c07a8c75017a05443b882230bee168c327858d078e49a43c1891f124e4e444ac88e311ea133c134408fa1ae2e22042cc6d01ba088c2c68085162a31ec0d6813b171a256c10a40858eee31b463b81672462062404281cf002a023a0c4cc6d12d246e41be89aa82cf11041398b11044617dc0d687e30de634a44778256810b31b41118085161206b45c38093882e08fa042c2230c761634042936904e61e0c0498b10810b1634111818927ea15ac042827312b604d49a140858626059c04241898b1a23bc47886f311f207540c44273a632088a10ac441189d05161ee876d123903760a28c5301ba5064636414581ba31b411181b9036609cc0a2821484e709cc44d8ae684e703749c98c6c842b4e4c5844145844631dc31d87ad122624f445b814512e62c4a0a2c2230c760374636948b0eca214a06ec22301ba314c0a28273113606e410a8b0884e7051413980dd18a64fac111414598ee05141398b8b01ba314c11182d78bee18dc03b42d1862e11b4248414598ee051444d80dd18a6088c47981bb1501051690b841d11c2226c06e8c5318ee1eb447987cd130e4a6406d82230b1a268c61c8c490a8e051462342a398a6088c0dc81bb148509ce06e8c530366088a136c7ad0ede17dc31b893d127e1bcc45b88f91f360dec3e24257844616345c48c610906095a134c417044617dc2d6858d18ba2a1c694823d18c2095ea438c66847b11d425f418991762c4a06ecc7518ee1f34111865f101e08f409a88750312037420e840b0a2508f6111865f08be163403c823d18c1) (ReplayFast.packedGroup 6 0x181c1744067836a2b4202dc05b00ce149c40c406782aa32048d0880e80b7072c3fb8bb1000a024c0338bdd010623045f48bd517ca2f9c3d685fb00b64e7409a84111681016e0028093017a10441e3805a80cf197c0e58bb10fee34a403341cb8396117c04188188397117c2938814830b06ac5df41339d923a8c1468e7681af008406b406582964522012c0650049005e00b81328307005c1154171802e15320a2c01724c104fe00b8eca8227005c37a4111802e4a8207fc017117900ae00b802a81df001404983af090a03065a88fa90516044a05fc7810f5a10440a2405180a20f9c05f40518182014461840c1818202fc1f180bc818301449c980c1185a309c04191a10bf630cc61a813f16f90306028865f2882117c69482d4817f105c0c68417219a34a409e8209299a064c31480050e660d1c582805101261ddc05f848d011610f426340bf800a0d1c58280bf0e66240c028809308fe203c2019443256a4dd44d8821306c612f43b188cd0b16234c4cf40bf800a1ccc0474051818201443fb80bf021250c42568ec3260e4aa2060c54900a302fc20b80c1067e081c02880ff07c6121c0188ec91c8a391c30980ef29961c04610907681ff014405f841701820cfc103800501262c14088818303a60c0a028c18501fe02fc20b80c1000a024c0e58051090e11fc72081d32726138c694819304121ccc40787770c521fd44cf89b101220a940b841cb840e06fe0028c2280a3081c0fb81cb01160a7c7479005043601447fc4185882e030410380050126512ca6b8183187e022a0c1c2070e020dc493594d7097a0304002944b017e105c19f8093090e11fc0bf91e322e617942f581831562139438e8123288a47c42c88239101d060e0028c3e81ff02fc20b80c1040e00140498183090e2c1446680ff051a0a7c8008e8d203e014410b8ff4830700140498f61054a0a7c8b49371208d02fe20b8385000a02fc694873282e3086477e40ff840e3d1c7848f39050e082c0c280511e2102fe060811f1fa2105c97980050126105c060811f037e055c19f8ab10e3a05c423f81190112081c05f80ff0aca158c4d887df0bb617bc1098701030623342018b8f260a267c0028093163623442bb8d4082af055c0f741bf81820606002933082e30304044811f082e0014049866d02e24cc41038701011623340a581570cc22a0c6c641718182047c3368417091a00140f8816d02e2060438981cd087a04220b8c41722e905b6002873282af06fc15082a51e0d0446103805902da0ad40888225044e3afa088d2272049030620b8207000a0304380808902223154a314111840e030400291f902ad0306103800502e203040888207000a0e1447b8305024103061038005004a0302088c207000a2c1420b8005012643b420b8207000a0c6439993a10222081410e94c303fd081618c84328223001439993a1082e1224088849282e311d48ed4157a1da024a069c3c307b632b2048c2a1054a3c0a011c90b06ca04bc1ff890b06ca45cc0978091002e00540ab802b0d1a1a1c33f85eb2936005c32680228123522c00b801512160d948b987b5025e055c0158215133e05c40aa86870cfe04d4323864d011e0ff413a802904f2021410290ed163602f402e81b303622b3c24687f701a20d1c091856b09ce4fd447786f32452203c342809101a503463fb80d0842b17ac2f28633014e023a106c43f10ae30420f6c607102a12ca087c01d021d079e9a4889b06c6102207cc0f91f1507860168e2b0506373a0ead05105123daa0e7cf61208e0a24858405980b2073c10b82ce839f3afc1069024839b11fc23b8005012607340e5c1cb050e2e0a0e5d033051a3c32045c08b20663c34152904c8117072c045914883970a840e541cd88fe11dc18e800501263c84802829f0aa5072e14f8f66837f40f414f8f5882df136c0b74189831206fc8758377223d06fe0c4838306d243e20c4cfe71f9e0dac7ec40bb8d9e02ea092d1b70eed017602e8be680cf079c5f240338066019c2b885751aad00ce6b680330af63522086d09b22420a4479f40cd8512409203dc2bb0109005603d80cd002a2792085c8cb10850056066807b002a049403d80cd021a25b41ee80150cbe07240e789e926d61db40d689850216204c4f68e7308164922086c07b019a005434a8683021a06243ba9217083a522c4ec89e9037e042c4f641bf84da497a0c4c07b019a049400a410d819a01ec00a810d024b20144f4410d80f603344c28015024e043203bc63b0c0201da08dd48b159503762768084819b00540d9807b002a03745178125081a197c34881cd03961a2c0e7898d137a102406688150e9e062421383290832226c042811b0179049600a81b3131a114490b9335037204920c4c0dd0d2a072434181cf077e0f541eb84b306fe1dec2df896512f5059e0ac83bc824b06ec4a340eb82aa050c61291d116a5037600a8809101628da066c1cd039e10245194015839a073c06680eb002a0374204898881bb288c0058a1e802b033400e808301d601ec0e481cf26d600541b283eb010604940d580dc824b020c34181a312c206d44a5861f0c860c32075c07b0412277200ac6950d061dec00a889081bb25ec005897e819b082403d89dd144e03ac51380dd063a01ec4ee80cd144610343fe87ad08e622945838653143d))))) (q (q (q (ReplayFast.packedGroup 6 0xec473803280bf09f424281a5000a055c047820925e6017c1aa433f89b6130c01a86d084fb532419f8231048e11fc243800504ea011c13e83b50a8204bc4a080b726c6052213ec27d08fe1214002824f080109f623f848506ba014413e435da3ea069423f8487090a00141098247031a0d7413e813d04da2fe4074427d831a09f4074435d876a15044a0827d808e04bc1ff4179855a05e413e4145a42a1bfc0a243558ad600cc8c8803a834b0d540d2433b8e260fe20d2c1a506760cfe24281be834b08241ae82f3090e1214002809106760cfc23f8067034a016c0d887b8844b08641128ff686bb121404741a5834a025a1aac48506a300141a7d2f3094102460488b1c869b3d8c8a2829f20910d2e8258f65053e451a11bc2371ebe3ce43cc8f60846f08dc3cb89ce85970a9473642c18e261af4398409181223cec14f9020835306a4165401380e6075c0098bf8849f09b433f917281f303e47964179849e0b02025c04b02f23cba121c005051606320cfc441000a4bf421d819f0dfe090a072c80301c90c3620b830c869309140df42afa2a6058a0b7c03502dd03be077808e80f70ebc03d42a7854e007a0f7c2af0009058e0b181ee868b0e8c98340178222055490a801707e6063202fc05f00090be610488fe83e343b40f842718c52101a0c1c0152532172c0c1405780ae00a2050c70b014209c217bce3306d237920fbc275024907760ee81f685df102c177801d06920f0417c82f7165e0d145984349803a102c58f8b2916422c9c1a2c6370a6e4fd2177c3c507aa32bc1778b0f19510a1679082851ecd0d0e2ee9110857f370c37e8e3c804f175c013422984960afa106c22904190d062268a6a834719740d143398b761dda195c32b14b50cde2bb856f17710cd68028fbd071642e2199c3f32692226c1b14327864e21a2198d01121ca0dd485f432f865e0cc41ba90931e6a3acc302905e866342e47b590850c0a3b8a197d0fd06ea45ba196c1b900cd0cae1438a72821f2b34087832983763dda193cdf306ea399a192ce371bea0dd47344323803a181a071c0e320360c8c87f431f863e40fc80b83771f650c7e18f90f706e63f92191c38b1fa50c7e1ba838b1f99097618f825d1f490c7e033857b15510976033825d0b0633da12ec25d15510c7603b8ad8863300745e3828719e90c5e00e8a67050e2a9a18ac2f305e20692189c067035a01aa188c55f19e90c3e57781b917a50c36567828700b90c2654f81bb19a90c163b2948b021d0c0e8c983b88603050c19742eda4261aec39842e1803a0262143c1b3050d04fe043813e850f0074033427d816e14fa0a9c7652916054a120c765291612da038c69d00e108fe38c81f683cf0ad40c741af8f46437c1488f2c82df1a840b7414b9e6a3bec1bb8f6a81bb3f1c85f837721c901b600e82210c0e0432035c0dd0c5201b411f8af3035e2dac0358455003e0b740a5890f034a036c3b1414b80da037432381e700cd037606e814a83cf001417040dd80da03720a5c23f15e606bc1208b6a80db01b40a584171665052e0d78b6b00da0074033823f15e6052c46b827c829706bc5b5823f15e611540a58a3b034a09fc06d853d0ec6079a0a5c06d003a0bb2036c20900da057440c803080db057411f8af3035e2dac22f8ed502964bcc036415d847e2bcc0d78b6b08160a1c5b4840f166610ec0ae42ed94a60b660dd8066850f2da4002840d166508fe11f8b3303320b6211fc45f035e2dac694835f06da01b20d7c23f16660a1c0d78af285d306cc0334287812608fc599880305d2226c05e924f08462c5c5b48b03128a22b41e088f3081a2d5c239864b063e0a1a174c23f05c32ccc13ec1bb14a508fe5b48d2901261fec32f845f00d906be5b3845f100206bc0938a5280f333dc03c8d10804b09f4012423b84fa08fa0fec27d03f9021611d808485bf09f45824005800a0212121c27d0485057613e815c815f09f4057420384fa080a02fc27d00bd0b5613e8412859f09f458d42c784fa183a161c27d13e10b0613e8b84857f09f436542bd84fa465215dc27d0d990ae613e8c3e856b09f462b42b384fa47e2158c27d2895076e13e81da855f09f464f42ad84fa1c72154c27d0f490a9e13e82c68547312c04242a1a4ca0212145c27d29a10a1ea3d8084850309f49ba427f84fa4fca13dc27d26e109d613e884e84e709f4390426d84fa14d2134c27d09c9098e13e91de84af1cac042425384fa45e211ec2b3010908e613e91fe84570ac40424227855e0212111c2ad010908761538084842f0aa404241d784fa075a10ac27d0695084e13e834c840b09f41a741ff867202120fbc27d04f507c6160808483df0ae404241cd868602120dac2750109068e0af84c081270824033cd8f00ce001404981b50345072e0a5910c836b105c03341a38822019c698814b17f6019e0d180bd039a02646c78d0b081a06d46c88067010a363440c800b17ba106422a912a8347363c68581cb036a068c6c841cd836a364403380851a16107ca378c9a836b1f3440a8d0b036a363c2068030836b007c033cd0b039a2f740da8451242e4cd403341cd9a1636340058d8e836b342c6c781b51136072a0dacd0b1b1e06d40e5cbdd001636320dacd0b1b1e103c64d80bd083e09f4a8383c10be206d2033c06716bd06d66c88d0b1b1e) (ReplayFast.packedGroup 6 0x39e073838306d242f2073cfc506d63efa05fc0bf1e660da479e40bf87060ddc798400d85060a7400640af81ce0a9a01ec0bf0155004e26d86cf015e1bba006d0b300263eec136867f016e42a4355801d056a0af4857803d001a51ac1b5909122e60fcc852889b08ce105c30b9203159900f605b90a9045204ec7504013816e42a4355838306ee425c84882291d4204ec1598013215e0e4c1cf803d20aa22c4367821b02c24f0209dc207049a08cc857905509b61b3c05786ec82730a1c554412d80d6019c18981b9176104ae1888baa8237075485c411382861dda087c9f71dc6457c19f916a821744841528f3e820706ec18e40d381a60f4c1eb83c11805034e0698c11078e300205fc14b052245b405ad0fb06ee3fa2055d0931f7a0ddc85c40a18142177491283f081430fa40b383f080e3413c85b82891ed100be43988eb09b601c2006c73d0742425c79d81c5051a027c883940500be04ac88984db005e125435080a1223e274413a820704623f648338053001a21ac05588b30272045a006c0530d9e071436a81c30726099c13190eb06ae0d6400640a1851a441c02f91130d421d9405a82b503ae01cc7ec81890cf6003c01e801311620e4c0b091f70daa419c10089b905f63e3c050911c816b136c24a81c5040e08c483386cf015e1bbc3b78769022e22c40b0867904ce070a057c4db120a24244598839098602b403a409b813645b43cd916881371e743cc9166812306ac0354085891a00842444081810201dc52a4081810211340d9807714d50206013890d1596197c03b88f3061101361e58490804f105c02680270102292400f8aad017e2aaa040c04d004e06e4040402795b6009c042804d00ee0d04026840b0122009c31d88db00ee2a7a013c085082e0134205802714be2ab4226921701222a5c20e810a810b105c026840b050e2ab40488085108502463b287710235021649b88f5125e2c1c0268417050e2ab400e8027155618044cc85cd0e720972040ca57009a295403b8a48809b0134565801d15aa105c553831711e6226c54d404d803a2b549c98a51082e2a9c18b889b1536108c04a8ad2804f1f3415540238bca175c0428023030e18940c785a50b5652ca011c1810412013401385a50c5a189401191fb0a7e353c40c80230b4a47ec04c80b4809b013457e402795fa009c026c28b0479009e2d285ab009a4a5c0408027010a169401191fb0b5216ac2f185e504560fdc1f98363005a0eec14882311b8e36dc0ed85af1b99020601385a5004647ec04089b504b502062d285ab009b011c0a48aa5010a17942eb9405030d009e04280271c7a38cc026822b05ee0dac13a8e5e809b009c71986251c8602040168195010a38f410e827506d60132040c62f04ca101a013c62f004e08c48fa802d080e08ac15a89d10522026a013c081004e011c04285a50b5617942eb81028103009c12382b5280a18bc10e8406804f1894040862d0c4a169401191fb0a7e024404280270bc617941dc85a5004647ec15880af1c72370c6d68ddf1c76148c26d813b167502be05783c50226043c6e0411386d20e546ec410f8b4a008c8fd8e2f1b5638c429184db167502be2d2802323f602bc087813b06d229dc717410f8b4a008c8fd8de11bc6368c29184db196502be2d2802323f6371c6db813b14ed02165528245045618940f3405f816e08aa026cdcd054a397a011c023009a02dc00f404d80461694979929a80470214011804d008602bc15480c704520afc089810f1b6e0e0c6e6404d8bae178428386b70a06008c042805f0bc617943128195015e08e415982bb009a466c20b812d057e0c0c110412d882e00740e4862f0bc6069c9c681d10fda181c0f04113857e37941c18e5e821f1c7c14e82bf1bba0e0c71340af8c4a008c151409b9b6e37341bb8dc0804718bc31685a50b56178431285d7008e05240118507029a4c52011c5ab0b4a011c0a484cd03921894046817701120ad4096850508d6064c01180050d36026c0578e511b9a079472f40af8b4a043a04bc329159902163128085280a064a042c085008e17842eb850704924e92042c5e10bae021428382b1012308ac94b40858c4a0206a02819480bf020402f858f0c5a178431285d70a7e031c14580430a0e0ac494b84170cee026440c81e08103072431686250a7e007c1138257047a4d3c023934f0b5216942d585e10bae02140a481132305017e31686250a710176083816e807737cc6fa863280671f4c01990510f3a4112019c79b0f32411a010c02108fe121c24282f880430084104834700a209f40d2847f090e12140028033055a08ec02f94d70e0209a415c94450d0a06a44c084ab00ba00ec1a6819d05d62e5202fc05f000a233469484a080bf1ecc002823b055a196c1a380511a524b3425089ff00ba0204048877700bd02061a380051362080c1d892b480bb017457f81ad059d017e1a5879b044a30c2019c27d090a00141a7808e8043121497980208047020407f402182da00140d2827d090e121404782ad0066008410492f3101e08ec0118096807740d47a7829f224d008e2cf83890102274a010c485000a09f404781a50326192c019820925e6167c0c682810042004424383ff000a0044109808d233220ac3bb8022806700140d2848504fa023c156815700be09fc057880d25e6)) (q (ReplayFast.packedGroup 6 0xde021800d0e3e01ec08f81190292030407a89db006e00e402e92c50166027c7bf405d801a1c7c03d81490182073442091e503b2133402e90ad09ae1c04858405d908a06f435387090e4d00de0a48043001a1c7c060807b215640e47d08709006e4b1441e91f70a160e9c8ae875520f9010ea028043003e031c025404f849609ba025c00d029201cc87081731e5d00fe055814b05060372006c00d003d00465668287096d003620b80110e260a9c0064011807e012c0088417003a0c5402781130259013e0258011082e0c540a483f505ea463c02783f724a60322027c14907ea012c00882f5231e0bcc20b876507ee007405b89d104ea091c158833d048a24b40798607236e05fc177809c8023013c154801103b9013e1fd82ad082e013c0a4801d0c0e1ddc32589ff0382032a027c65b0171012e20b82e1007e07dc0a4804b028d00fe20b800d87ea00540a4801d01ae088c05b800d0a36017415e82b5056e011c0a2864d02f24ae40348165007e04ec07f804f00fe07e404c810e80d3035c111805d001a052415b864d02f200541fa8047028a094c15a82bd07ee0074034892d014e088404c80ec80d302dc0a4801d046606941f582450c0e0d0c050936302990176929800d81ae088c1fb82c100ba01a400682df02fe091c05f400d81ae088c16083f700ba01a40c491c3016e0fd40a4801d001a47d405a83b50442039c29180a51a9e330c303940a801b035c11182c100ba0034034c05d01ae088c16083f5002a007415e8253008e051403480a7025601ba053c223016e0fdc1fa8149003a50148fa8269076a088404c809da236445c8908f931e7e027475f4069802a0fd406b8047028a088c129805d07f6052400e816f00de008ca0291f504d2390413b927700d2181c07f8e69014d01be06b82230582052400e80f880bb035c11182c1016e0fd400a8149003a01740238167028a01bc0b780f98132028603990e480df052400e83eb0db6181c039806f0149017606b822304520b041fb83f50292007407c86070296035c111822907ee0fd40a480f90646017406e91f5048a028207cc1490db60b1493b40d785c2007c0a480d707ee038c259889b01f20f940bb816f1dc63dac828810703a60cac618812716f903e606b83f70292038c44d818b064a12cc00e83f101f6185c173876d1ed64144733829514520cf419840d787ea0fdc0a484b307d6038c90b817707d20c9c19280150316050409e816f145204fc7b58ee3020e04e453440d1803a185c09882e6801300240fa404b8d720cea01ec0730095000600f800108ee085417f82f1029200741f98655013200f40f6400188ee0fa41d2839d07520fc40ac8149003a522c06b810108ae085410b822b01a2026409d8177031605ec8288123065e1fa432d800081af11dc1f883e9073a052400e8607003e085417e82f1007a038c0bb812281a3052400e831f01c6198403340cb803e05246fa8df314520302058c6cf016103260a4801d061a181c2e840a7814e4782013c02715c500f60a4827b056a00f2046c81300a301440a48021034e06fc0f840078192001c065405181a205240d3802100a2092c0f84051829200842448439000a03440c8805100860aa2028c051035203440c88043029200842448005047219f406b81ee80a303440c88043000a052401084890352069c046948b00fe47ec979818d027a067c0148051035a1044391842121a20a747a54051800a01440a48209291600843fb830702a6061c38b80f903620c845cc4191829200840d381f081a305240d3802103e2034400282b502920632068c149032e05240108005034e1f4406886b7032206ac0d7806a835705ac0e181ab053239d20e1c29b059506460688149004200140d387d10d6e06bc035816b032239c20d7c26d02fd03460688149004212241308439004200140a4802481a305249798209004206a40a48489035e0414090845f01a106be002843704e506b60028275047219fc208943d08b906ae756816b218d06a6010814901be069e0a48350830f43647aa8299226500360fb80bf07ee07dc39e800d0e8504c61ee8130825704ac07dc01d1a1e0a1c07d414d803a061c143814d0ee203ee07d8be0830f343c3b8818702990696a7c83ea832b193425040a5803a02920c3d39f1a0104ae3b6861681e715ac29d835480271a8400940a582560c6414381b915d9000600085e100c618cc05280f2830314bc176416f8eca522c09d400d870600320b3c245056903ce079855b117d056e1438127190d04c6098815a82af00d426d805310421b520a6c30f1759052620b81d0801b1e8c0d7800d0e9904ee1208287159904c614381ea822f0d1495440e7a22a3f5c1bb90e8817f062405a829d01ce216205ac0bf0bd101ce14b805d050a3d9c08b829b1ed23d3413f83f503ee3bb47a980b71ed6052409d82d31eae08e435b83f71ec23cd41b58f3f045208cc73b81311e25017614e82990506452485a81f722da017402383f70169017614e8299229202dc8ad81f722da0a0c85a823900e61adc1fb916921f60dac890822904663b8402e9082822f0a5c1428f670e0e0a6c7a681f7016e3dac7ab86a5092a0524103813b04721adc1fb8f611e6a1b240e3836b0eb63cfc375867904961dbc45881171ced04ee023813a82930ad409dc3f70295) (ReplayFast.packedGroup 6 0xde3918036807300e41048d26807300146968ce7101201b45dc8d2b002a226c6928cb5079600e4991406d800a06cc673405195922b5201ec071001200ca01dc00903c500d60028832804700141f44021800a0262006c629007d00160288023000a08240068021087209e49aa828107590086006820900460014084843d24ee463c36d8ec30f124e1c11f400d801a0014010801c8047008400680528043007c0b6400d84120032000c10b000100360118021000a07cc01882b1016e00f40368265006a3b0c084800c806b008c01d808b006901b6042806d0117001421b824f00050216042803e800300040e5408980020e12042c00104e101fe00080e880f700040624075800245d2039c00102a101c600082ae80df000416e406d8002138a034c001115d0196000846e80bf0004231405d8002243a02ac00107fd014e000808e807f00040c9403580020212012c0012299008e0118001006a1fdc2478001000a10e40cb8024806b00040028035007b0004121403580a200f2003c001000e21f2019c00102c500c6000803080270004149400d8026001401991f5001900ce0008349000a042c01a8259054a00cc7704035800a015401a82a503b600fa009c005040e092411882450026042c02a8035054a3b848ad9169210600fc0298275067e3fa4056836902ae43ec1c98262806b3d5c7b38f611cee3c4c35384db006a014c367867280ab001402a82a502d639da02acee1007e05a413a8fe8802700140b686bd0a360cec00081331e4242ac84d905700aa130c029801311620cfc0b083d10da90156858828d1ec1013e000818d0326189441b404b800200f201bc209000201940288036808b000406f40438a4e01aa01dc001069100de000803680730004a4a403790320192017c00103e100b60d981b900b601aa013c0010475008e0288a04803f0004979401d8002022a00bc05110310056000826a802300041b24007800e003685a82a51e41002600080ce800f0a341478f6680070634000c417003a026400680150292105c00f8001000e030401186b9000600b400880271986226c1f5800902f6005a008c02d029200340038001003e030401186b90006105c00a801111360fac0bd8143060a005c04b4011803a0042016c01f000e00040a4800d0182008c35c80030cfe105c01c84b322e6226c0b780d08047008c00f8149001a00041fc80c0804f1db40b780fa804700040a4800d003e001c0f480c103161c3c3889213007600b41448dce802305bc30b40098eda0fac01383050376429a003c001006e007c00681491f7a3edc1448efa8003001c01b801f001a05240008fbd1df6379c01182911fd21af40ca82c28003001c00f82b1016e0004006814904da09d415b82b502ce19fc0868207046200fc0178009020e0042017c001029239dc7b08f571ed63c4c1b5802f0daa3cd41c99172807f3b848ad91691ece420c04d8012800f007c003803f056e012a01fc037003e00340a48fbd0d8e3f1a01bc03f0eee00dc09a801f032a063a01bc03f026a00dc00f84170292011492980fb029a010a022c01f026a00dc20b800d0292330c44d83eb00d9010e8b68723014900fe3259258806f007c0068149006e1ddc2d2864b12ca0c0416385c50eba536c0c080c0806f00340a48417006e05bc85c801f000205fc0018f6b05060a44872916d0d7a321201bc01f082e00040a49217089a0fcc075817f0eee0fa40718245006d00e60068149021a3cfc84d828b019900de0068149007d00ce11791688023017c006814904560a4485582b121624a5445c883b09b6081c118807520ad0026000800d02923a8c1488ee08003010c000800902923cfc0068f0d07020d9c7b58f3526ba030400f4009806e00040a48009006600e4027898303f619fc7b5814b07e205f419985c7002100e6000803702923bec786838b024a3daa003c00d0292001a019c00d029200ca01bc00d029205dc00483f1006700142408229026d0026006814904a2092c003c137003d0006000801e800700340a4811a80030524021800d018204dc0f480070002005400e800304a2105c10280af006e1b942598289008200cc5d983f30469001e0008043001a052400f813704aa000e20b83528003007c0018043001a00540a481e9026e030408c811f082e095435880af042a00042dc831b0e1a0b543698c3d225211a2001c003013e03d4021800d0292007c0f48137051203040e78119023e105c7ba9041015e002403882e30e7e151448b884d000e0a1c0938d108013052408c8f75023e03d43aa8ff90d9e0b6c02a8039040e08640009025206e0674061884b10da002201cc2db0d9e052407a87af017640dc17f815a8007000c021800d029242d470b801f026e105c0578037801a052480290b9066a0e0431e909a8007010c00681490e3e01ec0608119023e00dc00190051efe42b435484610a42228442281bd279642dc3aa9057041e082c858909b0d6a13e43698758800700dc0228043001a1c7c03d8149018207fc08f8119039a03bc00e80030a3614849c7904122c2396c7d18039210238a4716867b096a0d6c3068089034604b201cc20f0161000e3848043001a1c7c03d814901820464001883d108a47dc0de80390d521c9a01ccf750a160e9c82787551ff1000e021800d0e3e052406080f50005))) (q (q (ReplayFast.packedGroup 5 0x87c05780a509a647cc050401980060154097807e801f000c007801b00aa08b4005803301aa018400c800f00be01ec0018e5d02e20ce405a90692192045488782cd013100ce0908105001500961d4802280170144054802515b6002c019806d00d500ce04081b314dd002e56c800b015100be01794b7006501b656c80250176299c0ba80a880a302fc0544025815200940288adb01ee01b40dc810300d6025400f8ac4812b4e4c565815507262b641e5930d264622a409a80b1004d01b60288adb00da108c055939300d6025456c40ab91e62b2a036c20915ad014656d889b015601440dc810300d620bc551405191360302012cad90017009403581b904122b54005806d14cd00969c980bb01fa20bc7bb877700a2103400b80248183082454d40bf84120cb2048c0bb0121001600280d28177001429340b9800a083203cc00500f102de00281ec816b001456640b3800a049a058c00523a102be0028c0c815b001410a40ab800a2a5a054c0051551029e0028d12814b001460540a1800a304204fc005182502760028c14813700141f84099800a2fda04bc0051761020e00283ee80ef00146884073800a340a026c0051a29012e00283ea808b08dc152809a805700ac0da80a88027001440c8073009619dc0094043800a33da01cc045059200ca01bc4a1081e00da013c0391a86010c0268027177d013603b809700ee00e46a1808300d6010c0fe8184808701dc02182a10131010e0028043013a01dc2c0804c813b00e404e84551a85027690b806b00ee082404c405d91ae1ecc22a806f133a1d8c02e408f800a20540184039841201dc01c8d3e80ef00146764039809a06ec01c8103157100e602681b3013a023c4b7801f02aa4ab401c8077191a0394690409d809a06e400a8b3d05ae2d1204cc1b90099025e0d9804c811f025c5e1404d800a33ac0478bbd009a097a047c06d011e226c65c408f800a34f467584231a7634f402680991a7101360028d3919d634ec0478bbd089a4e4c90b8cb9105e34bc20e804c811f001469c8ceb001634ea03bc807041201dc5de863b0c02023c5dd876b013a2e6c1e587832a1a20b449083370de603c45db409d800a01dc1048bbd012e53ec5e2408f80ee08240478bbc812f0b5c5dd808f83724e4c5754077841200e4047809700ee34f404c841d08463f2c65c4099812a2cfa03bc08f0072082404b807703722d1a04bc44d242e10749c98097197234bc026c04d1a79025e90b841d2726025c04c80771a6902663c183cb242e1074403876b2646124445581350ade494c0ef4097997a0b4465b408f841201b2045c005103200c2036c0050be1) (ReplayFast.packedGroup 4 0xfc32581c9022246d4042400d803e0824010808d002a07343a98003001a226c0348111011e020c01a9123081a053a007c03f0c9608240108003001a01d461d801f01ea003c013808d0022047c08e81a1285e482c94c80690026005401581cd0092020c013934b0fae016401a8f931d7e40944cd9116802b128400e4013808e4a6c015934b049202b2008c003041201ec088808f00ce06e40ae400f8412007c9e440098046021c0254005807a003c0048003000a0104104807b00ea005c0098065002204f40a180570eee02d47d5800b00fa00aa008c00f0012019405c80150eee02d4892400f84120082004c0050112026a002c005001200cc001813d028200f40148063007e188c0278117004a01fa004c09b000b00f4002803f07fa192c3bb800900760042004c03f0c9a192c002803d07fa00cc1048003026a01ec004800f00de113c070821109a60b9405e8c310366256c5bc400f811a042403240098eee028c09a80b50012084403080e101fe113c05c808d02124492004c41d09a6027c05780a50142256c43a80bd089e0272002c0090066003c03080050dc202e2007c033007a028c004807b000603fc05c4009801e017c019807b00060054004801901fe028c0384009845a002c094856b0412000c09a8009016a1ddc75e90c92046)) (q (ReplayFast.packedGroup 3 0x66c5e480370541001604b802d0cbe00c45f3840d012d000e04b8077036202cc005400180ba007c1048001004201e2000c03f0c9608240108075003e000495680db133a17bc0af81550ad202340038a070d664e5c0028003002a014c0e683fd0ef6020c05b40038002036c01f864b0006011c0c140058412008400f800500660194125802e800f0c2c3a287db00710006000933501b20824010801f011a00240ff82f10942001a004c209003e4cb400240018002003c094889b04120084046800900c9000610480210006007c046800d0392527c0888011043a09d4056889b049209140458001081e01141e440118006) (q (ReplayFast.packedGroup 2 0xc10482d880070004001889b000900060008002800b02f40018005198601343c38209009a000c0108067036e01ac90b9393083a01cc053863f0bee1eb449c857b003e010a002c0030332016c03581b70125000e104802100ce001400140018002002a002c00501220ba4002c007000a019a003cbe7012e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31091 : (runProg 6 (evenMask 217) (s31091,get4 s31091 0) p31091).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h56 h70 h78 h90 h93 h120 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31091 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3271,Z7418,(R u1 Z3 1)⟩,⟨Z985,Z4632,Z985,Z985⟩,⟨(R u93 (R Z1513 u77 77) 93),Z5353,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u43 Z2248 43),Z6406,(R u43 Z2248 43),(R u43 Z2248 43)⟩⟩,⟨⟨Z176,Z3545,Z7556,Z176⟩,⟨Z1097,Z4801,Z1097,Z1097⟩,⟨Z1662,Z5543,Z1662,Z1662⟩,⟨(R u113 Z2509 113),Z6758,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z359,Z3774,Z7733,Z359⟩,⟨Z1184,Z4947,Z1184,Z1184⟩,⟨Z1884,Z5774,Z1884,Z1884⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z6934 u70 70),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R Z613 u80 80),(R Z4116 u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u26 Z1322 26),(R Z5206 u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R Z2075 u56 56),Z5856,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u43 Z3005 43),Z7108,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3320,Z7449,(R u65 Z28 65)⟩,⟨Z1002,(R Z4700 u124 124),Z1002,Z1002⟩,⟨Z1578,(R Z5394 u124 124),Z1578,Z1578⟩,⟨(R u45 Z2311 45),Z6468,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3608,Z7601,(R u1 Z206 1)⟩,⟨Z1113,(R Z4847 u126 126),Z1113,Z1113⟩,⟨Z1753,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2525 49),Z6814,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3859,Z7765,(R (R Z400 u70 70) u80 80)⟩,⟨Z1204,Z4997,Z1204,Z1204⟩,⟨Z1959,(R Z5794 u126 126),Z1959,Z1959⟩,⟨Z2744,(R Z6970 u70 70),Z2744,Z2744⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4314,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1389,(R (R Z5254 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2102,(R Z5954 u70 70),Z2102,Z2102⟩,⟨Z3074,Z7157,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7478,(R u65 Z63 65)⟩,⟨Z1024,Z4735,Z1024,Z1024⟩,⟨Z1604,(R (R Z5427 u56 56) u120 120),Z1604,Z1604⟩,⟨(R u45 Z2337 45),Z6562,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z320,Z3656,Z7643,Z320⟩,⟨(R Z1147 u70 70),(R Z4880 u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u107 Z1818 107),(R (R Z5683 u56 56) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),Z6849,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3884,Z7789,(R u78 Z496 78)⟩,⟨Z1238,(R (R Z5025 u56 56) u120 120),Z1238,Z1238⟩,⟨(R Z1995 u70 70),(R (R (R Z5812 u56 56) u120 120) u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2827,(R Z7001 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4414 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u26 Z1414 26),(R Z5282 u124 124),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2202,(R Z6058 u70 70),Z2202,Z2202⟩,⟨Z3179,Z7228,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3489,Z7522,(R u65 Z126 65)⟩,⟨Z1040,Z4775,Z1040,Z1040⟩,⟨Z1627,(R (R Z5484 u56 56) u120 120),Z1627,Z1627⟩,⟨(R u16 Z2455 16),Z6696,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z341,Z3715,Z7684,Z341⟩,⟨Z1163,(R Z4902 u124 124),Z1163,Z1163⟩,⟨Z1859,(R (R Z5705 u124 124) u126 126),Z1859,Z1859⟩,⟨(R u113 Z2616 113),Z6880,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4054,Z7836,(R u107 Z558 107)⟩,⟨(R u93 Z1299 93),(R Z5048 u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2043,(R (R (R Z5833 u56 56) u120 120) u126 126),Z2043,Z2043⟩,⟨(R u113 Z2934 113),(R Z7030 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z932,(R (R Z4574 u56 56) u120 120),Z932,Z932⟩,⟨Z1444,(R Z5305 u126 126),Z1444,Z1444⟩,⟨(R u107 Z2232 107),Z6206,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3241,Z7264,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3280,Z7425,(R u1 Z11 1)⟩,⟨Z990,Z4646,Z990,Z990⟩,⟨(R u93 (R Z1518 u77 77) 93),Z5375,(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u43 Z2252 43),Z6422,(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z185,Z3555,Z7569,Z185⟩,⟨Z1101,Z4812,Z1101,Z1101⟩,⟨(R Z1672 u80 80),(R Z5549 u126 126),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2513 113),Z6784,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z365,Z3799,Z7738,Z365⟩,⟨Z1188,Z4954,Z1188,Z1188⟩,⟨Z1888,Z5778,Z1888,Z1888⟩,⟨(R u49 Z2688 49),(R Z6941 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z617 u80 80),Z4234,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u26 Z1326 26),(R (R Z5218 u56 56) u120 120),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2080,(R (R Z5860 u124 124) u126 126),Z2080,Z2080⟩,⟨(R u107 Z3037 107),Z7115,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,Z7455,(R u65 Z32 65)⟩,⟨Z1006,Z4708,Z1006,Z1006⟩,⟨Z1582,(R Z5405 u124 124),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z6488,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z3616,Z7614,(R (R Z244 u70 70) u77 77)⟩,⟨Z1123,(R (R Z4864 u56 56) u120 120),Z1123,Z1123⟩,⟨Z1768,Z5666,Z1768,Z1768⟩,⟨(R u49 Z2529 49),Z6823,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3864,Z7774,(R (R Z405 u70 70) u80 80)⟩,⟨Z1215,Z5001,Z1215,Z1215⟩,⟨Z1969,(R (R Z5798 u56 56) u120 120),Z1969,Z1969⟩,⟨Z2759,(R Z6977 u70 70),Z2759,Z2759⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4356 u56 56) u120 120),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1393,Z5268,Z1393,Z1393⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5982,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3078,Z7170,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3384,Z7483,(R u65 Z70 65)⟩,⟨Z1028,Z4741,Z1028,Z1028⟩,⟨Z1608,Z5447,Z1608,Z1608⟩,⟨(R u109 Z2360 109),Z6622,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z324,Z3680,Z7650,Z324⟩,⟨Z1151,Z4889,Z1151,Z1151⟩,⟨(R u107 Z1830 107),Z5693,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),Z6855,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z509 u90 90),Z3976,Z7793,(R Z509 u90 90)⟩,⟨Z1248,Z5031,Z1248,Z1248⟩,⟨Z2018,(R (R Z5819 u56 56) u120 120),Z2018,Z2018⟩,⟨Z2831,(R Z7005 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4492,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1419,(R (R Z5288 u56 56) u120 120),Z1419,Z1419⟩,⟨Z2206,(R Z6078 u70 70),Z2206,Z2206⟩,⟨Z3183,Z7238,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z139,Z3498,Z7529,Z139⟩,⟨(R Z1063 u29 29),(R (R Z4780 u56 56) u120 120),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨(R u16 Z1633 16),Z5493,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2484 u80 80),Z6712,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z347,Z3722,Z7690,Z347⟩,⟨Z1167,Z4927,Z1167,Z1167⟩,⟨Z1869,Z5755,Z1869,Z1869⟩,⟨(R Z2649 u56 56),(R Z6892 u70 70),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z579,Z4064,Z7845,Z579⟩,⟨(R u26 Z1310 26),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2048,(R (R Z5839 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u26 Z2950 26),(R Z7035 u70 70),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z941,(R Z4582 u126 126),Z941,Z941⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5309 u56 56) u120 120),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2236 107),Z6294,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3252,Z7289,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3312 u120 120) u124 124) u126 126),Z7433,(R u65 Z20 65)⟩,⟨Z994,(R (R Z4678 u56 56) u120 120),Z994,Z994⟩,⟨(R u26 Z1537 26),(R Z5379 u124 124),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u107 Z2273 107),Z6438,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z189,Z3570,Z7584,Z189⟩,⟨Z1105,(R Z4823 u124 124),Z1105,Z1105⟩,⟨(R Z1676 u80 80),(R (R Z5562 u56 56) u120 120),(R Z1676 u80 80),(R Z1676 u80 80)⟩,⟨(R u113 Z2517 113),Z6794,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z369,Z3816,Z7747,Z369⟩,⟨Z1193,(R (R Z4962 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u109 Z1918 109),(R (R (R Z5783 u56 56) u120 120) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2713 113),(R Z6954 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4244 u124 124),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u26 Z1333 26),Z5227,(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2088,(R (R Z5865 u56 56) u120 120),Z2088,Z2088⟩,⟨(R u107 Z3045 107),Z7135,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,Z7459,(R u1 Z37 1)⟩,⟨Z1016,(R (R (R Z4716 u56 56) u120 120) u126 126),Z1016,Z1016⟩,⟨Z1592,(R (R (R Z5412 u56 56) u120 120) u124 124),Z1592,Z1592⟩,⟨(R u109 Z2325 109),Z6514,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z269 u14 14),Z3632,Z7626,(R Z269 u14 14)⟩,⟨Z1132,Z4868,Z1132,Z1132⟩,⟨Z1778,Z5671,Z1778,Z1778⟩,⟨(R u113 Z2549 113),Z6833,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,Z7778,(R u65 Z446 65)⟩,⟨(R Z1224 u56 56),Z5016,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1981,(R (R Z5803 u56 56) u120 120),Z1981,Z1981⟩,⟨(R Z2783 u120 120),(R Z6982 u70 70),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u16 Z786 16),Z4376,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1401,(R (R Z5273 u56 56) u120 120),Z1401,Z1401⟩,⟨Z2176,Z6006,Z2176,Z2176⟩,⟨(R u109 Z3145 109),Z7193,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3433,Z7488,(R u1 Z89 1)⟩,⟨Z1032,Z4746,Z1032,Z1032⟩,⟨(R u93 Z1612 93),Z5465,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6646,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z330,Z3686,Z7658,Z330⟩,⟨Z1155,(R (R Z4894 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1840,Z5697,Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z6867,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4010,Z7810,(R u43 Z531 43)⟩,⟨(R Z1252 u120 120),Z5035,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2025,(R Z5825 u124 124),Z2025,Z2025⟩,⟨(R Z2836 u120 120),(R Z7014 u70 70),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z883,(R (R Z4500 u56 56) u120 120),Z883,Z883⟩,⟨Z1423,(R (R Z5294 u56 56) u120 120),Z1423,Z1423⟩,⟨(R u43 Z2222 43),(R Z6100 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3229,Z7246,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z162,Z3505,Z7533,Z162⟩,⟨(R Z1068 u29 29),Z4787,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨(R u16 Z1642 16),Z5498,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2491 49),(R Z6722 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z351,Z3760,Z7701,Z351⟩,⟨Z1176,Z4932,Z1176,Z1176⟩,⟨Z1875,(R Z5759 u126 126),Z1875,Z1875⟩,⟨(R Z2653 u56 56),(R Z6905 u70 70),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,⟨(R u26 Z1314 26),(R Z5056 u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2053,(R (R (R Z5847 u56 56) u120 120) u124 124),Z2053,Z2053⟩,⟨(R u26 Z2965 26),Z7078,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z959,Z4590,Z959,Z959⟩,⟨(R (R Z1465 u90 90) u124 124),Z5317,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2240 107),Z6326,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3261,Z7402,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z3316 u120 120) u124 124) u126 126),Z7442,(R u65 Z24 65)⟩,⟨Z998,Z4692,Z998,Z998⟩,⟨(R u93 (R u78 Z1553 78) 93),(R (R Z5386 u56 56) u120 120),(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u45 Z2299 45),Z6450,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z193,Z3579,Z7595,Z193⟩,⟨Z1109,Z4841,Z1109,Z1109⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5575 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2521 113),Z6801,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z385,Z3825,Z7761,Z385⟩,⟨Z1199,Z4992,Z1199,Z1199⟩,⟨Z1939,(R Z5787 u124 124),Z1939,Z1939⟩,⟨(R u113 Z2720 113),(R Z6962 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z724,Z4296,Z724,Z724⟩,⟨Z1383,(R Z5233 u126 126),Z1383,Z1383⟩,⟨(R Z2098 u120 120),(R (R (R (R Z5869 u56 56) u120 120) u124 124) u126 126),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z3065,Z7141,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3357,Z7473,(R u1 Z42 1)⟩,⟨Z1020,(R (R Z4724 u124 124) u126 126),Z1020,Z1020⟩,⟨(R u93 Z1600 93),Z5419,(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u45 Z2331 45),Z6542,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R Z273 u14 14),Z3641,Z7632,(R Z273 u14 14)⟩,⟨(R Z1142 u70 70),(R Z4874 u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1782,Z5675,Z1782,Z1782⟩,⟨(R u113 Z2553 113),Z6843,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u26 Z469 26),Z3880,Z7783,(R u26 Z469 26)⟩,⟨Z1230,Z5020,Z1230,Z1230⟩,⟨(R Z1991 u70 70),(R Z5808 u124 124),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2787,(R Z6996 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z796 16),Z4396,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1410,Z5278,Z1410,Z1410⟩,⟨Z2196,(R Z6042 u70 70),Z2196,Z2196⟩,⟨Z3169,Z7215,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3470,Z7502,(R u65 Z116 65)⟩,⟨Z1036,Z4750,Z1036,Z1036⟩,⟨Z1617,Z5475,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6662,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z334,Z3708,Z7671,Z334⟩,⟨Z1159,(R (R (R Z4898 u56 56) u120 120) u124 124),Z1159,Z1159⟩,⟨Z1850,Z5701,Z1850,Z1850⟩,⟨(R u113 Z2605 113),Z6872,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z548 107),Z4032,Z7828,(R u107 Z548 107)⟩,⟨(R u26 Z1258 26),(R Z5044 u124 124),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2032,(R Z5829 u124 124),Z2032,Z2032⟩,⟨Z2893,(R Z7023 u70 70),Z2893,Z2893⟩⟩,⟨⟨Z922,Z4566,Z922,Z922⟩,⟨(R u26 Z1427 26),(R Z5301 u126 126),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2227 107),Z6178,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3236,Z7253,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z166,Z3521,Z7544,Z166⟩,⟨(R u93 Z1082 93),(R (R Z4795 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1655,(R (R Z5505 u56 56) u120 120),Z1655,Z1655⟩,⟨(R u49 Z2505 49),Z6736,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3765,Z7728,(R u16 Z355 16)⟩,⟨Z1180,Z4936,Z1180,Z1180⟩,⟨Z1879,(R Z5765 u124 124),Z1879,Z1879⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6915 u70 70),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z606,(R (R Z4108 u56 56) u120 120),Z606,Z606⟩,⟨(R u26 Z1318 26),Z5202,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2062,(R Z5851 u124 124),Z2062,Z2062⟩,⟨(R (R Z2996 u90 90) u124 124),Z7086,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z968,(R (R Z4606 u56 56) u120 120),Z968,Z968⟩,⟨(R u93 Z1499 93),Z5332,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u43 Z2244 43),Z6366,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3265,Z7410,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3274,Z7419,(R u1 Z4 1)⟩,⟨Z986,(R (R Z4636 u56 56) u120 120),Z986,Z986⟩,⟨(R u93 (R Z1515 u77 77) 93),(R Z5360 u124 124),(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u43 Z2249 43),Z6410,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨Z178,Z3546,Z7563,Z178⟩,⟨Z1098,Z4804,Z1098,Z1098⟩,⟨Z1664,Z5546,Z1664,Z1664⟩,⟨(R u113 Z2510 113),Z6779,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z360,Z3793,Z7735,Z360⟩,⟨Z1185,(R (R Z4948 u56 56) u120 120),Z1185,Z1185⟩,⟨Z1885,(R (R Z5775 u56 56) u120 120),Z1885,Z1885⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z6936 u70 70),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4120,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u26 Z1323 26),Z5207,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2076,(R (R (R Z5857 u56 56) u120 120) u124 124),Z2076,Z2076⟩,⟨(R u43 Z3009 43),Z7109,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3322,Z7451,(R u65 Z29 65)⟩,⟨Z1003,(R Z4702 u126 126),Z1003,Z1003⟩,⟨Z1579,(R Z5395 u126 126),Z1579,Z1579⟩,⟨(R u109 Z2313 109),Z6474,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3613,Z7604,(R u65 Z232 65)⟩,⟨Z1114,Z4848,Z1114,Z1114⟩,⟨Z1754,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2526 49),Z6817,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3860,Z7767,(R (R Z401 u70 70) u80 80)⟩,⟨Z1207,(R (R Z4998 u56 56) u120 120),Z1207,Z1207⟩,⟨Z1962,Z5795,Z1962,Z1962⟩,⟨Z2754,(R Z6972 u70 70),Z2754,Z2754⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4322,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1390,(R Z5255 u124 124),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5962,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3075,Z7162,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3378,Z7479,(R u65 Z64 65)⟩,⟨Z1025,Z4736,Z1025,Z1025⟩,⟨Z1605,(R Z5429 u126 126),Z1605,Z1605⟩,⟨(R u109 Z2356 109),Z6586,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z321,Z3672,Z7644,Z321⟩,⟨Z1148,(R Z4881 u126 126),Z1148,Z1148⟩,⟨(R u107 Z1819 107),Z5686,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z6850,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3885,Z7790,(R u78 Z498 78)⟩,⟨Z1239,(R Z5026 u124 124),Z1239,Z1239⟩,⟨Z1996,(R (R Z5813 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2828,(R Z7002 u70 70),Z2828,Z2828⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4416 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u26 Z1415 26),(R Z5283 u126 126),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2203,(R Z6062 u70 70),Z2203,Z2203⟩,⟨Z3180,Z7234,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3491,Z7523,(R u65 Z127 65)⟩,⟨Z1041,Z4776,Z1041,Z1041⟩,⟨(R u16 Z1628 16),(R Z5485 u124 124),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2456,Z6698,Z2456,Z2456⟩⟩,⟨⟨Z343,Z3716,Z7685,Z343⟩,⟨Z1164,(R Z4903 u126 126),Z1164,Z1164⟩,⟨Z1863,(R Z5707 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6883,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z559,Z4056,Z7839,Z559⟩,⟨(R Z1304 u90 90),(R Z5049 u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2044,(R (R Z5835 u124 124) u126 126),Z2044,Z2044⟩,⟨(R u113 Z2937 113),(R Z7031 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4576 u56 56) u120 120),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1445,Z5306,Z1445,Z1445⟩,⟨(R u107 Z2233 107),Z6214,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3242,Z7276,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3283,Z7429,(R u1 Z14 1)⟩,⟨Z991,Z4648,Z991,Z991⟩,⟨Z1519,Z5376,Z1519,Z1519⟩,⟨(R u107 Z2269 107),Z6426,(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨Z186,Z3559,Z7574,Z186⟩,⟨Z1102,Z4814,Z1102,Z1102⟩,⟨Z1673,Z5554,Z1673,Z1673⟩,⟨(R u113 Z2514 113),Z6787,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z366,Z3800,Z7739,Z366⟩,⟨Z1189,Z4958,Z1189,Z1189⟩,⟨Z1889,(R (R Z5779 u56 56) u120 120),Z1889,Z1889⟩,⟨(R u49 Z2694 49),(R Z6942 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z716 78),Z4236,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u26 Z1327 26),(R Z5219 u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2082,(R Z5861 u124 124),Z2082,Z2082⟩,⟨(R u107 Z3041 107),Z7116,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3328,Z7456,(R u65 Z34 65)⟩,⟨Z1007,(R (R (R Z4710 u56 56) u120 120) u124 124),Z1007,Z1007⟩,⟨Z1589,(R Z5406 u126 126),Z1589,Z1589⟩,⟨(R u109 Z2319 109),Z6490,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z251,Z3618,Z7617,Z251⟩,⟨Z1125,(R Z4865 u124 124),Z1125,Z1125⟩,⟨Z1769,(R (R Z5668 u56 56) u120 120),Z1769,Z1769⟩,⟨(R u49 Z2530 49),Z6824,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3866,Z7775,(R u1 Z414 1)⟩,⟨Z1218,Z5012,Z1218,Z1218⟩,⟨Z1970,(R Z5799 u124 124),Z1970,Z1970⟩,⟨Z2770,(R Z6978 u70 70),Z2770,Z2770⟩⟩,⟨⟨(R u16 Z783 16),(R Z4360 u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1394,Z5269,Z1394,Z1394⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5986,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3105,Z7172,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,Z7484,(R u65 Z71 65)⟩,⟨Z1029,Z4743,Z1029,Z1029⟩,⟨(R u93 Z1609 93),Z5449,(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6630,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z325,Z3682,Z7651,Z325⟩,⟨Z1152,(R (R Z4890 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1833,(R (R Z5694 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2577 49),Z6857,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3982,Z7795,(R u43 Z519 43)⟩,⟨(R Z1249 u120 120),(R (R Z5032 u56 56) u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2020,Z5822,Z2020,Z2020⟩,⟨Z2833,(R Z7007 u70 70),Z2833,Z2833⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1420,(R Z5289 u124 124),Z1420,Z1420⟩,⟨(R u43 Z2211 43),(R Z6086 u70 70),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z3184,Z7239,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z7530,Z141⟩,⟨(R Z1064 u29 29),(R Z4781 u124 124),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1636,Z5494,Z1636,Z1636⟩,⟨(R Z2485 u80 80),(R Z6713 u70 70),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z348,Z3756,Z7693,Z348⟩,⟨Z1168,Z4928,Z1168,Z1168⟩,⟨Z1870,Z5756,Z1870,Z1870⟩,⟨(R Z2650 u56 56),(R Z6897 u70 70),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u16 Z582 16),Z4076,Z7848,(R u16 Z582 16)⟩,⟨(R u26 Z1311 26),(R (R Z5053 u56 56) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2049,(R Z5840 u124 124),Z2049,Z2049⟩,⟨Z2958,(R Z7036 u70 70),Z2958,Z2958⟩⟩,⟨⟨Z953,(R Z4584 u126 126),Z953,Z953⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5310 u124 124) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2237 107),Z6298,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3255,Z7292,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3313 u124 124) u126 126),Z7434,(R u65 Z21 65)⟩,⟨Z995,(R (R Z4680 u56 56) u120 120),Z995,Z995⟩,⟨(R (R Z1543 u14 14) u29 29),(R Z5380 u126 126),(R (R Z1543 u14 14) u29 29),(R (R Z1543 u14 14) u29 29)⟩,⟨(R u107 Z2275 107),Z6442,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z190,Z3572,Z7587,Z190⟩,⟨Z1106,(R Z4824 u126 126),Z1106,Z1106⟩,⟨(R Z1677 u80 80),Z5572,(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2518 113),Z6796,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3817,Z7750,(R u16 Z370 16)⟩,⟨Z1195,(R Z4963 u124 124),Z1195,Z1195⟩,⟨(R u109 Z1924 109),(R (R (R Z5784 u56 56) u120 120) u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2714 113),(R Z6958 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R Z4246 u126 126),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z721 u70 70) u77 77) 78) u80 80)⟩,⟨Z1360,Z5230,Z1360,Z1360⟩,⟨Z2090,(R (R Z5866 u124 124) u126 126),Z2090,Z2090⟩,⟨(R Z3047 u124 124),Z7136,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z7460,(R u1 Z38 1)⟩,⟨Z1017,(R (R Z4718 u56 56) u120 120),Z1017,Z1017⟩,⟨(R Z1593 u29 29),(R (R (R Z5413 u56 56) u120 120) u126 126),(R Z1593 u29 29),(R Z1593 u29 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6518,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩⟩,⟨⟨Z270,Z3633,Z7628,Z270⟩,⟨Z1134,Z4871,Z1134,Z1134⟩,⟨Z1779,Z5672,Z1779,Z1779⟩,⟨(R u113 Z2550 113),Z6838,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z455 u77 77),Z3875,Z7780,(R Z455 u77 77)⟩,⟨(R Z1227 u56 56),(R (R Z5017 u56 56) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1983,(R Z5804 u124 124),Z1983,Z1983⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6990 u70 70),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z787 16),Z4384,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1403,(R Z5274 u124 124),Z1403,Z1403⟩,⟨Z2177,Z6008,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7196,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,Z7492,(R u1 Z91 1)⟩,⟨Z1033,(R (R Z4747 u56 56) u120 120),Z1033,Z1033⟩,⟨(R u93 Z1613 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6650,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z331,Z3688,Z7659,Z331⟩,⟨Z1156,(R Z4895 u124 124),Z1156,Z1156⟩,⟨Z1841,(R (R Z5698 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z6869,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4012,Z7811,(R u107 Z542 107)⟩,⟨(R Z1253 u120 120),(R (R Z5038 u56 56) u120 120),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2026,(R Z5826 u126 126),Z2026,Z2026⟩,⟨(R Z2837 u120 120),(R Z7015 u70 70),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨(R u26 Z894 26),Z4512,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u26 Z1424 26),Z5298,(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2224 43),Z6118,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3232,Z7247,Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z163,Z3506,Z7534,Z163⟩,⟨(R u93 Z1070 93),Z4789,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1647,(R (R Z5499 u56 56) u120 120),Z1647,Z1647⟩,⟨(R u49 Z2495 49),(R Z6725 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z352,Z3761,Z7703,Z352⟩,⟨Z1177,(R (R Z4933 u56 56) u120 120),Z1177,Z1177⟩,⟨Z1876,Z5760,Z1876,Z1876⟩,⟨(R Z2654 u56 56),(R Z6906 u70 70),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z594,Z4092,Z594,Z594⟩,⟨(R u26 Z1315 26),Z5194,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2054,(R (R (R Z5848 u56 56) u120 120) u126 126),Z2054,Z2054⟩,⟨(R (R Z2993 u124 124) u126 126),Z7080,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z960,Z4592,Z960,Z960⟩,⟨(R u93 Z1493 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2241 107),Z6346,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3262,Z7405,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,Z7443,(R u65 Z25 65)⟩,⟨Z999,(R (R Z4694 u56 56) u120 120),Z999,Z999⟩,⟨(R u78 Z1559 78),Z5391,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2300 45),Z6454,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z194,Z3598,Z7596,Z194⟩,⟨Z1110,Z4844,Z1110,Z1110⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5577 u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2522,Z6805,Z2522,Z2522⟩⟩,⟨⟨Z386,Z3830,Z7762,Z386⟩,⟨Z1200,Z4993,Z1200,Z1200⟩,⟨Z1943,(R Z5788 u126 126),Z1943,Z1943⟩,⟨(R u113 Z2725 113),(R Z6966 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u16 Z730 16),(R (R Z4300 u56 56) u120 120),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1385,Z5249,Z1385,Z1385⟩,⟨(R Z2099 u120 120),(R (R (R Z5870 u56 56) u120 120) u124 124),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z3067,Z7143,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z7474,(R u1 Z43 1)⟩,⟨Z1021,(R Z4728 u124 124),Z1021,Z1021⟩,⟨(R u93 Z1601 93),Z5421,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u45 Z2332 45),Z6550,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z300,Z3652,Z7633,Z300⟩,⟨(R Z1144 u70 70),Z4875,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1784,(R (R Z5676 u56 56) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z6844,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u26 Z475 26),Z3881,Z7786,(R u26 Z475 26)⟩,⟨Z1232,Z5021,Z1232,Z1232⟩,⟨(R Z1992 u70 70),(R Z5809 u126 126),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2807,(R Z6997 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u16 Z797 16),Z4400,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1411,Z5279,Z1411,Z1411⟩,⟨Z2197,(R Z6046 u70 70),Z2197,Z2197⟩,⟨Z3171,Z7223,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3471,Z7507,(R u65 Z117 65)⟩,⟨Z1037,Z4768,Z1037,Z1037⟩,⟨Z1618,Z5476,Z1618,Z1618⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6670,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z335,Z3710,Z7672,Z335⟩,⟨Z1160,(R (R (R Z4899 u56 56) u120 120) u126 126),Z1160,Z1160⟩,⟨Z1853,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1853,Z1853⟩,⟨(R u113 Z2612 113),Z6873,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4034 u56 56) u120 120),Z7829,(R u107 Z551 107)⟩,⟨(R Z1280 u29 29),(R Z5045 u126 126),(R Z1280 u29 29),(R Z1280 u29 29)⟩,⟨Z2035,(R Z5830 u126 126),Z2035,Z2035⟩,⟨(R u49 Z2902 49),(R Z7026 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z925,Z4568,Z925,Z925⟩,⟨(R u26 Z1428 26),Z5302,(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2228 107),Z6182,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3237,Z7255,Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z167,Z3524,Z7545,Z167⟩,⟨Z1091,(R Z4796 u124 124),Z1091,Z1091⟩,⟨Z1656,(R Z5507 u124 124),Z1656,Z1656⟩,⟨(R u113 Z2506 113),Z6739,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z356,Z3767,Z7729,Z356⟩,⟨Z1181,Z4940,Z1181,Z1181⟩,⟨Z1880,(R Z5766 u126 126),Z1880,Z1880⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6916 u70 70),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z607,(R Z4110 u124 124),Z607,Z607⟩,⟨(R u26 Z1319 26),Z5203,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2064,(R (R Z5853 u56 56) u120 120),Z2064,Z2064⟩,⟨(R (R Z2997 u90 90) u126 126),Z7095,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z982,(R (R Z4608 u56 56) u120 120),Z982,Z982⟩,⟨(R u93 Z1501 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u43 Z2245 43),Z6378,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3267,Z7411,Z3267,Z3267⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3276,Z7422,(R u1 Z5 1)⟩,⟨Z988,(R Z4640 u124 124),Z988,Z988⟩,⟨(R u93 (R Z1516 u77 77) 93),Z5362,(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u43 Z2250 43),Z6414,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z179,Z3548,Z7566,Z179⟩,⟨Z1099,Z4805,Z1099,Z1099⟩,⟨Z1666,(R (R Z5547 u56 56) u120 120),Z1666,Z1666⟩,⟨(R u113 Z2511 113),Z6781,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3794,Z7736,(R u16 Z361 16)⟩,⟨Z1186,(R Z4949 u124 124),Z1186,Z1186⟩,⟨Z1886,(R Z5776 u124 124),Z1886,Z1886⟩,⟨Z2681,(R Z6937 u70 70),Z2681,Z2681⟩⟩,⟨⟨Z615,Z4214,Z615,Z615⟩,⟨(R u26 Z1324 26),Z5208,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2077,(R (R (R Z5858 u56 56) u120 120) u126 126),Z2077,Z2077⟩,⟨(R u43 Z3011 43),Z7110,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,Z7452,(R u65 Z30 65)⟩,⟨Z1004,(R Z4704 u126 126),Z1004,Z1004⟩,⟨Z1580,(R (R Z5399 u56 56) u120 120),Z1580,Z1580⟩,⟨(R u109 Z2314 109),Z6478,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3614,Z7608,(R u65 Z233 65)⟩,⟨Z1115,Z4860,Z1115,Z1115⟩,⟨Z1755,(R (R Z5583 u56 56) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z6819,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z402 u70 70),Z3861,Z7768,(R Z402 u70 70)⟩,⟨Z1209,(R Z4999 u124 124),Z1209,Z1209⟩,⟨Z1964,Z5796,Z1964,Z1964⟩,⟨(R Z2756 u56 56),(R Z6973 u70 70),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4348,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1391,(R Z5256 u126 126),Z1391,Z1391⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5970,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3076,Z7165,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3380,Z7481,(R u65 Z65 65)⟩,⟨Z1026,Z4737,Z1026,Z1026⟩,⟨Z1606,Z5430,Z1606,Z1606⟩,⟨(R u109 Z2357 109),Z6598,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z322,Z3675,Z7647,Z322⟩,⟨Z1149,Z4882,Z1149,Z1149⟩,⟨(R u107 Z1827 107),Z5688,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,Z6851,Z2574,Z2574⟩⟩,⟨⟨Z500,Z3886,Z7791,Z500⟩,⟨Z1241,(R Z5027 u126 126),Z1241,Z1241⟩,⟨Z2006,(R (R Z5814 u124 124) u126 126),Z2006,Z2006⟩,⟨Z2829,(R Z7003 u70 70),Z2829,Z2829⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4474,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u26 Z1416 26),Z5284,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2204,(R Z6066 u70 70),Z2204,Z2204⟩,⟨Z3181,Z7236,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,Z7526,(R u65 Z128 65)⟩,⟨Z1042,Z4778,Z1042,Z1042⟩,⟨Z1630,Z5487,Z1630,Z1630⟩,⟨Z2482,Z6700,Z2482,Z2482⟩⟩,⟨⟨Z344,Z3719,Z7687,Z344⟩,⟨Z1165,Z4921,Z1165,Z1165⟩,⟨Z1866,Z5753,Z1866,Z1866⟩,⟨Z2628,(R Z6886 u70 70),Z2628,Z2628⟩⟩,⟨⟨Z565,Z4060,Z7842,Z565⟩,⟨(R u26 Z1308 26),Z5050,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2046,(R Z5836 u124 124),Z2046,Z2046⟩,⟨Z2946,(R Z7032 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z934 u90 90),(R Z4578 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1447,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1447,Z1447⟩,⟨(R u107 Z2234 107),Z6218,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3244,Z7281,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3300,Z7430,(R u1 Z18 1)⟩,⟨Z992,(R (R Z4660 u56 56) u120 120),Z992,Z992⟩,⟨(R u26 Z1532 26),Z5377,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2270 107),Z6430,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z187,Z3563,Z7576,Z187⟩,⟨Z1103,Z4821,Z1103,Z1103⟩,⟨(R Z1674 u80 80),(R Z5557 u126 126),(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2515 113),Z6788,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3810,Z7740,(R u16 Z367 16)⟩,⟨Z1190,Z4959,Z1190,Z1190⟩,⟨Z1890,(R Z5780 u124 124),Z1890,Z1890⟩,⟨(R u113 Z2708 113),(R Z6945 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R Z4238 u56 56) u120 120),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z718 u70 70) u77 77) 78) u80 80)⟩,⟨(R u26 Z1330 26),Z5221,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2084,(R (R (R Z5863 u56 56) u120 120) u124 124),Z2084,Z2084⟩,⟨(R u107 Z3042 107),Z7128,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨Z35,Z3337,Z7457,Z35⟩,⟨Z1008,(R (R (R Z4712 u56 56) u120 120) u124 124),Z1008,Z1008⟩,⟨Z1590,(R (R Z5408 u56 56) u120 120),Z1590,Z1590⟩,⟨(R u109 Z2322 109),Z6492,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z263,Z3619,Z7622,Z263⟩,⟨Z1126,(R Z4866 u126 126),Z1126,Z1126⟩,⟨Z1772,(R Z5669 u124 124),Z1772,Z1772⟩,⟨(R u49 Z2531 49),Z6825,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,Z7776,(R u65 Z434 65)⟩,⟨Z1222,Z5013,Z1222,Z1222⟩,⟨Z1972,(R Z5800 u126 126),Z1972,Z1972⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6980 u70 70),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z784 16),Z4366,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1395,Z5271,Z1395,Z1395⟩,⟨Z2155,Z5990,Z2155,Z2155⟩,⟨(R u45 Z3108 45),Z7191,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3388,Z7485,(R Z87 u70 70)⟩,⟨Z1030,Z4744,Z1030,Z1030⟩,⟨(R u93 Z1610 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6634,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z328,Z3683,Z7652,Z328⟩,⟨Z1153,(R Z4891 u124 124),Z1153,Z1153⟩,⟨Z1837,(R Z5695 u124 124),Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z6862,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z521 43),Z3984,Z7796,(R u43 Z521 43)⟩,⟨(R Z1250 u120 120),(R Z5033 u124 124),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2021,Z5823,Z2021,Z2021⟩,⟨(R Z2834 u120 120),(R Z7008 u70 70),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4496,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1421,(R Z5290 u126 126),Z1421,Z1421⟩,⟨(R u43 Z2212 43),(R Z6094 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3211,Z7242,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z158,Z3501,Z7531,Z158⟩,⟨Z1065,(R Z4782 u126 126),Z1065,Z1065⟩,⟨(R u16 Z1637 16),(R (R Z5495 u56 56) u120 120),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R Z2486 u80 80),(R Z6719 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z349,Z3758,Z7695,Z349⟩,⟨Z1171,Z4929,Z1171,Z1171⟩,⟨Z1873,(R (R Z5757 u56 56) u120 120),Z1873,Z1873⟩,⟨(R Z2651 u56 56),(R Z6900 u70 70),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u16 Z583 16),Z4082,Z7851,(R u16 Z583 16)⟩,⟨(R u26 Z1312 26),(R (R Z5054 u124 124) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2050,(R (R Z5843 u56 56) u120 120),Z2050,Z2050⟩,⟨(R u26 Z2959 26),Z7070,(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z957,Z4586,Z957,Z957⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5311 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2238 107),Z6302,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3258,Z7399,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3314 u120 120) u126 126),Z7435,(R u65 Z22 65)⟩,⟨Z996,(R Z4684 u124 124),Z996,Z996⟩,⟨(R u93 Z1547 93),Z5381,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u107 Z2277 107),Z6446,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z191,Z3574,Z7588,Z191⟩,⟨Z1107,Z4825,Z1107,Z1107⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5573 u56 56) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z6797,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 Z371 16),Z3823,Z7752,(R u16 Z371 16)⟩,⟨Z1196,Z4965,Z1196,Z1196⟩,⟨(R u109 Z1925 109),(R (R Z5785 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2718 113),(R Z6959 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),Z4284,(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1362,(R (R Z5231 u56 56) u120 120),Z1362,Z1362⟩,⟨Z2093,(R Z5867 u124 124),Z2093,Z2093⟩,⟨Z3057,Z7137,Z3057,Z3057⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,Z7464,(R u1 Z39 1)⟩,⟨Z1018,(R (R Z4720 u56 56) u120 120),Z1018,Z1018⟩,⟨(R Z1594 u29 29),(R (R Z5414 u56 56) u120 120),(R Z1594 u29 29),(R Z1594 u29 29)⟩,⟨Z2329,Z6530,Z2329,Z2329⟩⟩,⟨⟨(R Z271 u14 14),Z3635,Z7629,(R Z271 u14 14)⟩,⟨Z1136,(R (R Z4872 u56 56) u120 120),Z1136,Z1136⟩,⟨Z1780,Z5673,Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z6839,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,Z3876,Z7781,Z459⟩,⟨Z1228,(R Z5018 u124 124),Z1228,Z1228⟩,⟨Z1986,Z5806,Z1986,Z1986⟩,⟨(R Z2785 u126 126),(R Z6991 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z794 16),Z4388,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1407,(R Z5275 u126 126),Z1407,Z1407⟩,⟨Z2178,Z6026,Z2178,Z2178⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7200,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3439,Z7497,(R u1 Z100 1)⟩,⟨Z1034,(R Z4748 u124 124),Z1034,Z1034⟩,⟨(R u93 Z1614 93),(R Z5470 u124 124),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6654,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z332,Z3694,Z7665,Z332⟩,⟨Z1157,(R Z4896 u126 126),Z1157,Z1157⟩,⟨Z1847,(R Z5699 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6870,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z545 107),Z4016,Z7822,(R u107 Z545 107)⟩,⟨Z1254,Z5042,Z1254,Z1254⟩,⟨Z2028,Z5827,Z2028,Z2028⟩,⟨(R Z2838 u120 120),(R Z7020 u70 70),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z906,Z4556,Z906,Z906⟩,⟨(R u26 Z1425 26),(R (R Z5299 u56 56) u120 120),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2225 43),Z6122,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3234,Z7248,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z164,Z3517,Z7535,Z164⟩,⟨(R u93 Z1076 93),Z4791,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1652,(R (R (R Z5503 u56 56) u120 120) u124 124),Z1652,Z1652⟩,⟨(R u49 Z2499 49),(R Z6727 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z353,Z3762,Z7704,Z353⟩,⟨Z1178,(R Z4934 u124 124),Z1178,Z1178⟩,⟨Z1877,Z5763,Z1877,Z1877⟩,⟨Z2664,(R Z6907 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,⟨(R u26 Z1316 26),Z5196,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2058,(R (R Z5849 u56 56) u120 120),Z2058,Z2058⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7081,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z962,Z4596,Z962,Z962⟩,⟨(R u93 Z1494 93),Z5328,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2242,Z6348,Z2242,Z2242⟩,⟨Z3263,Z7406,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,Z7444,(R u65 Z26 65)⟩,⟨Z1000,(R (R Z4696 u56 56) u120 120),Z1000,Z1000⟩,⟨Z1572,Z5392,Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z6460,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3599,Z7597,(R u1 Z195 1)⟩,⟨Z1111,(R (R Z4845 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1731,(R Z5578 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2523 49),Z6808,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z389,Z3854,Z7763,Z389⟩,⟨Z1201,Z4994,Z1201,Z1201⟩,⟨Z1955,Z5791,Z1955,Z1955⟩,⟨(R u113 Z2726 113),(R Z6967 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4304 u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1387,Z5250,Z1387,Z1387⟩,⟨(R Z2100 u120 120),(R (R (R Z5871 u56 56) u120 120) u126 126),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z3070,Z7144,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,Z7475,(R u1 Z44 1)⟩,⟨Z1022,(R Z4732 u126 126),Z1022,Z1022⟩,⟨(R u93 Z1602 93),Z5423,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u45 Z2334 45),Z6554,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z308,Z3653,Z7641,Z308⟩,⟨(R Z1145 u70 70),Z4878,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R u43 Z1789 43),Z5679,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z6846,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3882,Z7787,(R u78 Z486 78)⟩,⟨Z1233,Z5023,Z1233,Z1233⟩,⟨(R Z1993 u70 70),Z5810,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2809 u56 56),(R Z6999 u70 70),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (R Z4406 u56 56) u120 120),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨Z2200,(R Z6050 u70 70),Z2200,Z2200⟩,⟨Z3173,Z7226,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3472,Z7510,(R u65 Z118 65)⟩,⟨Z1038,Z4772,Z1038,Z1038⟩,⟨Z1623,(R (R Z5477 u56 56) u120 120),Z1623,Z1623⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6682,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z336,Z3712,Z7680,Z336⟩,⟨Z1161,(R (R Z4900 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1856,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6876,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4036 u56 56) u120 120),Z7831,(R u107 Z556 107)⟩,⟨(R u93 Z1292 93),Z5046,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2038,Z5831,Z2038,Z2038⟩,⟨(R u113 Z2924 113),(R Z7027 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z930 u90 90),Z4570,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u26 Z1429 26),(R (R Z5303 u56 56) u120 120),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨(R u107 Z2229 107),Z6186,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3238,Z7256,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z172,Z3525,Z7551,Z172⟩,⟨Z1095,(R Z4797 u126 126),Z1095,Z1095⟩,⟨Z1658,Z5527,Z1658,Z1658⟩,⟨(R u113 Z2507 113),Z6742,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z357,Z3769,Z7731,Z357⟩,⟨Z1182,Z4942,Z1182,Z1182⟩,⟨Z1881,Z5767,Z1881,Z1881⟩,⟨(R Z2677 u120 120),(R Z6932 u70 70),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z611,(R Z4112 u124 124),Z611,Z611⟩,⟨(R u26 Z1320 26),(R (R Z5204 u56 56) u120 120),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2067,(R Z5854 u124 124),Z2067,Z2067⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7098,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z983,Z4624,Z983,Z983⟩,⟨(R u93 Z1503 93),(R Z5338 u126 126),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u43 Z2246 43),Z6398,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3268,Z7413,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3277,Z7424,(R u1 Z8 1)⟩,⟨Z989,(R Z4644 u126 126),Z989,Z989⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5373,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u43 Z2251 43),Z6418,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨Z184,Z3550,Z7568,Z184⟩,⟨Z1100,(R (R Z4809 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1669,(R Z5548 u124 124),Z1669,Z1669⟩,⟨(R u113 Z2512 113),Z6783,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3795,Z7737,(R u16 Z364 16)⟩,⟨Z1187,Z4952,Z1187,Z1187⟩,⟨Z1887,(R Z5777 u126 126),Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R Z6940 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z616 u80 80),Z4216,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u26 Z1325 26),Z5210,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2079,(R (R Z5859 u56 56) u120 120),Z2079,Z2079⟩,⟨(R u43 Z3018 43),Z7114,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,Z7453,(R u65 Z31 65)⟩,⟨Z1005,Z4706,Z1005,Z1005⟩,⟨Z1581,(R (R Z5404 u56 56) u120 120),Z1581,Z1581⟩,⟨(R u109 Z2315 109),Z6486,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3615,Z7610,(R u65 Z239 65)⟩,⟨Z1122,Z4863,Z1122,Z1122⟩,⟨Z1756,(R (R Z5584 u124 124) u126 126),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z6820,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3863,Z7772,(R (R Z403 u70 70) u80 80)⟩,⟨Z1212,(R Z5000 u126 126),Z1212,Z1212⟩,⟨Z1967,Z5797,Z1967,Z1967⟩,⟨(R Z2757 u56 56),(R Z6974 u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4354 u56 56) u120 120),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1392,Z5257,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5978,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3077,Z7168,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3382,Z7482,(R u65 Z69 65)⟩,⟨Z1027,Z4739,Z1027,Z1027⟩,⟨Z1607,Z5446,Z1607,Z1607⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6600,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z323,Z3677,Z7648,Z323⟩,⟨Z1150,(R (R Z4885 u56 56) u120 120),Z1150,Z1150⟩,⟨(R u107 Z1828 107),(R (R Z5689 u56 56) u120 120),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,Z6852,Z2575,Z2575⟩⟩,⟨⟨(R u78 Z503 78),Z3974,Z7792,(R u78 Z503 78)⟩,⟨Z1244,Z5028,Z1244,Z1244⟩,⟨Z2017,(R Z5815 u124 124),Z2017,Z2017⟩,⟨Z2830,(R Z7004 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4484,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u26 Z1417 26),Z5287,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2205,(R Z6074 u70 70),Z2205,Z2205⟩,⟨Z3182,Z7237,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,Z7527,(R u65 Z130 65)⟩,⟨Z1046,Z4779,Z1046,Z1046⟩,⟨(R u16 Z1631 16),(R (R Z5490 u56 56) u120 120),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2483 u80 80),Z6710,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z346,Z3721,Z7688,Z346⟩,⟨Z1166,Z4922,Z1166,Z1166⟩,⟨Z1867,Z5754,Z1867,Z1867⟩,⟨Z2648,(R Z6889 u70 70),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z576 16),Z4062,Z7844,(R u16 Z576 16)⟩,⟨(R u26 Z1309 26),(R (R (R Z5051 u56 56) u120 120) u124 124),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2047,(R Z5837 u126 126),Z2047,Z2047⟩,⟨Z2949,(R Z7033 u70 70),Z2949,Z2949⟩⟩,⟨⟨Z936,(R Z4580 u124 124),Z936,Z936⟩,⟨Z1456,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1456,Z1456⟩,⟨(R u107 Z2235 107),Z6232,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3246,Z7288,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3311 u120 120) u124 124) u126 126),Z7432,(R u65 Z19 65)⟩,⟨Z993,Z4676,Z993,Z993⟩,⟨Z1534,(R (R Z5378 u56 56) u120 120),Z1534,Z1534⟩,⟨(R u107 Z2272 107),Z6434,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z188,Z3569,Z7577,Z188⟩,⟨Z1104,(R (R Z4822 u56 56) u120 120),Z1104,Z1104⟩,⟨(R Z1675 u80 80),Z5561,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2516 113),Z6792,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3813,Z7746,(R u16 Z368 16)⟩,⟨Z1192,Z4961,Z1192,Z1192⟩,⟨(R u45 Z1892 45),(R Z5781 u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),(R Z6950 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R Z4240 u56 56) u120 120),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80),(R (R u78 (R (R Z719 u70 70) u77 77) 78) u80 80)⟩,⟨(R u26 Z1331 26),Z5225,(R u26 Z1331 26),(R u26 Z1331 26)⟩,⟨Z2086,(R (R (R Z5864 u56 56) u120 120) u126 126),Z2086,Z2086⟩,⟨(R u107 Z3044 107),Z7133,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3339,Z7458,(R u1 Z36 1)⟩,⟨Z1009,(R (R (R Z4714 u56 56) u120 120) u126 126),Z1009,Z1009⟩,⟨Z1591,(R Z5410 u126 126),Z1591,Z1591⟩,⟨(R u109 Z2323 109),Z6506,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z268 u14 14),Z3620,Z7623,(R Z268 u14 14)⟩,⟨Z1128,Z4867,Z1128,Z1128⟩,⟨Z1774,(R Z5670 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z6827,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,Z7777,(R u65 Z440 65)⟩,⟨(R Z1223 u56 56),Z5015,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1975,Z5802,Z1975,Z1975⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6981 u70 70),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z785 16),Z4368,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1397,Z5272,Z1397,Z1397⟩,⟨Z2175,Z6002,Z2175,Z2175⟩,⟨(R u109 Z3143 109),Z7192,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z88,Z3432,Z7487,Z88⟩,⟨Z1031,Z4745,Z1031,Z1031⟩,⟨(R u93 Z1611 93),Z5453,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6638,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z329,Z3684,Z7656,Z329⟩,⟨Z1154,(R Z4892 u126 126),Z1154,Z1154⟩,⟨Z1838,(R Z5696 u126 126),Z1838,Z1838⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3988,Z7801,(R u43 Z522 43)⟩,⟨(R Z1251 u120 120),(R Z5034 u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2022,(R (R Z5824 u56 56) u120 120),Z2022,Z2022⟩,⟨(R Z2835 u120 120),(R Z7012 u70 70),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4498 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1422,Z5291,Z1422,Z1422⟩,⟨(R u43 Z2213 43),(R Z6098 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3220,Z7244,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z159,Z3503,Z7532,Z159⟩,⟨(R Z1067 u29 29),Z4783,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u16 Z1639 16),(R Z5496 u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2490 49),(R Z6721 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z350,Z3759,Z7696,Z350⟩,⟨Z1175,Z4931,Z1175,Z1175⟩,⟨Z1874,(R Z5758 u124 124),Z1874,Z1874⟩,⟨Z2652,(R Z6904 u70 70),Z2652,Z2652⟩⟩,⟨⟨Z589,Z4084,Z7852,Z589⟩,⟨(R u26 Z1313 26),(R Z5055 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2051,(R Z5844 u124 124),Z2051,Z2051⟩,⟨(R u26 Z2962 26),Z7073,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z958,Z4588,Z958,Z958⟩,⟨(R Z1464 u124 124),(R Z5312 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2239 107),Z6322,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3260,Z7401,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3315 u120 120) u124 124),Z7438,(R u65 Z23 65)⟩,⟨Z997,(R Z4688 u126 126),Z997,Z997⟩,⟨(R u93 (R u78 Z1548 78) 93),Z5384,(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u45 Z2297 45),Z6448,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z192,Z3575,Z7593,Z192⟩,⟨Z1108,Z4839,Z1108,Z1108⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5574 u124 124),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2520 113),Z6800,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z372,Z3824,Z7753,Z372⟩,⟨Z1198,(R (R Z4975 u56 56) u120 120),Z1198,Z1198⟩,⟨(R u109 Z1931 109),(R (R Z5786 u124 124) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),(R Z6961 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4294,(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1371,(R Z5232 u124 124),Z1371,Z1371⟩,⟨(R Z2096 u120 120),(R Z5868 u126 126),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z3063,Z7140,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3355,Z7467,(R u1 Z41 1)⟩,⟨Z1019,(R (R Z4722 u124 124) u126 126),Z1019,Z1019⟩,⟨(R u93 Z1599 93),(R (R Z5415 u124 124) u126 126),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2330 45),Z6532,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3639,Z7631,(R Z272 u14 14)⟩,⟨Z1139,(R Z4873 u124 124),Z1139,Z1139⟩,⟨Z1781,Z5674,Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z6842,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z463,Z3878,Z7782,Z463⟩,⟨Z1229,(R Z5019 u126 126),Z1229,Z1229⟩,⟨Z1990,(R (R Z5807 u56 56) u120 120),Z1990,Z1990⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6992 u70 70),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u16 Z795 16),Z4392,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1408,Z5277,Z1408,Z1408⟩,⟨Z2179,(R Z6034 u70 70),Z2179,Z2179⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7201,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,Z7500,(R u65 Z115 65)⟩,⟨Z1035,(R Z4749 u126 126),Z1035,Z1035⟩,⟨Z1616,Z5473,Z1616,Z1616⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6658,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z333,Z3707,Z7666,Z333⟩,⟨Z1158,Z4897,Z1158,Z1158⟩,⟨Z1849,(R Z5700 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6871,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z547 107),Z4020,Z7825,(R u107 Z547 107)⟩,⟨(R u26 Z1257 26),(R (R Z5043 u56 56) u120 120),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2029,(R (R Z5828 u56 56) u120 120),Z2029,Z2029⟩,⟨Z2839,(R Z7021 u70 70),Z2839,Z2839⟩⟩,⟨⟨Z921,Z4560,Z921,Z921⟩,⟨(R u26 Z1426 26),(R Z5300 u124 124),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2226 107),Z6134,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3235,Z7250,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z165,Z3519,Z7538,Z165⟩,⟨(R u93 Z1077 93),Z4794,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1653,(R (R (R Z5504 u56 56) u120 120) u126 126),Z1653,Z1653⟩,⟨(R u49 Z2500 49),(R Z6730 u70 70),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z354,Z3763,Z7721,Z354⟩,⟨Z1179,(R Z4935 u126 126),Z1179,Z1179⟩,⟨Z1878,(R (R Z5764 u56 56) u120 120),Z1878,Z1878⟩,⟨Z2670,(R Z6913 u70 70),Z2670,Z2670⟩⟩,⟨⟨Z605,Z4104,Z605,Z605⟩,⟨(R u26 Z1317 26),Z5199,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2060,(R (R Z5850 u124 124) u126 126),Z2060,Z2060⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7083,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z967,Z4604,Z967,Z967⟩,⟨(R u93 Z1497 93),Z5330,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u43 Z2243 43),Z6350,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3264,Z7407,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3319,Z7448,(R u65 Z27 65)⟩,⟨Z1001,(R Z4698 u124 124),Z1001,Z1001⟩,⟨Z1577,(R (R Z5393 u56 56) u120 120),Z1577,Z1577⟩,⟨(R u45 Z2309 45),Z6466,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3606,Z7600,(R u1 Z200 1)⟩,⟨Z1112,(R Z4846 u124 124),Z1112,Z1112⟩,⟨Z1742,(R Z5579 u126 126),Z1742,Z1742⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z398,Z3858,Z7764,Z398⟩,⟨Z1203,Z4996,Z1203,Z1203⟩,⟨Z1956,(R (R Z5792 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2734,(R Z6969 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z750,(R Z4308 u126 126),Z750,Z750⟩,⟨Z1388,Z5253,Z1388,Z1388⟩,⟨(R Z2101 u120 120),Z5903,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z3073,Z7150,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,Z7477,(R u1 Z45 1)⟩,⟨Z1023,Z4734,Z1023,Z1023⟩,⟨Z1603,Z5426,Z1603,Z1603⟩,⟨(R u45 Z2335 45),Z6561,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z309,Z3654,Z7642,Z309⟩,⟨(R Z1146 u70 70),(R (R Z4879 u56 56) u120 120),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u107 Z1815 107),Z5682,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),Z6847,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3883,Z7788,(R u78 Z492 78)⟩,⟨Z1235,Z5024,Z1235,Z1235⟩,⟨(R Z1994 u70 70),(R (R (R Z5811 u56 56) u120 120) u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2810 u56 56),(R Z7000 u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (R Z4408 u56 56) u120 120),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1413,(R (R Z5281 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2201,(R Z6054 u70 70),Z2201,Z2201⟩,⟨Z3176,Z7227,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3488,Z7521,(R u65 Z125 65)⟩,⟨Z1039,Z4774,Z1039,Z1039⟩,⟨Z1625,Z5480,Z1625,Z1625⟩,⟨Z2435,Z6694,Z2435,Z2435⟩⟩,⟨⟨Z340,Z3713,Z7683,Z340⟩,⟨Z1162,(R (R Z4901 u124 124) u126 126),Z1162,Z1162⟩,⟨Z1858,(R (R Z5704 u56 56) u120 120),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6877,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4044 u126 126),Z7832,(R u107 Z557 107)⟩,⟨(R u93 Z1293 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,(R (R (R Z5832 u56 56) u120 120) u124 124),Z2041,Z2041⟩,⟨(R u113 Z2928 113),(R Z7029 u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z931 u90 90),Z4572,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1432,(R Z5304 u124 124),Z1432,Z1432⟩,⟨(R u107 Z2230 107),Z6194,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3239,Z7263,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z175,Z3536,Z7552,Z175⟩,⟨Z1096,Z4798,Z1096,Z1096⟩,⟨Z1660,(R (R Z5528 u56 56) u120 120),Z1660,Z1660⟩,⟨(R u113 Z2508 113),Z6746,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3773,Z7732,(R u16 Z358 16)⟩,⟨Z1183,Z4944,Z1183,Z1183⟩,⟨Z1882,(R (R Z5770 u56 56) u120 120),Z1882,Z1882⟩,⟨(R Z2678 u124 124),(R Z6933 u70 70),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4114 u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u26 Z1321 26),(R Z5205 u124 124),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R Z2074 u56 56),(R Z5855 u126 126),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2999,Z7106,Z2999,Z2999⟩⟩,⟨⟨Z984,Z4628,Z984,Z984⟩,⟨(R u93 Z1510 93),Z5339,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u43 Z2247 43),Z6402,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3270,Z7414,Z3270,Z3270⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31091 ok31091)
